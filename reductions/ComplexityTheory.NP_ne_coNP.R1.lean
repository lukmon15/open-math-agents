import FormalConjectures.Millennium.PvsNP

/-!
# Length-optimal proof systems and NP versus coNP

H1 implements the verifier form of the forward construction in Cook and Reckhow, Proposition 1.4.
H2 asks for a nonempty coNP language with no length-optimal proof system.
Krajíček and Pudlák (1989) studied this simulation order. The conjecture
CONᴺ in §5 of Pudlák’s *Incompleteness in the finite domain* proposes
propositional tautologies as a candidate for H2.
-/

namespace OMA.R_ComplexityTheory_NP_ne_coNP_R1

open ComplexityTheory BitstringEncoding Turing

/-- Test both the verifier and its witness bound before returning the claimed word. -/
def H1 : Prop :=
  ∀ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool) (a : List Bool),
    IsPolyTime R → IsPolyTime (fun z : List Bool =>
      match undelimit z with
      | none => a
      | some (x, w) => if w.length ≤ p.eval x.length ∧ R (x, w) then x else a)

/-- Every candidate system for this language has a competitor whose proofs
it cannot simulate in polynomial length. The polynomial can depend on the competitor. -/
def H2 : Prop :=
  ∃ L : DecisionProblem, L ∈ coNP ∧ (∃ a, L a = true) ∧
    let system := fun F : List Bool → List Bool =>
      IsPolyTime F ∧ ∀ x, L x = true ↔ ∃ v, F v = x
    ¬ ∃ F, system F ∧ ∀ G, system G →
      ∃ s : Polynomial ℕ, ∀ w, ∃ v, F v = G w ∧ v.length ≤ s.eval w.length

section StackGrowth

/-- A finite instruction bounds stack growth, even when it contains nested pushes.
The stack-growth argument follows @stochastic-parrot-ftw’s composition library for P_eq_BPP.R1.H2. -/
private theorem instruction_growth {K Λ σ : Type} [DecidableEq K] {Γ : K → Type}
    (q : TM2.Stmt Γ Λ σ) : ∃ B : ℕ, ∀ v S j,
    ((TM2.stepAux q v S).stk j).length ≤ (S j).length + B := by
  induction q with
  | push k f q ih =>
    obtain ⟨B, h⟩ := ih
    refine ⟨B + 1, fun v S j => (h v (Function.update S k (f v :: S k)) j).trans ?_⟩
    by_cases e : j = k
    · subst j; simp; omega
    · rw [Function.update_of_ne e]; omega
  | peek k f q ih => obtain ⟨B, h⟩ := ih; exact ⟨B, fun v S j => h _ S j⟩
  | pop k f q ih =>
    obtain ⟨B, h⟩ := ih
    refine ⟨B, fun v S j => (h _ (Function.update S k (S k).tail) j).trans ?_⟩
    by_cases e : j = k
    · subst j; simp
    · rw [Function.update_of_ne e]
  | load f q ih => obtain ⟨B, h⟩ := ih; exact ⟨B, fun v S j => h _ S j⟩
  | branch f q r ih ir =>
    obtain ⟨B, h⟩ := ih
    obtain ⟨C, g⟩ := ir
    refine ⟨max B C, fun v S j => ?_⟩
    cases e : f v <;> simp only [TM2.stepAux, e, Bool.cond_false, Bool.cond_true]
    · exact (g v S j).trans (by omega)
    · exact (h v S j).trans (by omega)
  | goto f => exact ⟨0, fun _ _ _ => by simp [TM2.stepAux]⟩
  | halt => exact ⟨0, fun _ _ _ => by simp [TM2.stepAux]⟩

private theorem machine_growth (tm : FinTM2) : ∃ B : ℕ, ∀ c d : tm.Cfg,
    tm.step c = some d → ∀ j, (d.stk j).length ≤ (c.stk j).length + B := by
  classical
  let _ := tm.ΛFin
  choose b hb using fun l => instruction_growth (tm.m l)
  refine ⟨Finset.univ.sup b, ?_⟩
  rintro ⟨_ | l, v, S⟩ d e j
  · simp [FinTM2.step, TM2.step] at e
  · simp only [FinTM2.step, TM2.step] at e
    cases Option.some.inj e
    exact (hb l v S j).trans (Nat.add_le_add_left (Finset.le_sup (Finset.mem_univ l)) _)

private theorem run_growth (tm : FinTM2) (B : ℕ)
    (hB : ∀ c d : tm.Cfg, tm.step c = some d → ∀ j, (d.stk j).length ≤ (c.stk j).length + B)
    (n : ℕ) (c d : tm.Cfg) (h : (flip bind tm.step)^[n] (some c) = some d) (j : tm.K) :
    (d.stk j).length ≤ (c.stk j).length + B * n := by
  induction n generalizing d with
  | zero =>
    change some c = some d at h
    cases Option.some.inj h
    simp
  | succ n ih =>
    rw [Function.iterate_succ_apply'] at h
    cases e : (flip bind tm.step)^[n] (some c) with
    | none => rw [e] at h; cases h
    | some m =>
      rw [e] at h
      have hs := hB m d h j
      have hm := ih m e
      rw [Nat.mul_succ]
      omega

end StackGrowth

theorem word_encoding_length (w : List Bool) : (bitEncode w).length = 3 * w.length := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    change (true :: b :: false :: bitEncode w).length = _
    simp only [List.length_cons, ih]
    omega

/-- Polynomial time bounds the raw length of the output word. The input stack may
itself be the output stack, so its initial length enters the bound. -/
theorem output_growth {G : List Bool → List Bool} (hG : IsPolyTime G) :
    ∃ q : Polynomial ℕ, ∀ w, (G w).length ≤ q.eval w.length := by
  obtain ⟨M⟩ := hG
  obtain ⟨B, hB⟩ := machine_growth M.tm
  refine ⟨3 * Polynomial.X + Polynomial.C B * M.time.comp (3 * Polynomial.X), fun w => ?_⟩
  obtain ⟨⟨n, hn⟩, ht⟩ := M.outputsFun w
  have h := run_growth M.tm B hB n _ _ hn M.tm.k₁
  let input := (bitEncode w).map M.inputAlphabet.symm
  have hi₀ (j : M.tm.K) : ((initList M.tm input).stk j).length ≤ input.length := by
    simp only [initList]; split
    · rename_i e; subst j; rfl
    · simp
  have hi := hi₀ M.tm.k₁
  change ((haltList M.tm ((bitEncode (G w)).map M.outputAlphabet.symm)).stk M.tm.k₁).length ≤
    ((initList M.tm input).stk M.tm.k₁).length + B * n at h
  have hh : ∀ s : List (M.tm.Γ M.tm.k₁), (haltList M.tm s).stk M.tm.k₁ = s :=
    fun s => by simp [haltList]
  rw [hh, List.length_map, word_encoding_length] at h
  change n ≤ M.time.eval (bitEncode w).length at ht
  rw [word_encoding_length] at ht
  have hn' := Nat.mul_le_mul_left B ht
  have hw : input.length = 3 * w.length := by simp [input, word_encoding_length]
  rw [hw] at hi
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_comp,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_ofNat]
  omega

/-- The forward construction of Cook and Reckhow for an inhabited NP language.
The delimited statement followed by the original witness is a short preimage. -/
theorem short_proof_system (compile : H1) {L : DecisionProblem} (hL : L ∈ NP)
    {a : List Bool} (ha : L a = true) : ∃ F : List Bool → List Bool, IsPolyTime F ∧
    (∀ v, L (F v) = true) ∧
    ∃ p : Polynomial ℕ, ∀ x, L x = true → ∃ v, F v = x ∧ v.length ≤ p.eval x.length := by
  obtain ⟨p, R, hR, spec⟩ := hL
  let F := fun z : List Bool => match undelimit z with
    | none => a
    | some (x, w) => if w.length ≤ p.eval x.length ∧ R (x, w) then x else a
  refine ⟨F, compile p R a hR, ?_, 2 * Polynomial.X + 1 + p, ?_⟩
  · intro z
    unfold F
    cases undelimit z with
    | none => exact ha
    | some pair =>
      obtain ⟨x, w⟩ := pair
      change L (if w.length ≤ p.eval x.length ∧ R (x, w) then x else a) = true
      split
      · rename_i h; exact (spec x).2 ⟨w, h⟩
      · exact ha
  · intro x hx
    obtain ⟨w, hw, hR'⟩ := (spec x).1 hx
    refine ⟨delimit x ++ w, ?_, ?_⟩
    · simp [F, hw, hR']
    · simpa only [List.length_append, length_delimit, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat] using Nat.add_le_add_left hw _

/-- A bounded system simulates every polynomial-time system with sound output
in proof length. The simulation asserts existence of proofs of the given size. -/
theorem length_simulation {L : DecisionProblem} {F G : List Bool → List Bool}
    (p : Polynomial ℕ)
    (short : ∀ x, L x = true → ∃ v, F v = x ∧ v.length ≤ p.eval x.length)
    (hG : IsPolyTime G) (sound : ∀ w, L (G w) = true) :
    ∃ s : Polynomial ℕ, ∀ w, ∃ v, F v = G w ∧ v.length ≤ s.eval w.length := by
  obtain ⟨q, hq⟩ := output_growth hG
  refine ⟨p.comp q, fun w => ?_⟩
  obtain ⟨v, e, hv⟩ := short _ (sound w)
  refine ⟨v, e, hv.trans ?_⟩
  rw [Polynomial.eval_comp]
  clear short hv
  induction p using Polynomial.induction_on' with
  | add f g hf hg => simp only [Polynomial.eval_add]; exact Nat.add_le_add hf hg
  | monomial n c =>
    simp only [Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left (hq w) _)

theorem main : H1 → H2 → type_of% @ComplexityTheory.NP_ne_coNP := by
  rintro compile ⟨L, hco, ⟨a, ha⟩, hard⟩ eq
  obtain ⟨F, hF, sound, p, short⟩ := short_proof_system compile (eq ▸ hco) ha
  apply hard
  refine ⟨F, ⟨hF, fun x => ⟨fun hx => ?_, fun ⟨v, hv⟩ => hv ▸ sound v⟩⟩, ?_⟩
  · obtain ⟨v, hv, _⟩ := short x hx
    exact ⟨v, hv⟩
  · rintro G ⟨hG, rangeG⟩
    exact length_simulation p short hG (fun w => (rangeG _).2 ⟨w, rfl⟩)

end OMA.R_ComplexityTheory_NP_ne_coNP_R1
