import Mathlib.Computability.TuringMachine.Computable
import Mathlib.Tactic

/-! Output-size bounds for finite stack machines. -/
namespace GraphIsoResearch.MachineGrowth
open Turing Turing.TM2

variable {K : Type} {Γ : K → Type} {Λ σ : Type} [DecidableEq K]

/-- Upper bound on pushes in a single statement, including either branch. -/
def pushes : Stmt Γ Λ σ → ℕ
  | .push _ _ q => pushes q + 1
  | .peek _ _ q => pushes q
  | .pop _ _ q => pushes q
  | .load _ q => pushes q
  | .branch _ a b => max (pushes a) (pushes b)
  | .goto _ => 0
  | .halt => 0

lemma stepAux_stack_length (q : Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) (j : K) :
    ((stepAux q v S).stk j).length ≤ (S j).length + pushes q := by
  induction q generalizing v S with
  | push k f q ih =>
    have h := ih v (Function.update S k (f v :: S k))
    by_cases hj : j = k
    · subst j
      simp [Function.update, stepAux, pushes] at h ⊢
      omega
    · simp [Function.update, stepAux, pushes, hj] at h ⊢
      omega
  | peek k f q ih => simpa [pushes] using ih (f v (S k).head?) S
  | pop k f q ih =>
    have h := ih (f v (S k).head?) (Function.update S k (S k).tail)
    by_cases hj : j = k
    · subst j
      simp [Function.update, stepAux, pushes] at h ⊢
      have ht : (S k).tail.length ≤ (S k).length := by cases (S k) <;> simp
      omega
    · simp [Function.update, stepAux, pushes, hj] at h ⊢
      exact h
  | load f q ih => simpa [pushes] using ih (f v) S
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [stepAux, pushes]
    cases f v with
    | false => simpa using (ih₂ v S).trans (Nat.add_le_add_left (le_max_right (pushes q₁) (pushes q₂)) _)
    | true => simpa using (ih₁ v S).trans (Nat.add_le_add_left (le_max_left (pushes q₁) (pushes q₂)) _)
  | goto f => simp [stepAux, pushes]
  | halt => simp [stepAux, pushes]

noncomputable def stepBound (tm : FinTM2) : ℕ := by
  letI := tm.ΛFin
  exact Finset.univ.sup (fun l => pushes (tm.m l))

lemma step_stack_length (tm : FinTM2) (c d : tm.Cfg) (h : tm.step c = some d) (j : tm.K) :
    (d.stk j).length ≤ (c.stk j).length + stepBound tm := by
  let _ := tm.ΛFin
  cases c with
  | mk l v S =>
    cases l with
    | none => simp [FinTM2.step, step] at h
    | some l =>
      simp only [FinTM2.step, step] at h
      have hd : stepAux (tm.m l) v S = d := Option.some.inj h
      subst d
      exact (stepAux_stack_length (tm.m l) v S j).trans
        (Nat.add_le_add_left (Finset.le_sup (f := fun l => pushes (tm.m l)) (Finset.mem_univ l)) _)

lemma iterate_stack_length (tm : FinTM2) (n : ℕ) (c d : tm.Cfg) (j : tm.K)
    (h : (flip bind tm.step)^[n] (some c) = some d) :
    (d.stk j).length ≤ (c.stk j).length + n * stepBound tm := by
  induction n generalizing d with
  | zero =>
    simp only [Function.iterate_zero, id_eq, Option.some.injEq] at h
    subst d
    simp
  | succ n ih =>
    rw [Function.iterate_succ_apply'] at h
    change (flip bind tm.step) ((flip bind tm.step)^[n] (some c)) = some d at h
    cases he : (flip bind tm.step)^[n] (some c) with
    | none => rw [he] at h; cases h
    | some z =>
      have hz := ih z he
      rw [he] at h
      have hs : tm.step z = some d := h
      have hd := step_stack_length tm z d hs j
      simp only [Nat.succ_mul]
      omega

theorem output_length_le (tm : FinTM2) (input : List (tm.Γ tm.k₀))
    (output : List (tm.Γ tm.k₁)) (t : ℕ)
    (h : TM2OutputsInTime tm input (some output) t) :
    output.length ≤ input.length + t * stepBound tm := by
  have hb := iterate_stack_length tm h.steps (initList tm input) (haltList tm output) tm.k₁ h.evals_in_steps
  have hi : ((initList tm input).stk tm.k₁).length ≤ input.length := by
    simp only [initList]
    split
    · rename_i hEq
      have hl : ∀ {a b : Type} (e : a = b) (l : List a), (cast (congrArg List e) l).length = l.length := by
        intro a b e l; cases e; rfl
      simpa using (hl (congrArg tm.Γ hEq.symm) input).le
    · simp
  have ho : ((haltList tm output).stk tm.k₁).length = output.length := by
    simp [haltList]
  rw [ho] at hb
  have ht := h.steps_le_m
  exact hb.trans (Nat.add_le_add hi (Nat.mul_le_mul_right _ ht))

theorem poly_output_length {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {f : α → β} (h : TM2ComputableInPolyTime ea eb f) (a : α) :
    (eb (f a)).length ≤ (ea a).length + h.time.eval (ea a).length * stepBound h.tm := by
  have hb := output_length_le h.tm _ _ _ (h.outputsFun a)
  simpa using hb

end GraphIsoResearch.MachineGrowth
