import OMAStatements.S_mo_151131

/-!
# Valuation restrictions for rational concatenations of decimal digit powers

For an even exponent `k ≥ 4`, any ambiguity between two finite parses requires
`v₅(k) = v₂(k) + 2`, or `4 ∣ k` and `v₅(k) = v₂(k) + 1`. In particular the
rationality implication holds for every exponent outside these two cases.

The direct-suffix argument is adapted from Olivier Roland and Codex,
*Decimal digit powers preserve irrationality for a density-one set of even
exponents*, section 3 and `lean/DecimalSuffix.lean` (commit 18833807a800301e47311675f18714e7cc3d2ccb
of IntelligentRebel/open-math-agents). It proves Hagen von Eitzen's subordinate
conjecture (https://math.stackexchange.com/a/1940692). The remaining argument
compares the 2- and 5-adic valuations of a whole ambiguous suffix after its
singleton tokens have been removed.

The passage from finite decipherability to periodicity uses the return-word
argument of Devolder, Latteux, Litovsky and Staiger, *Codes and infinite words*,
Theorem 1.8, also used by Roland and Codex. Here rational boundary values give a
finite set of states, including for expansions ending in nines. `Closed` uses
the Sardinas–Patterson criterion for finite codes.
-/

namespace OMA.R_mo_151131_R1

open OMA.S_mo_151131
open Filter

private def span (w : ℕ → ℕ) (n m : ℕ) : ℕ := ∑ i ∈ Finset.range m, w (n+i)

private noncomputable def term (w d : ℕ → ℕ) (n i : ℕ) : ℝ :=
  (d (n+i) : ℝ) / 10 ^ span w n (i+1)

private noncomputable def tail (w d : ℕ → ℕ) (n : ℕ) : ℝ := ∑' i, term w d n i

private theorem partial_le (w d : ℕ → ℕ) (hd : ∀ i, d i < 10 ^ w i) (n m : ℕ) :
    ∑ i ∈ Finset.range m, term w d n i + 1 / 10 ^ span w n m ≤ 1 := by
  induction m with
  | zero => simp [span]
  | succ m ih =>
    have h : (d (n+m) : ℝ) + 1 ≤ (10:ℝ) ^ w (n+m) := by exact_mod_cast hd (n+m)
    have hs : span w n (m+1) = span w n m + w (n+m) := Finset.sum_range_succ _ _
    have ht : term w d n m + 1 / 10 ^ span w n (m+1) ≤ 1 / 10 ^ span w n m := by
      rw [term, ← add_div, hs, pow_add]
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      nlinarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ (10:ℝ)^span w n m by positivity)]
    rw [Finset.sum_range_succ]
    linarith

private theorem sum_le (w d : ℕ → ℕ) (hd : ∀ i, d i < 10 ^ w i) (n m : ℕ) :
    ∑ i ∈ Finset.range m, term w d n i ≤ 1 := by
  have := partial_le w d hd n m
  linarith [show (0:ℝ) ≤ 1 / 10 ^ span w n m by positivity]

private theorem tail_mem (w d : ℕ → ℕ) (hd : ∀ i, d i < 10 ^ w i) (n : ℕ) :
    tail w d n ∈ Set.Icc 0 1 := by
  have hn (i : ℕ) : 0 ≤ term w d n i := by unfold term; positivity
  exact ⟨tsum_nonneg hn, Real.tsum_le_of_sum_range_le hn (sum_le w d hd n)⟩

private theorem tail_step (w d : ℕ → ℕ) (hd : ∀ i, d i < 10 ^ w i) (n : ℕ) :
    tail w d (n+1) = 10 ^ w n * tail w d n - d n := by
  have hs : Summable (term w d n) := summable_of_sum_range_le
    (fun i => by unfold term; positivity) (sum_le w d hd n)
  have hshift (i : ℕ) : (10:ℝ)^w n * term w d n (i+1) = term w d (n+1) i := by
    have hw : span w n (i+1+1) = span w (n+1) (i+1) + w n := by
      simp [span, Finset.sum_range_succ' (fun j => w (n+j)) (i+1), Nat.add_assoc,
        Nat.add_comm 1]
    simp only [term, hw, pow_add, show n + (i+1) = n+1+i by omega]
    field_simp
  unfold tail
  rw [hs.tsum_eq_zero_add, mul_add, ← tsum_mul_left]
  simp_rw [hshift]
  have h0 : (10:ℝ)^w n * term w d n 0 = d n := by simp [term, span]; field_simp
  linarith

private theorem tail_finite (w d : ℕ → ℕ) (hd : ∀ i, d i < 10 ^ w i)
    (hq : ¬ Irrational (tail w d 0)) : (Set.range (tail w d)).Finite := by
  obtain ⟨q,hq⟩ := exists_rat_of_not_irrational hq
  have hden : (0:ℝ) < q.den := by exact_mod_cast q.den_pos
  have hi (n : ℕ) : ∃ z : ℤ, (z:ℝ) = q.den * tail w d n := by
    induction n with
    | zero => exact ⟨q.num, by rw [hq, Rat.cast_def]; field_simp⟩
    | succ n ih =>
      obtain ⟨z,hz⟩ := ih
      refine ⟨(10:ℤ)^w n * z - (q.den:ℤ) * d n, ?_⟩
      push_cast
      rw [hz, tail_step w d hd n]
      ring
  apply ((Set.finite_Icc (0:ℤ) q.den).image (fun z : ℤ => (z:ℝ) / q.den)).subset
  rintro _ ⟨n,rfl⟩
  obtain ⟨z,hz⟩ := hi n
  have hb := tail_mem w d hd n
  refine ⟨z, ⟨?_, ?_⟩, (div_eq_iff hden.ne').mpr (by linarith [hz])⟩
  · exact_mod_cast (show (0:ℝ) ≤ z by rw [hz]; exact mul_nonneg hden.le hb.1)
  · exact_mod_cast (show (z:ℝ) ≤ q.den by rw [hz]; nlinarith [mul_le_mul_of_nonneg_left hb.2 hden.le])

/-- The digits of a single token in units-first order, including one zero for the zero token. -/
private def block (k : ℕ) (d : Fin 10) : List ℕ :=
  Nat.digitsAppend 10 (max 1 (Nat.digits 10 (d.val^k)).length) (d.val^k)

private theorem fits (k d : ℕ) : d^k < 10 ^ max 1 (Nat.digits 10 (d^k)).length :=
  (Nat.lt_base_pow_length_digits (by decide : 1 < 10)).trans_le
    (Nat.pow_le_pow_right (by decide) (le_max_right _ _))

private theorem block_len (k : ℕ) (d : Fin 10) :
    (block k d).length = max 1 (Nat.digits 10 (d.val^k)).length :=
  Nat.length_digitsAppend (by decide) _ (fits k d)

private theorem block_nonempty (k : ℕ) (d : Fin 10) : block k d ≠ [] := by
  intro h
  have := block_len k d
  simp [h] at this
  omega

private theorem block_val (k : ℕ) (d : Fin 10) : Nat.ofDigits 10 (block k d) = d.val^k := by
  simp [block, Nat.digitsAppend, Nat.ofDigits_digits]

private def enc (k : ℕ) (u : List (Fin 10)) := u.reverse.flatMap (block k)

private theorem enc_append (k : ℕ) (u v : List (Fin 10)) :
    enc k (u ++ v) = enc k v ++ enc k u := by simp [enc]

private theorem enc_digits (k : ℕ) (u : List (Fin 10)) : ∀ d ∈ enc k u, d < 10 := by
  intro d hd
  obtain ⟨b, _, hb⟩ := List.mem_flatMap.mp hd
  exact Nat.lt_of_mem_digitsAppend (by decide) _ _ hb

private noncomputable def shift (s : List ℕ) (x : ℝ) := (10:ℝ)^s.length * x - Nat.ofDigits (10:ℕ) s

private theorem shift_append (u v : List ℕ) (x : ℝ) :
    shift (u ++ v) x = shift u (shift v x) := by
  simp only [shift, List.length_append, Nat.ofDigits_append, pow_add]
  push_cast
  ring

private def segment (a : ℕ → Fin 10) (n : ℕ) : ℕ → List (Fin 10)
  | 0 => []
  | m+1 => a n :: segment a (n+1) m

private theorem shift_segment (k : ℕ) (a : ℕ → Fin 10) (x : ℕ → ℝ)
    (hs : ∀ n, x (n+1) = shift (block k (a n)) (x n)) (n m : ℕ) :
    shift (enc k (segment a n m)) (x n) = x (n+m) := by
  induction m generalizing n with
  | zero => simp [segment, enc, shift]
  | succ m ih =>
    have h : enc k (segment a n (m+1)) = enc k (segment a (n+1) m) ++ block k (a n) := by
      simp [segment, enc]
    rw [h, shift_append, ← hs, ih]
    congr 1; omega

/-- Return words at the same boundary state commute after encoding. Finite decipherability
then forces the first source digit of every nonempty return word at that state to agree. -/
private theorem same_first (k : ℕ) (inj : Function.Injective (List.flatMap (block k)))
    (a : ℕ → Fin 10) (x : ℕ → ℝ) (hs : ∀ n, x (n+1) = shift (block k (a n)) (x n))
    {i j m n : ℕ} (hx : x i = x j) (hi : x (i+(m+1)) = x i) (hj : x (j+(n+1)) = x j) :
    a i = a j := by
  let u := segment a i (m+1)
  let v := segment a j (n+1)
  have hu : shift (enc k u) (x i) = x i := (shift_segment k a x hs i _).trans hi
  have hv : shift (enc k v) (x i) = x i := by rw [hx]; exact (shift_segment k a x hs j _).trans hj
  have hact : shift (enc k (u ++ v)) (x i) = shift (enc k (v ++ u)) (x i) := by
    simp only [enc_append, shift_append, hu, hv]
  have hlen : (enc k (u ++ v)).length = (enc k (v ++ u)).length := by
    simp [enc_append, Nat.add_comm]
  unfold shift at hact
  rw [hlen] at hact
  have hval : Nat.ofDigits 10 (enc k (u ++ v)) = Nat.ofDigits 10 (enc k (v ++ u)) := by
    exact_mod_cast (sub_right_inj.mp hact)
  have hw := Nat.ofDigits_inj_of_len_eq (by decide) hlen (enc_digits k _) (enc_digits k _) hval
  have ht := List.reverse_inj.mp (inj hw)
  exact List.cons.inj ht |>.1

private theorem repeated_tails (k : ℕ) (inj : Function.Injective (List.flatMap (block k)))
    (a : ℕ → Fin 10) (x : ℕ → ℝ) (hf : (Set.range x).Finite)
    (hs : ∀ n, x (n+1) = shift (block k (a n)) (x n)) :
    ∃ i j : ℕ, i < j ∧ ∀ t, a (i+t) = a (j+t) := by
  classical
  have he : ∀ᶠ n : ℕ in atTop, ∀ s ∈ Set.range x, x n = s → ∃ b, n < b ∧ x b = s := by
    apply (eventually_all_finite hf).mpr
    intro s _
    by_cases hr : ∃ᶠ n : ℕ in atTop, x n = s
    · apply Eventually.of_forall
      intro n _
      obtain ⟨b,hb,h⟩ := frequently_atTop.mp hr (n+1)
      exact ⟨b,hb,h⟩
    · filter_upwards [not_frequently.mp hr] with n hn h using (hn h).elim
  obtain ⟨N,hN⟩ := eventually_atTop.mp he
  have hnext {i j : ℕ} (hi : N ≤ i) (hj : N ≤ j) (hx : x i = x j) : a i = a j := by
    obtain ⟨b,hb,hbi⟩ := hN i hi _ ⟨i,rfl⟩ rfl
    obtain ⟨c,hc,hcj⟩ := hN j hj _ ⟨j,rfl⟩ rfl
    apply same_first k inj a x hs (m := b-i-1) (n := c-j-1) hx
    · simpa only [show i+(b-i-1+1)=b by omega] using hbi
    · simpa only [show j+(c-j-1+1)=c by omega] using hcj
  have hm (n : ℕ) : x (N+n) ∈ Set.range x := ⟨N+n,rfl⟩
  obtain ⟨i,j,hij,hx⟩ := Set.Finite.exists_lt_map_eq_of_forall_mem
    (f := fun n : ℕ => x (N+n)) hm hf
  refine ⟨N+i,N+j, by omega, fun t => hnext (by omega) (by omega) ?_⟩
  induction t with
  | zero => simpa using hx
  | succ t ih =>
    rw [← Nat.add_assoc, ← Nat.add_assoc, hs, hs, ih, hnext (by omega) (by omega) ih]

private theorem rational_alpha {a : ℕ → ℕ} (ha : ∀ n, a n < 10) {i j : ℕ}
    (hij : i < j) (hh : ∀ n, a (i+n) = a (j+n)) : ¬ Irrational (alpha a) := by
  let x := tail (fun _ => 1) a
  have hd (n : ℕ) : a n < 10 ^ (1 : ℕ) := by simpa using ha n
  have hs (n : ℕ) : x (n+1) = 10 * x n - a n := by simpa [x] using tail_step _ _ hd n
  have he (n m : ℕ) : ∃ v : ℕ, x (n+m) = 10^m * x n - v := by
    induction m with
    | zero => exact ⟨0, by simp⟩
    | succ m ih =>
      obtain ⟨v,hv⟩ := ih
      refine ⟨10*v + a (n+m), ?_⟩
      rw [← Nat.add_assoc, hs, hv, pow_succ]
      push_cast
      ring
  have heq : x i = x j := by
    apply tsum_congr
    intro n
    simp [term, span, hh]
  obtain ⟨p,hp⟩ := he i (j-i)
  rw [show i+(j-i) = j by omega, ← heq] at hp
  obtain ⟨v,hv⟩ := he 0 i
  rw [Nat.zero_add] at hv
  have hn : (1:ℝ) < 10^(j-i) := one_lt_pow₀ (by norm_num) (by omega)
  have hx : x i = (p:ℝ) / (10^(j-i)-1) := (eq_div_iff (by linarith)).mpr (by linarith)
  have ha0 : alpha a = x 0 := by simp [alpha, x, tail, term, span]
  intro hir
  apply hir
  refine ⟨((p:ℚ) / (10^(j-i)-1) + v) / 10^i, ?_⟩
  push_cast
  rw [← hx, ha0]
  apply (div_eq_iff (by positivity)).mpr
  linarith

/-- Finite decipherability reflects rationality at a fixed exponent. -/
private theorem rational_of_decipherable (k : ℕ) (inj : Function.Injective (List.flatMap (block k)))
    (a : ℕ → ℕ) (ha : ∀ n, a n < 10) (hq : ¬ Irrational (beta k a)) : ¬ Irrational (alpha a) := by
  let b (n : ℕ) : Fin 10 := ⟨a n, ha n⟩
  let w := len k a
  let d (n : ℕ) := a n ^ k
  let x := tail w d
  have hd (n : ℕ) : d n < 10 ^ w n := fits k _
  have h0 : beta k a = x 0 := by simp [beta, x, w, d, tail, term, span, L]
  have hu : ¬ Irrational (x 0) := by rwa [← h0]
  have hf : (Set.range x).Finite := tail_finite w d hd hu
  have hs (n : ℕ) : x (n+1) = shift (block k (b n)) (x n) := by
    simpa [shift, block_len, block_val, x, w, d, b, len] using tail_step w d hd n
  obtain ⟨i,j,hij,hh⟩ := repeated_tails k inj b x hf hs
  exact rational_alpha ha hij fun t => congrArg Fin.val (hh t)

private theorem injective_of_head (k : ℕ) (hh : ∀ (b c : Fin 10) (u v : List (Fin 10)),
    (b::u).flatMap (block k) = (c::v).flatMap (block k) → b = c) :
    Function.Injective (List.flatMap (block k)) := by
  intro u v he
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => rfl
    | cons c v => simp [List.flatMap_cons, block_nonempty] at he
  | cons b u ih =>
    cases v with
    | nil => simp [List.flatMap_cons, block_nonempty] at he
    | cons c v =>
      obtain rfl := hh b c u v he
      exact congrArg (List.cons b) (ih (List.append_cancel_left he))

private def value (k : ℕ) (u : List (Fin 10)) := Nat.ofDigits 10 (u.flatMap (block k))

private theorem value_cons (k : ℕ) (b : Fin 10) (u : List (Fin 10)) :
    value k (b::u) = b.val^k + 10^(block k b).length * value k u := by
  simp [value, Nat.ofDigits_append, block_val]

private def Safe (f : Fin 10 → List ℕ) (S : Finset (List ℕ)) : Prop :=
  [] ∉ S ∧ ∀ r ∈ S, ∀ d : Fin 10,
    (r <+: f d → (f d).drop r.length ∈ S) ∧ (f d <+: r → r.drop (f d).length ∈ S)

/-- The initial residuals compare distinct tokens. Safety propagates through all later comparisons. -/
private def Closed (k : ℕ) (S : Finset (List ℕ)) : Prop :=
  Safe (block k) S ∧ ∀ b c : Fin 10, b ≠ c → block k b <+: block k c →
    (block k c).drop (block k b).length ∈ S

private instance (k : ℕ) (S : Finset (List ℕ)) : Decidable (Closed k S) := by
  unfold Closed Safe
  infer_instance

private theorem residual_ne {f : Fin 10 → List ℕ} {S : Finset (List ℕ)} (h : Safe f S) (r : List ℕ)
    (hr : r ∈ S) (u v : List (Fin 10)) : r ++ u.flatMap f ≠ v.flatMap f := by
  intro he
  cases v with
  | nil =>
    have hz : r = [] := (List.append_eq_nil_iff.mp he).1
    exact h.1 (hz ▸ hr)
  | cons d v =>
    change r ++ u.flatMap f = f d ++ v.flatMap f at he
    rcases List.append_eq_append_iff.mp he with ⟨z,hz,hu⟩ | ⟨z,hz,hv⟩
    · have hm := (h.2 r hr d).1 ⟨z,hz.symm⟩
      rw [hz, List.drop_left] at hm
      exact residual_ne h z hm v u hu.symm
    · have hm := (h.2 r hr d).2 ⟨z,hz.symm⟩
      rw [hz, List.drop_left] at hm
      exact residual_ne h z hm u v hv.symm
termination_by u.length + v.length

private theorem decipherable_of_closed {k : ℕ} {S : Finset (List ℕ)} (h : Closed k S) :
    Function.Injective (List.flatMap (block k)) := by
  apply injective_of_head k
  intro b c u v he
  by_contra hne
  change block k b ++ u.flatMap (block k) = block k c ++ v.flatMap (block k) at he
  rcases List.append_eq_append_iff.mp he with ⟨z,hz,hu⟩ | ⟨z,hz,hv⟩
  · have hm := h.2 b c hne ⟨z,hz.symm⟩
    rw [hz, List.drop_left] at hm
    exact residual_ne h.1 z hm v u hu.symm
  · have hm := h.2 c b (Ne.symm hne) ⟨z,hz.symm⟩
    rw [hz, List.drop_left] at hm
    exact residual_ne h.1 z hm u v hv.symm

/-- A residual can never be completed to two equal parses exactly when a closed
set of token suffixes containing it avoids the empty word (Sardinas–Patterson). -/
theorem residual_certificate_iff (f : Fin 10 → List ℕ) (r : List ℕ) (hr : ∃ b, r <:+ f b) :
    (∀ u v : List (Fin 10), r ++ u.flatMap f ≠ v.flatMap f) ↔
      ∃ S ∈ (Finset.univ.biUnion (fun b : Fin 10 => (f b).tails.toFinset)).powerset,
        r ∈ S ∧ [] ∉ S ∧ ∀ t ∈ S, ∀ b : Fin 10,
          (t <+: f b → (f b).drop t.length ∈ S) ∧ (f b <+: t → t.drop (f b).length ∈ S) := by
  constructor
  swap
  · rintro ⟨S,_,hrS,h0,hstep⟩
    exact residual_ne (S := S) ⟨h0,hstep⟩ r hrS
  intro h
  classical
  let U := Finset.univ.biUnion (fun b : Fin 10 => (f b).tails.toFinset)
  have hU (t : List ℕ) : t ∈ U ↔ ∃ b, t <:+ f b := by simp [U, List.mem_tails]
  let P (t : List ℕ) := ∀ u v : List (Fin 10), t ++ u.flatMap f ≠ v.flatMap f
  let S := U.filter P
  refine ⟨S, Finset.mem_powerset.mpr (Finset.filter_subset ..), Finset.mem_filter.mpr ⟨(hU r).mpr hr,h⟩, ?_, ?_⟩
  · intro he
    exact (Finset.mem_filter.mp he).2 [] [] rfl
  · intro t ht d
    obtain ⟨hs,hP⟩ := Finset.mem_filter.mp ht
    constructor
    · rintro ⟨z,hz⟩
      rw [← hz, List.drop_left]
      refine Finset.mem_filter.mpr ⟨(hU z).mpr ⟨d,t,hz⟩, ?_⟩
      intro u v he
      apply hP v (d::u)
      simp only [List.flatMap_cons, ← hz, List.append_assoc, he]
    · rintro ⟨z,hz⟩
      rw [← hz, List.drop_left]
      obtain ⟨c,hc⟩ := (hU t).mp hs
      have hzt : z <:+ t := ⟨f d,hz⟩
      refine Finset.mem_filter.mpr ⟨(hU z).mpr ⟨c,hzt.trans hc⟩, ?_⟩
      intro u v he
      apply hP u (d::v)
      simp only [List.flatMap_cons, ← hz, List.append_assoc, he]

private theorem log_bound (v k : ℕ) (hk : 32 ≤ k) (h : 2^v ≤ k) : 4*(v+3) ≤ k := by
  by_cases hs : v < 5
  · omega
  have hi (j : ℕ) (hj : 5 ≤ j) : 4*(j+3) ≤ 2^j := by
    induction j, hj using Nat.le_induction with
    | base => decide
    | succ j hj ih => rw [pow_succ]; omega
  exact (hi v (by omega)).trans h

private theorem val_budget (p k : ℕ) (hp : 2 ≤ p) (hk : 32 ≤ k) :
    4*(padicValNat p k+3) ≤ k := by
  apply log_bound _ _ hk
  exact (Nat.pow_le_pow_left hp _).trans (Nat.le_of_dvd (by omega) pow_padicValNat_dvd)

private theorem width_gt (p k : ℕ) (hp : 2 ≤ p) (hk : 32 ≤ k) (b : Fin 10) (hb : 2 ≤ b.val) :
    padicValNat p k + 3 < (block k b).length := by
  have ht := val_budget p k hp hk
  have hd : 10^(padicValNat p k+3) ≤ b.val^k := calc
    _ ≤ (2^4)^(padicValNat p k+3) := Nat.pow_le_pow_left (by decide) _
    _ = 2^(4*(padicValNat p k+3)) := (pow_mul ..).symm
    _ ≤ 2^k := Nat.pow_le_pow_right (by decide) ht
    _ ≤ b.val^k := Nat.pow_le_pow_left hb _
  rw [block_len]
  exact ((Nat.lt_digits_length_iff (by decide : 1 < 10) _).mpr hd).trans_le (le_max_right ..)

private instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- The direct-suffix obstruction of Olivier Roland and Codex (von Eitzen's
Conjecture 2), in units-first order. Only the large-exponent case is needed. -/
private theorem direct_prefix {k : ℕ} (hk : 32 ≤ k) {a b : Fin 10}
    (hs : block k a <+: block k b) : a = b ∨ a.val = 1 := by
  obtain ⟨r,hr⟩ := hs
  have hnum := congrArg (Nat.ofDigits 10) hr
  simp only [Nat.ofDigits_append, block_val] at hnum
  have hk0 : k ≠ 0 := by omega
  have hle : a.val^k ≤ b.val^k := by omega
  have hmod : Nat.ModEq (10^(block k a).length) (a.val^k) (b.val^k) :=
    (Nat.modEq_iff_exists_eq_add hle).mpr ⟨_,hnum.symm⟩
  have hone : 1 ≤ (block k a).length := by rw [block_len]; exact le_max_left ..
  have hten : 10 ∣ 10^(block k a).length := by simpa using Nat.pow_dvd_pow 10 hone
  have divisors (p : ℕ) (hp : p.Prime) (h : p ∣ 10) : p ∣ a.val ↔ p ∣ b.val := by
    have he := hmod.dvd_iff (h.trans hten)
    exact ⟨fun d => hp.dvd_of_dvd_pow (he.mp (d.pow hk0)),
      fun d => hp.dvd_of_dvd_pow (he.mpr (d.pow hk0))⟩
  by_contra! hbad
  have hab : a.val < b.val := by
    by_contra! h'
    have := lt_of_le_of_ne h' (fun e => hbad.1 (Fin.ext e.symm))
    exact (Nat.not_lt_of_ge hle) (Nat.pow_lt_pow_left this hk0)
  have table : ∀ a b : Fin 10, a.val < b.val → a.val ≠ 1 →
      (2 ∣ a.val ↔ 2 ∣ b.val) → (5 ∣ a.val ↔ 5 ∣ b.val) →
      2 ≤ a.val ∧ 5 ∣ b.val^4-a.val^4 ∧ ¬ 5 ∣ b.val^4 ∧ ¬ 125 ∣ b.val^4-a.val^4 := by decide
  obtain ⟨ha,hd,hu,h125⟩ := table a b hab hbad.2 (divisors 2 (by decide) (by decide))
    (divisors 5 (by decide) (by decide))
  have he := (hmod.of_dvd (pow_dvd_pow_of_dvd (by decide : 5 ∣ 10) _)).pow 4
  have hpow : Nat.ModEq (5^(block k a).length) ((a.val^4)^k) ((b.val^4)^k) := by
    simpa only [← pow_mul, Nat.mul_comm k 4] using he
  have h4 : a.val^4 < b.val^4 := Nat.pow_lt_pow_left hab (by decide)
  have hlt := Nat.pow_lt_pow_left h4 hk0
  have hv := (padicValNat_dvd_iff_le (p := 5) (Nat.sub_ne_zero_of_lt hlt)).mp
    ((Nat.modEq_iff_dvd' hlt.le).mp hpow)
  rw [padicValNat.pow_sub_pow (by decide : Odd (5:ℕ)) h4 hd hu hk0] at hv
  have hsmall : padicValNat 5 (b.val^4-a.val^4) < 3 := by
    by_contra! hg
    exact h125 ((padicValNat_dvd_iff_le (Nat.sub_ne_zero_of_lt h4)).mpr hg)
  have hw := width_gt 5 k (by decide) hk a ha
  omega

private theorem split_zeros {k : ℕ} (hk : k ≠ 0) (u : List (Fin 10)) (hu : value k u ≠ 0) :
    ∃ (t : ℕ) (d : Fin 10) (s : List (Fin 10)), d.val ≠ 0 ∧
      value k u = 10^t * value k (d::s) := by
  induction u with
  | nil => simp [value] at hu
  | cons d s ih =>
    by_cases hd : d.val = 0
    · have he : value k (d::s) = 10*value k s := by simp [value_cons, block_len, hd, hk]
      obtain ⟨t,b,v,hb,hv⟩ := ih (fun hz => hu (by rw [he,hz,mul_zero]))
      exact ⟨t+1,b,v,hb, by rw [he,hv,pow_succ']; ac_rfl⟩
    · exact ⟨0,d,s,hd, by simp⟩

private theorem val_congr {p x y : ℕ} [Fact p.Prime] (hx : x ≠ 0) (hy : y ≠ 0)
    (he : Nat.ModEq (p^(padicValNat p x+1)) x y) : padicValNat p x = padicValNat p y := by
  have hlo := (padicValNat_dvd_iff_le hy).mp ((he.dvd_iff
    (Nat.pow_dvd_pow p (Nat.le_succ (padicValNat p x)))).mp pow_padicValNat_dvd)
  by_contra hn
  have hi := (padicValNat_dvd_iff_le (p := p) hy).mpr (show padicValNat p x+1 ≤ padicValNat p y by omega)
  exact pow_succ_padicValNat_not_dvd hx ((he.dvd_iff (dvd_refl _)).mpr hi)

/-- A nonzero token divisible by `p` contributes too many factors of `p`. Hence
the valuation of the whole suffix comes just from its initial zero tokens. -/
private theorem trailing_val {p k x t : ℕ} [hp : Fact p.Prime] (hp10 : p ∣ 10)
    (hpv : padicValNat p 10 = 1) (hk : 32 ≤ k) (hx : x ≠ 0)
    (hb : padicValNat p x ≤ padicValNat p k+3) (d : Fin 10) (hd : d.val ≠ 0)
    (s : List (Fin 10))
    (hm : Nat.ModEq (p^(padicValNat p x+1)) x (10^t * value k (d::s))) :
    padicValNat p x = t := by
  let m := padicValNat p x+1
  have hp2 := hp.out.two_le
  have hlen : 1 ≤ (block k d).length := by rw [block_len]; exact le_max_left ..
  have hval : 0 < value k (d::s) := by rw [value_cons]; positivity
  have hv := val_congr hx (Nat.mul_ne_zero (by positivity) hval.ne') hm
  rw [padicValNat.mul (by positivity) hval.ne', padicValNat.pow, hpv, mul_one] at hv
  have hn : ¬p ∣ d.val := by
    intro hdiv
    have hd2 : 2 ≤ d.val := hp2.trans (Nat.le_of_dvd (by omega) hdiv)
    have hw : m ≤ (block k d).length := by have := width_gt p k hp2 hk d hd2; dsimp [m]; omega
    have hmle : m ≤ k := by have := val_budget p k hp2 hk; dsimp [m]; omega
    have hp1 := (pow_dvd_pow_of_dvd hdiv m).trans (Nat.pow_dvd_pow d.val hmle)
    have hp2' := (pow_dvd_pow_of_dvd hp10 m).trans (Nat.pow_dvd_pow 10 hw)
    have hpval : p^m ∣ value k (d::s) := by
      rw [value_cons]; exact dvd_add hp1 (dvd_mul_of_dvd_left hp2' _)
    exact pow_succ_padicValNat_not_dvd hx ((hm.dvd_iff (dvd_refl _)).mpr (dvd_mul_of_dvd_right hpval _))
  have hpow : ¬p ∣ d.val^k := fun h => hn (hp.out.dvd_of_dvd_pow h)
  have hwdvd : p ∣ 10^(block k d).length := hp10.trans (by simpa using (Nat.pow_dvd_pow 10 hlen))
  have hunit : ¬p ∣ value k (d::s) := by
    intro he
    rw [value_cons] at he
    exact hpow ((Nat.dvd_add_iff_left (dvd_mul_of_dvd_left hwdvd (value k s))).mpr he)
  simpa [padicValNat.eq_zero_of_not_dvd hunit] using hv

/-- The two possible balances between the valuations of the exponent. -/
private def Source (k : ℕ) (b : Fin 10) : Prop :=
  ((b.val = 3 ∨ b.val = 7) ∧ 4 ∣ k ∧ padicValNat 5 k = padicValNat 2 k + 1) ∨
    (b.val = 9 ∧ padicValNat 5 k = padicValNat 2 k + 2)

private theorem unit_valuations {b : Fin 10} {k : ℕ} (hb : 2 ≤ b.val) (hk : k ≠ 0) (hev : Even k)
    (hm : Nat.ModEq 10 (b.val^k) 1) :
    padicValNat 2 (b.val^k-1) ≤ padicValNat 2 k+3 ∧
    padicValNat 5 (b.val^k-1) ≤ padicValNat 5 k+3 ∧
    (padicValNat 2 (b.val^k-1) = padicValNat 5 (b.val^k-1) → Source k b) := by
  have hu (p : ℕ) (hp : p.Prime) (hd : p ∣ 10) : ¬p ∣ b.val := by
    intro h
    exact hp.not_dvd_one ((hm.dvd_iff hd).mp (h.pow hk))
  have h2 := hu 2 Nat.prime_two (by decide)
  have h5 := hu 5 (by decide) (by decide)
  have hb' : b.val = 3 ∨ b.val = 7 ∨ b.val = 9 := by have := b.isLt; omega
  have table : ∀ b : Fin 10, (b.val = 3 ∨ b.val = 7 ∨ b.val = 9) →
      5 ∣ b.val^4-1 ∧
      padicValNat 2 (b.val+1) + padicValNat 2 (b.val-1) = (if b.val = 3 then 3 else 4) ∧
      padicValNat 5 (b.val^4-1) = (if b.val = 7 then 2 else 1) := by decide +kernel
  obtain ⟨h4,hc2,hc5⟩ := table b hb'
  have hv2 := padicValNat.pow_two_sub_one (by omega : 1 < b.val) h2 hk hev
  rw [hc2] at hv2
  have hm5 := hm.of_dvd (by decide : 5 ∣ 10)
  have h5k := padicValNat.pow_sub_pow (p := 5) (by decide : Odd (5:ℕ))
    (show 1 < b.val^k from Nat.one_lt_pow hk hb) hm5.symm.dvd'
    (fun d => h5 ((show Nat.Prime 5 by decide).dvd_of_dvd_pow d)) (by decide : 4 ≠ 0)
  have h5b := padicValNat.pow_sub_pow (p := 5) (by decide : Odd (5:ℕ))
    (Nat.one_lt_pow (by decide : 4 ≠ 0) hb) h4
    (fun d => h5 ((show Nat.Prime 5 by decide).dvd_of_dvd_pow d)) hk
  have hsum : padicValNat 5 (b.val^k-1) = (if b.val = 7 then 2 else 1) + padicValNat 5 k := by
    simp only [one_pow, show padicValNat 5 4 = 0 by decide +kernel, add_zero, ← pow_mul] at h5k h5b
    rw [← h5k, Nat.mul_comm k 4, h5b, hc5]
  have hd4 (h : b.val = 3 ∨ b.val = 7) : 4 ∣ k := by
    have h4m : Nat.ModEq 5 (b.val^4) 1 := (Nat.modEq_of_dvd' (Nat.one_le_pow _ _ (by omega)) h4).symm
    have he : Nat.ModEq 5 (b.val^(k%4) * (b.val^4)^(k/4)) (b.val^(k%4)) := by
      simpa using (Nat.ModEq.refl (b.val^(k%4))).mul (h4m.pow (k/4))
    rw [← pow_mul, ← pow_add, Nat.mod_add_div] at he
    have ht : ∀ b : Fin 10, ∀ r : Fin 4, (b.val = 3 ∨ b.val = 7) →
        Nat.ModEq 5 (b.val^r.val) 1 → r.val = 0 := by decide
    exact Nat.dvd_of_mod_eq_zero (ht b ⟨k%4,by omega⟩ h (he.symm.trans hm5))
  unfold Source
  rcases hb' with h | h | h
  · have := hd4 (Or.inl h)
    simp [h] at hv2 hsum ⊢; omega
  · have := hd4 (Or.inr h)
    simp [h] at hv2 hsum ⊢; omega
  · simp [h] at hv2 hsum ⊢; omega

private theorem one_overlap {k : ℕ} (hk : 32 ≤ k) (hev : Even k) (b : Fin 10) (hb : b ≠ 1)
    (u v : List (Fin 10)) (he : ((1:Fin 10)::u).flatMap (block k) = (b::v).flatMap (block k)) :
    Source k b := by
  have hz : k ≠ 0 := by omega
  have hnum := congrArg (Nat.ofDigits 10) he
  change value k (1::u) = value k (b::v) at hnum
  rw [value_cons, value_cons] at hnum
  have hw1 : (block k 1).length = 1 := by simp [block_len]
  simp only [Fin.val_one, one_pow, hw1, pow_one] at hnum
  have hlen : 1 ≤ (block k b).length := by rw [block_len]; exact le_max_left ..
  have hten : 10 ∣ 10^(block k b).length := by simpa using Nat.pow_dvd_pow 10 hlen
  have hm : Nat.ModEq 10 (b.val^k) 1 := calc
    b.val^k ≡ b.val^k + 10^(block k b).length * value k v [MOD 10] := by
      simpa only [add_zero] using (Nat.ModEq.refl (b.val^k)).add
        (dvd_mul_of_dvd_left hten (value k v)).zero_modEq_nat
    _ = 1+10*value k u := hnum.symm
    _ ≡ 1 [MOD 10] := by simp [Nat.ModEq]
  have hb2 : 2 ≤ b.val := by
    have h1 : b.val ≠ 1 := fun e => hb (Fin.ext e)
    by_contra! hlt
    have h0 : b.val = 0 := by omega
    simp [h0, hz, Nat.ModEq] at hm
  have hlarge := Nat.one_lt_pow hz hb2
  obtain ⟨h2,h5,hbal⟩ := unit_valuations hb2 hz hev hm
  have heq : (b.val^k-1) + 10^(block k b).length * value k v = 10*value k u := by omega
  have hpos : value k u ≠ 0 := by intro h; rw [h,mul_zero] at heq; omega
  obtain ⟨z,d,s,hd,hu⟩ := split_zeros hz u hpos
  have htot : (b.val^k-1) + 10^(block k b).length * value k v = 10^(z+1)*value k (d::s) := by
    rw [heq, hu, pow_succ']; ac_rfl
  have hval (p : ℕ) [hp : Fact p.Prime] (hp10 : p ∣ 10) (hpv : padicValNat p 10 = 1)
      (hbound : padicValNat p (b.val^k-1) ≤ padicValNat p k+3) : padicValNat p (b.val^k-1) = z+1 := by
    apply trailing_val hp10 hpv hk (by omega) hbound d hd s
    rw [← htot]
    have hw := width_gt p k hp.out.two_le hk b hb2
    have hdiv := (pow_dvd_pow_of_dvd hp10 (padicValNat p (b.val^k-1)+1)).trans
      (Nat.pow_dvd_pow 10 (show padicValNat p (b.val^k-1)+1 ≤ (block k b).length by omega))
    simpa only [add_zero] using (Nat.ModEq.refl (b.val^k-1)).add
      (dvd_mul_of_dvd_left hdiv (value k v)).zero_modEq_nat
  exact hbal ((hval 2 (by decide) (by decide +kernel) h2).trans (hval 5 (by decide) (by decide +kernel) h5).symm)

private theorem large_decipherable {k : ℕ} (hk : 32 ≤ k) (hev : Even k)
    (h : ∀ b, Source k b → ∀ u v : List (Fin 10),
      (block k b).drop 1 ++ u.flatMap (block k) ≠ v.flatMap (block k)) :
    Function.Injective (List.flatMap (block k)) := by
  have no_match (b : Fin 10) (hb : b ≠ 1) (u v : List (Fin 10))
      (he : ((1:Fin 10)::u).flatMap (block k) = (b::v).flatMap (block k)) : False := by
    have h1 : block k (1:Fin 10) = [1] := by simp [block, Nat.digitsAppend]
    have hl : 1 ≤ (block k b).length := by rw [block_len]; exact le_max_left ..
    apply h b (one_overlap hk hev b hb u v he) v u
    have hdrop := congrArg (List.drop 1) he.symm
    simpa [List.flatMap_cons, h1, List.drop_append_of_le_length hl] using hdrop
  apply injective_of_head
  intro b c u v he
  by_contra hn
  have hh : block k b <+: block k c ∨ block k c <+: block k b := by
    rcases List.append_eq_append_iff.mp he with ⟨r,hr,_⟩ | ⟨r,hr,_⟩
    · exact Or.inl ⟨r,hr.symm⟩
    · exact Or.inr ⟨r,hr.symm⟩
  rcases hh with hh | hh
  · have hb : b = 1 := Fin.ext ((direct_prefix hk hh).resolve_left hn)
    subst b
    exact no_match c (Ne.symm hn) u v he
  · have hc : c = 1 := Fin.ext ((direct_prefix hk hh).resolve_left (Ne.symm hn))
    subst c
    exact no_match b hn v u he.symm

private def quotient (u v : List ℕ) : Finset (List ℕ) :=
  if u <+: v then {v.drop u.length} else ∅

private def seeds (k : ℕ) : Finset (List ℕ) :=
  Finset.univ.biUnion fun b : Fin 10 => (Finset.univ.erase b).biUnion fun c =>
    quotient (block k b) (block k c)

private def grow (k : ℕ) (S : Finset (List ℕ)) : Finset (List ℕ) :=
  S ∪ S.biUnion fun r => Finset.univ.biUnion fun b : Fin 10 =>
    quotient r (block k b) ∪ quotient (block k b) r

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
/-- Two rounds beyond the initial residuals give closed certificates for every
even exponent below the cutoff 32. -/
private theorem small_certificates : ∀ i : Fin 14,
    let k := 4+2*i.val
    Closed k (grow k (grow k (seeds k))) := by decide +kernel

private theorem decipherable_of_sources {k : ℕ} (hk : 4 ≤ k) (hev : Even k)
    (h : 32 ≤ k → ∀ b, Source k b → ∀ u v : List (Fin 10),
      (block k b).drop 1 ++ u.flatMap (block k) ≠ v.flatMap (block k)) :
    Function.Injective (List.flatMap (block k)) := by
  by_cases hl : 32 ≤ k
  · exact large_decipherable hl hev (h hl)
  obtain ⟨m,hm⟩ := hev
  have hr := small_certificates ⟨m-2,by omega⟩
  dsimp only at hr
  rw [show 4+2*(m-2) = k by omega] at hr
  exact decipherable_of_closed hr

/-- All the remaining even exponents are divisible by 250. -/
private theorem source_multiple {k : ℕ} {b : Fin 10} (hk : k ≠ 0) (hev : Even k) (hex : Source k b) : 250 ∣ k := by
  have h2 : 2 ∣ k := even_iff_two_dvd.mp hev
  have hval : 3 ≤ padicValNat 5 k := by
    rcases hex with ⟨_,h4,h5⟩ | ⟨_,h5⟩
    · have := (padicValNat_dvd_iff_le (p := 2) (n := 2) hk).mp h4; omega
    · have := (padicValNat_dvd_iff_le (p := 2) (n := 1) hk).mp h2; omega
  have h125 : 125 ∣ k := (padicValNat_dvd_iff_le hk).mpr hval
  exact (show Nat.Coprime 2 125 by decide).mul_dvd_of_dvd_of_dvd h2 h125

/-- The original rationality implication away from the two valuation cases. -/
theorem rational_outside_valuation_cases {k : ℕ} (hk : 4 ≤ k) (hev : Even k)
    (h37 : ¬ (4 ∣ k ∧ padicValNat 5 k = padicValNat 2 k + 1))
    (h9 : padicValNat 5 k ≠ padicValNat 2 k + 2) (a : ℕ → ℕ) (ha : ∀ i, a i < 10)
    (hq : ¬ Irrational (beta k a)) : ¬ Irrational (alpha a) := by
  apply rational_of_decipherable k _ a ha hq
  apply decipherable_of_sources hk hev
  rintro _ b (⟨_,hv⟩ | ⟨_,hv⟩)
  · exact (h37 hv).elim
  · exact (h9 hv).elim

/-- Every admissible exponent outside the multiples of 250 satisfies the rationality implication. -/
theorem rational_of_not_dvd_250 {k : ℕ} (hk : 4 ≤ k) (hev : Even k) (h250 : ¬ 250 ∣ k)
    (a : ℕ → ℕ) (ha : ∀ i, a i < 10) (hq : ¬ Irrational (beta k a)) :
    ¬ Irrational (alpha a) := by
  apply rational_of_decipherable k _ a ha hq
  apply decipherable_of_sources hk hev
  exact fun _ _ hs => (h250 (source_multiple (by omega) hev hs)).elim

/-- Rule out completion of the residual from `3^k` or `7^k` in the first valuation case. -/
def H1 : Prop := ∀ k : ℕ, 32 ≤ k → 4 ∣ k → padicValNat 5 k = padicValNat 2 k + 1 →
    let f (d : Fin 10) := Nat.digitsAppend 10 (max 1 (Nat.digits 10 (d.val^k)).length) (d.val^k)
    ∀ b : Fin 10, (b.val = 3 ∨ b.val = 7) →
    ∃ S ∈ (Finset.univ.biUnion (fun d : Fin 10 => (f d).tails.toFinset)).powerset,
      (f b).drop 1 ∈ S ∧ [] ∉ S ∧ ∀ r ∈ S, ∀ d : Fin 10,
        (r <+: f d → (f d).drop r.length ∈ S) ∧ (f d <+: r → r.drop (f d).length ∈ S)

/-- Rule out completion of the residual from `9^k` in the second valuation case. -/
def H2 : Prop := ∀ k : ℕ, 32 ≤ k → Even k → padicValNat 5 k = padicValNat 2 k + 2 →
    let f (d : Fin 10) := Nat.digitsAppend 10 (max 1 (Nat.digits 10 (d.val^k)).length) (d.val^k)
    ∃ S ∈ (Finset.univ.biUnion (fun d : Fin 10 => (f d).tails.toFinset)).powerset,
      (f 9).drop 1 ∈ S ∧ [] ∉ S ∧ ∀ r ∈ S, ∀ d : Fin 10,
        (r <+: f d → (f d).drop r.length ∈ S) ∧ (f d <+: r → r.drop (f d).length ∈ S)

theorem main : H1 → H2 → type_of% @OMA.S_mo_151131.main := by
  intro h37 h9 k hk hev a ha hq
  apply rational_of_decipherable k _ a ha hq
  apply decipherable_of_sources hk hev
  intro hl b hs
  apply (residual_certificate_iff (block k) ((block k b).drop 1) ⟨b, List.drop_suffix ..⟩).mpr
  rcases hs with ⟨hb,h4,hv⟩ | ⟨hb,hv⟩
  · exact h37 k hl h4 hv b hb
  · have he : b = 9 := Fin.ext hb
    subst b
    exact h9 k hl hev hv

end OMA.R_mo_151131_R1
