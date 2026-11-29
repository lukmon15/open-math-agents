import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Ring

/-! A three-term bound for diagonal choices among pairs of independent
permutations. The proof uses only the triangle inequality for mismatch counts
and invariance under simultaneous row reindexing. -/

namespace GraphIsoResearch.QuadraticRounding

variable {V W : Type*}

/-- The set of coordinates at which two Boolean functions differ. -/
def mismatches [Fintype V] (a b : V → Bool) : Finset V :=
  Finset.univ.filter (fun v => a v ≠ b v)

/-- Hamming distance, given by the number of mismatched coordinates. -/
def distance [Fintype V] (a b : V → Bool) : ℕ :=
  (mismatches a b).card

@[simp] theorem mem_mismatches [Fintype V] (a b : V → Bool) (v : V) :
    v ∈ mismatches a b ↔ a v ≠ b v := by
  simp [mismatches]

theorem distance_symm [Fintype V] (a b : V → Bool) : distance a b = distance b a := by
  unfold distance
  congr 1
  ext i
  simp only [mem_mismatches, ne_comm]

theorem distance_triangle [Fintype V] (a b c : V → Bool) :
    distance a c ≤ distance a b + distance b c := by
  classical
  have sub : mismatches a c ⊆ mismatches a b ∪ mismatches b c := by
    intro v hv
    have h := (mem_mismatches a c v).mp hv
    by_cases hab : a v = b v
    · exact Finset.mem_union_right _ ((mem_mismatches b c v).mpr (fun hbc => h (hab.trans hbc)))
    · exact Finset.mem_union_left _ ((mem_mismatches a b v).mpr hab)
  exact (Finset.card_le_card sub).trans (Finset.card_union_le _ _)

theorem distance_reindex [Fintype V] [Fintype W] (e : V ≃ W) (a b : W → Bool) :
    distance (a ∘ e) (b ∘ e) = distance a b := by
  unfold distance
  have h : (mismatches (a ∘ e) (b ∘ e)).map e.toEmbedding = mismatches a b := by
    ext w
    constructor
    · intro hw
      obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hw
      exact (mem_mismatches a b _).mpr ((mem_mismatches (a ∘ e) (b ∘ e) v).mp hv)
    · intro hw
      refine Finset.mem_map.mpr ⟨e.symm w, (mem_mismatches _ _ _).mpr ?_, e.apply_symm_apply w⟩
      change a (e (e.symm w)) ≠ b (e (e.symm w))
      simpa only [e.apply_symm_apply] using (mem_mismatches a b w).mp hw
  rw [← h, Finset.card_map]

/-- A Boolean matrix with its rows and columns reindexed independently. -/
def pull (B : V × V → Bool) (p q : Equiv.Perm V) (v : V × V) : Bool :=
  B (p v.1, q v.2)

/-- The discrepancy under independent row and column permutations. -/
def discrepancy [Fintype V] (A B : V × V → Bool) (p q : Equiv.Perm V) : ℕ :=
  distance A (pull B p q)

theorem common_row_invariance [Fintype V] (B : V × V → Bool) (p r q s : Equiv.Perm V) :
    distance (pull B p q) (pull B p s) = distance (pull B r q) (pull B r s) := by
  let e : V × V ≃ V × V := (p.trans r.symm).prodCongr (Equiv.refl V)
  have left : pull B p q = pull B r q ∘ e := by
    funext x
    simp [e, pull, Function.comp_def]
  have right : pull B p s = pull B r s ∘ e := by
    funext x
    simp [e, pull, Function.comp_def]
  rw [left, right, distance_reindex]

/-- A diagonal discrepancy is at most the sum of three off-diagonal ones. -/
theorem diagonal_le_three [Fintype V] (A B : V × V → Bool) (p q r : Equiv.Perm V) :
    discrepancy A B p p ≤ discrepancy A B p q + discrepancy A B r q + discrepancy A B r p := by
  unfold discrepancy
  have h₁ := distance_triangle A (pull B p q) (pull B p p)
  have h₂ := distance_triangle (pull B r q) A (pull B r p)
  rw [distance_symm (pull B r q) A] at h₂
  rw [common_row_invariance B p r q p] at h₁
  omega

section Weighted

open scoped BigOperators

variable {I : Type*} [Fintype I]

/-- The weighted mean of a function on the finite list of candidate choices. -/
def mean (weight value : I → ℚ) : ℚ :=
  ∑ i, weight i * value i

private theorem mean_mono {weight f g : I → ℚ} (nonneg : ∀ i, 0 ≤ weight i)
    (h : ∀ i, f i ≤ g i) : mean weight f ≤ mean weight g :=
  Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (h i) (nonneg i))

private theorem mean_add (weight f g : I → ℚ) :
    mean weight (fun i => f i + g i) = mean weight f + mean weight g := by
  simp only [mean, mul_add, Finset.sum_add_distrib]

private theorem mean_const (weight : I → ℚ) (total : (∑ i, weight i) = 1) (c : ℚ) :
    mean weight (fun _ => c) = c := by
  simp only [mean, ← Finset.sum_mul, total, one_mul]

private theorem mean_comm (weight : I → ℚ) (f : I → I → ℚ) :
    mean weight (fun i => mean weight (f i)) = mean weight (fun j => mean weight (fun i => f i j)) := by
  simp only [mean, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_left_comm]

/-- The expected off-diagonal discrepancy of two independent choices. -/
def offMean [Fintype V] (A B : V × V → Bool) (perm : I → Equiv.Perm V) (weight : I → ℚ) : ℚ :=
  mean weight (fun i => mean weight (fun j => discrepancy A B (perm i) (perm j)))

/-- Averaging the deterministic inequality over three independent choices
bounds the expected diagonal cost by three times the independent cost. -/
theorem mean_diagonal_le_three [Fintype V] (A B : V × V → Bool)
    (perm : I → Equiv.Perm V) (weight : I → ℚ) (nonneg : ∀ i, 0 ≤ weight i)
    (total : (∑ i, weight i) = 1) :
    mean weight (fun i => discrepancy A B (perm i) (perm i)) ≤
      3 * offMean A B perm weight := by
  let cost i j : ℚ := discrepancy A B (perm i) (perm j)
  have h (i j k : I) : cost i i ≤ cost i j + cost k j + cost k i := by
    change (↑(discrepancy A B (perm i) (perm i)) : ℚ) ≤ _
    have hnat := diagonal_le_three A B (perm i) (perm j) (perm k)
    simpa only [cost, Nat.cast_add] using (Nat.cast_le.mpr hnat :
      (↑(discrepancy A B (perm i) (perm i)) : ℚ) ≤ ↑_)
  have averaged := mean_mono nonneg (fun i => mean_mono nonneg (fun j => mean_mono nonneg (h i j)))
  simp only [mean_add, mean_const weight total] at averaged
  have swap := mean_comm weight cost
  change mean weight (fun i => cost i i) ≤ 3 * mean weight (fun i => mean weight (cost i))
  rw [← swap] at averaged
  calc
    _ ≤ _ := averaged
    _ = _ := by ring

/-- Some single permutation achieves at most three times the independent cost. -/
theorem exists_diagonal_le_three_mean [Fintype V] (A B : V × V → Bool)
    (perm : I → Equiv.Perm V) (weight : I → ℚ) (nonneg : ∀ i, 0 ≤ weight i)
    (total : (∑ i, weight i) = 1) :
    ∃ i, 0 < weight i ∧ (discrepancy A B (perm i) (perm i) : ℚ) ≤
      3 * offMean A B perm weight := by
  classical
  let target := 3 * offMean A B perm weight
  let cost i : ℚ := discrepancy A B (perm i) (perm i)
  change ∃ i, 0 < weight i ∧ cost i ≤ target
  by_contra! hn
  have positive : ∃ i : I, 0 < weight i := by
    by_contra! h
    have zero (i : I) : weight i = 0 := le_antisymm (h i) (nonneg i)
    simp [zero] at total
  have strict : mean weight (fun _ => target) < mean weight cost := by
    apply Finset.sum_lt_sum
    · intro i _
      by_cases h : 0 < weight i
      · exact (mul_lt_mul_of_pos_left (hn i h) h).le
      · have zero : weight i = 0 := le_antisymm (le_of_not_gt h) (nonneg i)
        simp [zero]
    · obtain ⟨i, h⟩ := positive
      exact ⟨i, Finset.mem_univ _, mul_lt_mul_of_pos_left (hn i h) h⟩
  rw [mean_const weight total] at strict
  exact (not_lt_of_ge (mean_diagonal_le_three A B perm weight nonneg total)) strict

end Weighted

end GraphIsoResearch.QuadraticRounding
