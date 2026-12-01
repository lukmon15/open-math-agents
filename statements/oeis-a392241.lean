import Mathlib

/-!
# A392241: three terms of the greedy sequence A389544

Source: https://oeis.org/A392241
Greedy rule: https://oeis.org/A389544
Credit: @retiredrats

A389544 starts with 2. Each subsequent term is the least larger integer that
keeps the products of all nonempty contiguous blocks distinct. A392241 takes
the terms at positions that are powers of ten, using one-based indexing.
The OEIS comments give three numerical predictions and the entry's extension
credits Touch Sungkawichai with verifying the first two.
-/

namespace OMA.S_oeis_a392241

/-- Products ending at the last term include 1 for the empty suffix.
`used` contains the products of all nonempty contiguous blocks so far. -/
structure ProductState where
  last : ℕ
  endings : Finset ℕ+
  used : Finset ℕ

/-- Appending `k` creates a product `k*p` for each old suffix product `p`.
The suffix products are distinct because every term is at least two. -/
def admissible (s : ProductState) (k : ℕ) : Prop :=
  s.last < k ∧ ∀ p ∈ s.endings, k * (p : ℕ) ∉ s.used

noncomputable def extend (s : ProductState) : ProductState := by
  classical
  have existsNext : ∃ k, admissible s k := by
    let bound := s.last + s.used.sup id + 1
    refine ⟨bound, by dsimp [bound]; omega, ?_⟩
    intro p _ h
    have upper : bound * (p : ℕ) ≤ s.used.sup id := Finset.le_sup (f := id) h
    have lower : bound ≤ bound * (p : ℕ) := Nat.le_mul_of_pos_right _ p.2
    dsimp [bound] at upper lower
    omega
  let k := Nat.find existsNext
  have hk : 0 < k := lt_of_le_of_lt (Nat.zero_le _) (Nat.find_spec existsNext).1
  let newProducts := s.endings.image (fun p => (⟨k, hk⟩ : ℕ+) * p)
  exact ⟨k, insert 1 newProducts, s.used ∪ newProducts.image (fun p => (p : ℕ))⟩

/-- After `n` extensions of the initial singleton, the last term is A389544(n+1). -/
noncomputable def after : ℕ → ProductState
  | 0 => ⟨2, {1, 2}, {2}⟩
  | n + 1 => extend (after n)

/-- The term at position `10^n` in the one-based sequence A389544. -/
noncomputable def a392241 (n : ℕ) : ℕ := (after (10 ^ n - 1)).last

theorem main :
    a392241 7 = 10003376 ∧ a392241 8 = 100010472 ∧ a392241 9 = 1000032642 := by
  sorry

end OMA.S_oeis_a392241
