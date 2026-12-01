import Mathlib

namespace OMA.S_mo_293622

/-- The coloring is evaluated only on subsets of the union of the blocks.
The variable blocks are indexed by their prescribed minimum elements. -/
private def hasColoring {n : ℕ} (a : Fin n → ℕ) : Prop :=
  ∀ A : Fin n → Finset ℤ,
    (∀ i, (A i).card = a i) →
    (∀ i j, i < j → ∀ x ∈ A i, ∀ y ∈ A j, x < y) →
    let U := Finset.univ.biUnion A
    ∃ color : Finset ℤ → Bool,
      ∀ (k : Fin n) (base : Finset ℤ) (B : {x : ℤ // x ∈ A k} → Finset ℤ),
        base ⊆ U → (∀ x, B x ⊆ U) →
        (∀ x, Disjoint base (B x)) → Pairwise (fun x y => Disjoint (B x) (B y)) →
        (∀ x, B x ∩ A k = {x.val} ∧ IsLeast (↑(B x) : Set ℤ) x.val) →
        ∃ I J : Finset {x : ℤ // x ∈ A k},
          color (base ∪ I.biUnion B) ≠ color (base ∪ J.biUnion B)

/-- MathOverflow 293622. Can the block sizes be chosen in an infinite
sequence for which every finite prefix admits the requested coloring? -/
theorem main :
    ∃ a : ℕ → ℕ, (∀ i, 0 < a i) ∧
      ∀ m : ℕ, hasColoring (fun i : Fin (m + 1) => a i.val) := by
  sorry

end OMA.S_mo_293622
