import Mathlib.Data.List.ProdSigma
import Mathlib.Logic.Equiv.Defs

/-! Once a proposed quotient alignment is fixed, checking all triangles through
one root exactly determines whether its signs can be matched by flipping fibers. -/

namespace GraphIsoResearch.LiftParity

variable {V W : Type*}

/-- The sign sum of a triangle through the root. For undirected signs the
last edge is written in the same orientation as the first. -/
def triangle (sign : V → V → Bool) (root u v : V) : Bool :=
  (sign root u ^^ sign u v) ^^ sign root v

/-- Difference of two edge signs after applying the proposed quotient alignment. -/
def difference (s : V → V → Bool) (t : W → W → Bool) (p : V ≃ W) (u v : V) : Bool :=
  s u v ^^ t (p u) (p v)

private theorem triangle_cancel :
    ∀ a b c a' b' c' : Bool, ((a ^^ b) ^^ c) = ((a' ^^ b') ^^ c') ↔
      (b ^^ b') = ((a ^^ a') ^^ (c ^^ c')) := by decide

private theorem flip_cancel :
    ∀ r u v : Bool, ((r ^^ u) ^^ (r ^^ v)) = (u ^^ v) := by decide

/-- Compare the two signatures on each triangle through the given root.
Repeated vertices are harmless for graph signs, whose diagonal bits are zero.
The forward implication constructs the flip at a vertex from the sign difference
between the root and that vertex. -/
theorem rooted_parity_iff_flip (s : V → V → Bool) (t : W → W → Bool)
    (p : V ≃ W) (root : V) :
    (∀ u v, triangle s root u v = triangle t (p root) (p u) (p v)) ↔
      ∃ flip : V → Bool, ∀ u v, difference s t p u v = (flip u ^^ flip v) := by
  have h (u v : V) :
      triangle s root u v = triangle t (p root) (p u) (p v) ↔
        difference s t p u v = (difference s t p root u ^^ difference s t p root v) :=
    triangle_cancel _ _ _ _ _ _
  constructor
  · intro ht
    exact ⟨difference s t p root, fun u v => (h u v).1 (ht u v)⟩
  · rintro ⟨flip, hf⟩ u v
    apply (h u v).2
    rw [hf u v, hf root u, hf root v, flip_cancel]

/-- The list of pairs tested by the rooted triangle check. -/
def rootPairs (n : ℕ) : List (Fin n × Fin n) :=
  (List.finRange n).product (List.finRange n)

theorem rootPairs_length (n : ℕ) : (rootPairs n).length = n ^ 2 := by
  calc
    (rootPairs n).length = (List.finRange n).length * (List.finRange n).length :=
      List.length_product _ _
    _ = n ^ 2 := by simp [Nat.pow_succ]

/-- The checker tests at most one triangle parity comparison for each listed pair. -/
def check {n : ℕ} (s t : Fin n → Fin n → Bool) (p : Equiv.Perm (Fin n)) (root : Fin n) : Bool :=
  (rootPairs n).all (fun pair =>
    triangle s root pair.1 pair.2 == triangle t (p root) (p pair.1) (p pair.2))

theorem check_eq_true_iff {n : ℕ} (s t : Fin n → Fin n → Bool)
    (p : Equiv.Perm (Fin n)) (root : Fin n) :
    check s t p root = true ↔ ∃ flip : Fin n → Bool,
      ∀ u v, difference s t p u v = (flip u ^^ flip v) := by
  rw [← rooted_parity_iff_flip s t p root, check, List.all_eq_true]
  constructor
  · intro h u v
    simpa using h (u, v) (List.mem_product.mpr ⟨List.mem_finRange u, List.mem_finRange v⟩)
  · rintro h ⟨u, v⟩ _
    simpa using h u v

end GraphIsoResearch.LiftParity
