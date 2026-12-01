import Mathlib

/-!
# Adjacency-cospectral graphs can differ arbitrarily in metric dimension

Source: https://mathoverflow.net/questions/142344, question (3).
The conclusion uses actual graph distance. A resolving set for the first graph
has at least `4*(k+1)` vertices; a resolving set of size `3*(k+1)+1` exists for the second.
-/
namespace OMA.S_mo_142344

def Resolves {V : Type} (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ x y : V, x ≠ y → ∃ s ∈ S, G.dist x s ≠ G.dist y s

theorem main : ∀ k : ℕ,
    ∃ (G H : SimpleGraph (Option (Fin (k+1) × Fin 8)))
      (dg : DecidableRel G.Adj) (dh : DecidableRel H.Adj),
        G.Connected ∧ H.Connected ∧
        (letI := dg; (G.adjMatrix ℚ).charpoly) =
          (letI := dh; (H.adjMatrix ℚ).charpoly) ∧
        (∀ S, Resolves G S → 4*(k+1) ≤ S.card) ∧
        ∃ T, Resolves H T ∧ T.card = 3*(k+1)+1 := by
  sorry

end OMA.S_mo_142344
