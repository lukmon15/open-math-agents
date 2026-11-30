import PartialQueryOracle

namespace GraphIsoResearch.GuardedPartialQuery

open OMA.S_wpc_graph_isomorphism_in_p PartialAntipodes PartialAntipodalQuery PartialQueryOracle

variable {n m : ℕ}
variable (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
variable (H : SimpleGraph (Fin m)) [DecidableRel H.Adj]

def Compatible := n = m ∧ (exceptional G).card = (exceptional H).card
instance : Decidable (Compatible G H) := inferInstanceAs (Decidable (_ ∧ _))

theorem compatible_of_iso (e : G ≃g H) : Compatible G H := by
  refine ⟨by simpa using Fintype.card_congr e.toEquiv,?_⟩
  rw [← exceptional_map G H e,Finset.card_map]

/-- Skip all oracle calls when either preserved count differs. -/
def run (oracle : List Bool → Bool) : Bool :=
  if Compatible G H then decidePair G H oracle else false

theorem correct (oracle : List Bool → Bool)
    (good : ∀ (A B : FiniteGraph) [DecidableRel A.graph.Adj] [DecidableRel B.graph.Adj],
      (∀ u v, ¬ LiftAntipodes.Opposite A.graph u v) →
      (∀ u v, ¬ LiftAntipodes.Opposite B.graph u v) →
      oracle (encodeGraphPair (A,B)) = isIsomorphic (A,B)) :
    run G H oracle = isIsomorphic (⟨n,G⟩,⟨m,H⟩) := by
  by_cases h : Compatible G H
  · rw [run,if_pos h]
    exact decidePair_correct_of_no_opposites G H oracle good
  · rw [run,if_neg h]
    symm
    apply decide_eq_false_iff_not.mpr
    rintro ⟨e⟩
    exact h (compatible_of_iso G H e)

/-- For any target passing the two guards, every candidate costs the same
number of vertices on both sides. No hypothesis of isomorphism is needed. -/
theorem query_profile (positive : 0 < n) (exception_exists : (exceptional G).Nonempty)
    (pass : Compatible G H) :
    (candidates G H (chosenRoot G positive)).length = (exceptional G).card ∧
    ∀ r s, 2*(query G r).n = n+(exceptional G).card+14 ∧ (query G r).n = (query H s).n := by
  obtain ⟨orders,counts⟩ := pass
  refine ⟨(exceptional_queries G H _ (chosen_exceptional G _ exception_exists)).trans counts.symm,?_⟩
  intro r s
  have a := PartialAntipodalQuery.order G r
  have b := PartialAntipodalQuery.order H s
  exact ⟨a,by omega⟩

end GraphIsoResearch.GuardedPartialQuery
