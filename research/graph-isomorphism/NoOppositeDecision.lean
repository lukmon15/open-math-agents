import ConePreprocessing
import MachineComposition
import MachinePairDriver
import RobustDecisionEquivalence

namespace GraphIsoResearch.NoOppositeDecision

open OMA.S_wpc_graph_isomorphism_in_p Turing
open scoped Classical

/-- A total polynomial-time machine with a correctness guarantee for pairs
whose two graphs both satisfy the given promise. -/
def Decision (P : FiniteGraph → Prop) : Prop :=
  ∃ a : FiniteGraph × FiniteGraph → Bool,
    Nonempty (TM2ComputableInPolyTime encodeGraphPair encodeBool a) ∧
    ∀ g h, P g → P h → a (g,h) = isIsomorphic (g,h)

/-- No two closed neighborhoods are complements. -/
def NoOpposites (g : FiniteGraph) : Prop :=
  ∀ x y, ¬ LiftAntipodes.Opposite g.graph x y

def HasUniversal (g : FiniteGraph) : Prop := ∃ v, g.graph.IsUniversal v

theorem of_cone_machine (prep : TM2ComputableInPolyTime encodeGraph encodeGraph ConeQuery.query)
    {P : FiniteGraph → Prop} (covers : ∀ g, P (ConeQuery.query g)) :
    Decision P ↔ type_of% @OMA.S_wpc_graph_isomorphism_in_p.main := by
  constructor
  · rintro ⟨a,⟨m⟩,ha⟩
    have eq : (a ∘ fun p : FiniteGraph × FiniteGraph =>
        (ConeQuery.query p.1,ConeQuery.query p.2)) = isIsomorphic := by
      funext ⟨g,h⟩
      exact (ha _ _ (covers g) (covers h)).trans (ConeQuery.correct g h)
    rw [← eq]
    exact ⟨MachineComposition.compose (MachinePairDriver.computeGraphPairs prep) m⟩
  · intro decider
    exact ⟨isIsomorphic,decider,fun _ _ _ _ => rfl⟩

/-- Even a correctness guarantee restricted to graphs with a universal vertex
and without complementary closed neighborhoods suffices for arbitrary inputs. -/
theorem joint_iff_unrestricted :
    Decision (fun g => HasUniversal g ∧ NoOpposites g) ↔
      type_of% @OMA.S_wpc_graph_isomorphism_in_p.main :=
  of_cone_machine ConePreprocessing.compute (fun g =>
    ⟨⟨ConeQuery.apex g,ConeQuery.universal g⟩,ConeQuery.no_opposites g⟩)

theorem iff_unrestricted : Decision NoOpposites ↔
    type_of% @OMA.S_wpc_graph_isomorphism_in_p.main :=
  of_cone_machine ConePreprocessing.compute ConeQuery.no_opposites

theorem iff_robust : Decision NoOpposites ↔ OMA.R_wpc_graph_isomorphism_in_p_R1_H2_R1_H2_R1.H2 :=
  iff_unrestricted.trans RobustDecisionEquivalence.iff_unrestricted.symm

end GraphIsoResearch.NoOppositeDecision
