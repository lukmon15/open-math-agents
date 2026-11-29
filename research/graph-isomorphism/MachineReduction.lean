import MachineCompare
import MachineComposition
import CanonicalWord

/-! Machine-level sufficient conditions for the exact graph-isomorphism target.
The combinatorial word equality test is implemented by a concrete stack machine.
The hypothesis about producing the words includes its running time and all
changes from the official graph-pair encoding. -/

namespace OMA.S_wpc_graph_isomorphism_in_p

open Turing GraphIsoResearch

private theorem solve_via_words (words : FiniteGraph × FiniteGraph → List Bool × List Bool)
    (correct : ∀ p : FiniteGraph × FiniteGraph, (words p).1 = (words p).2 ↔ Nonempty (p.1.graph ≃g p.2.graph))
    (prep : TM2ComputableInPolyTime encodeGraphPair MachineCompare.encodePair words) :
    type_of% @main := by
  have h : MachineCompare.equalWords ∘ words = isIsomorphic := by
    funext p
    apply Bool.eq_iff_iff.mpr
    simp [MachineCompare.equalWords, isIsomorphic, correct]
  have machine := MachineComposition.compose prep MachineCompare.compute
  rw [h] at machine
  exact ⟨machine⟩

/-- Any complete invariant can be used, provided the two output words can be
produced within polynomial time on the actual input encoding. -/
theorem solve_of_invariant (word : FiniteGraph → List Bool)
    (complete : ∀ G H, word G = word H ↔ Nonempty (G.graph ≃g H.graph))
    (prep : TM2ComputableInPolyTime encodeGraphPair MachineCompare.encodePair
      (fun p => (word p.1, word p.2))) : type_of% @main :=
  solve_via_words _ (fun p => complete p.1 p.2) prep

theorem solve_of_canonical_words
    (prep : TM2ComputableInPolyTime encodeGraphPair MachineCompare.encodePair
      (fun p => (canWord p.1, canWord p.2))) : type_of% @main :=
  solve_of_invariant canWord canWord_eq_iff prep

/-- A pair-dependent alignment also suffices. The first two hypotheses certify
that each output represents its own input. Equality for isomorphic inputs is
enough, since injectivity of the encoding excludes equality on negative inputs. -/
theorem solve_of_alignment (align : FiniteGraph × FiniteGraph → FiniteGraph × FiniteGraph)
    (left_ok : ∀ p : FiniteGraph × FiniteGraph, Nonempty (p.1.graph ≃g (align p).1.graph))
    (right_ok : ∀ p : FiniteGraph × FiniteGraph, Nonempty (p.2.graph ≃g (align p).2.graph))
    (agree : ∀ p : FiniteGraph × FiniteGraph, Nonempty (p.1.graph ≃g p.2.graph) → (align p).1 = (align p).2)
    (prep : TM2ComputableInPolyTime encodeGraphPair MachineCompare.encodePair
      (fun p => (encodeGraph (align p).1, encodeGraph (align p).2))) : type_of% @main := by
  apply solve_via_words _ _ prep
  intro p
  constructor
  · intro h
    have he := encodeGraph_injective h
    obtain ⟨e⟩ := left_ok p
    obtain ⟨f⟩ := right_ok p
    rw [he] at e
    exact ⟨e.trans f.symm⟩
  · intro h
    exact congrArg encodeGraph (agree p h)

end OMA.S_wpc_graph_isomorphism_in_p
