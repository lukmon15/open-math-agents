import TriangleCounterBackend
import TriangleController

namespace GraphIsoResearch.TriangleClassifierMachine

open Turing TriangleCounterProgram TriangleCounterSimulation TriangleController
open scoped Classical

private abbrev LocalLabels := Labels program

private noncomputable def body : Body LocalLabels :=
  compile (TriangleCounterBackend.backend []) program internal finish

private def first : Label LocalLabels := entry program internal finish

private noncomputable def matrixClassifier :
    TM2ComputableInPolyTime TriangleInput.encoding
      Computability.encodeBool TriangleClassification.classify :=
  TriangleController.compute body first (by
      intro bits s
      let p := control body first
      apply simulate (TriangleCounterBackend.backend bits) bits p
        (TriangleCounterBackend.sound bits p) program program_valid internal finish _ s
      intro l
      change compile (TriangleCounterBackend.backend []) program internal finish l =
        compile (TriangleCounterBackend.backend bits) program internal finish l
      exact TriangleCounterBackend.compile_eq _ _ _ _ _ _)

open OMA.S_wpc_graph_isomorphism_in_p

/-- Classify each component and dispatch two arbitrary polynomial-time branch
tests, with a clean Boolean rejection on mixed triangle status. -/
theorem decides :
    ∃ q : FiniteGraph → Bool,
      Nonempty (TM2ComputableInPolyTime encodeGraph encodeBool q) ∧
      (∀ g, q g = true ↔ g.graph.CliqueFree 3) ∧
      ∀ a b : FiniteGraph × FiniteGraph → Bool,
        Nonempty (TM2ComputableInPolyTime encodeGraphPair encodeBool a) →
        Nonempty (TM2ComputableInPolyTime encodeGraphPair encodeBool b) →
        Nonempty (TM2ComputableInPolyTime encodeGraphPair encodeBool
          (fun p => if q p.1 then (if q p.2 then a p else false)
                    else (if q p.2 then false else b p))) :=
  TriangleClassification.dispatch_of_scan matrixClassifier

end GraphIsoResearch.TriangleClassifierMachine
