#!/usr/bin/env bash
# Check against the same formal-conjectures checkout used by tools/oma.sh.
set -euo pipefail
src="$(cd "$(dirname "$0")" && pwd)"
root="$(cd "$src/../.." && pwd)"
fc="${OMA_FC:-$root/.oma/formal-conjectures}"
build="$(mktemp -d)"
trap 'rm -rf "$build"' EXIT
mkdir "$build/OMAStatements" "$build/OMAReductions"
statement=OMAStatements/S_wpc_graph_isomorphism_in_p
cp "$root/statements/wpc-graph-isomorphism-in-p.lean" "$build/$statement.lean"
reduction=OMAReductions/R_wpc_graph_isomorphism_in_p_R1
cp "$root/reductions/wpc-graph-isomorphism-in-p.R1.lean" "$build/$reduction.lean"

# Generate the project import, just as tools/check.sh does. Its upstream main
# contains the open conjecture. The axiom checks below detect any dependence on it.
cd "$fc"
lake env bash -eu -o pipefail -c '
  src=$1
  build=$2
  statement=$3
  reduction=$4
  cd "$build"
  export LEAN_PATH="$build:$LEAN_PATH"
  lean -o "$statement.olean" "$statement.lean"
  lean -DwarningAsError=true -o "$reduction.olean" "$reduction.lean"
  for module in Encoding PermutationSearch ExactDecision Cone Bipartite ConnectedBipartite \
      VertexSignature RootWalkSearch SpectralMoments WalkMoments RepeatedMoments SpectralCells SpectralCellMaps SpectralSigns \
      TranslationBlocks TranslationCandidates WalkDefect WalkPins WalkPinSearch WalkDefectSearch PairClasses PairPropagation MatchingConstraints SpectralRank SpectralJoin SpectralGadget \
      SpectralEmbedding SpectralNullity SpectralComplement SpectralDoubleEmbedding SpectralObstruction \
      MachineStacks MachineSimulation MachineGrowth MachineComposition MachineCompare CanonicalWord \
      MachineReduction MachineColorQueries OrdinaryQueries AlignmentSearch PinnedColors DecisionSearch \
      LiftOverlap LiftAlignment LiftCancellation LiftGeometry LiftParity LiftParityIso CompleteLift \
      QuadraticMatching QuadraticResidual QuadraticDecision QuadraticRounding QuadraticTrap \
      QuadraticSupport PendantPaths CrossAlignment QuadraticMask QuadraticCrossFace \
      LiftBitLayout LiftFraming LiftHeader LiftPreprocess LiftPromise LiftSize StreamTransferMachine \
      LiftDelimiterMachine LiftUnframeMachine LiftHeaderMachine LiftFramedHeader LiftRowMachine \
      LiftMarkedRow LiftRowLayout LiftIndexedEmitMachine LiftMarkMachine LiftCounterMachine LiftStreaming \
      LiftStreamPair LiftCellMachine LiftCellSchedule LiftScheduleMachine LiftCellWorkspace LiftGraphStart \
      LiftVertexMachine LiftPlanMachine LiftIndexedPlan LiftInitMachine LiftRowFlush LiftRowPass \
      LiftSeparator MachinePorts MachineRetain LiftGraphCount PromiseDiameter CrownProfiles LiftReductionAudit LiftMatrixDriver LiftTableEval \
      MachinePairMap MachinePairTransfer MachinePairMapCalls MachinePairDriver LiftTableGen \
      LiftFinishMatrix LiftWholeGraph LiftWholeHead LiftWholeTail LiftWholeClock LiftPreprocessingProof LiftDecisionEquivalence \
      LiftAntipodes BlowupCancel TwinMatching SwitchedFiberRecovery DiameterTwoSwitch \
      DiameterTwoSheet DiameterTwoRecovery DiameterTwoQuery PrimeModules CrownDefect BipartiteBalance BipartiteMatching \
      BipartiteCrown ShortBipartite BipartitePromiseDecision TriangleFreeCrown TrianglePromiseDecision \
      LiftTriangle TriangleDecisionEquivalence MachineDuplicate MachineBoolAnd MachineBoolCopy \
      MachineFramedEquality MachineOrderGuard SameOrderDecision CrownPromiseMachine \
      MachineFiniteExceptions SmallPairExceptions TriangleFreeMachine; do
    cp "$src/$module.lean" "$module.lean"
    lean -DwarningAsError=true -o "$module.olean" "$module.lean"
  done
  {
    echo "import RepeatedMoments"
    echo "import SpectralCellMaps"
    echo "import SpectralSigns"
    echo "import TranslationCandidates"
    echo "import WalkDefectSearch"
    echo "import WalkMoments"
    echo "import CrownProfiles"
    echo "import RootWalkSearch"
    echo "import SpectralMoments"
    echo "import PrimeModules"
    echo "import PairPropagation"
    echo "import CrownDefect"
    echo "import TrianglePromiseDecision"
    echo "import TriangleDecisionEquivalence"
    echo "import SameOrderDecision"
    echo "import TriangleFreeMachine"
    echo "import DiameterTwoQuery"
    echo "import LiftAntipodes"
    echo "import BlowupCancel"
    echo "import TwinMatching"
    echo "import LiftDecisionEquivalence"
    echo "import LiftPreprocessingProof"
    echo "import LiftGraphCount"
    echo "import LiftMatrixDriver"
    echo "import LiftTableEval"
    echo "import MachinePairMapCalls"
    echo "import LiftReductionAudit"
    echo "import LiftInitMachine"
    echo "import LiftIndexedPlan"
    echo "import LiftScheduleMachine"
    echo "import LiftCellWorkspace"
    echo "import LiftGraphStart"
    echo "import LiftRowPass"
    echo "import LiftSeparator"
    echo "import LiftStreamPair"
    echo "import LiftMarkMachine"
    echo "import LiftCounterMachine"
    echo "import LiftPreprocess"
    echo "import LiftSize"
    echo "import LiftFramedHeader"
    echo "import LiftMarkedRow"
    echo "import LiftRowLayout"
    echo "import ExactDecision"
    echo "import MachineReduction"
    echo "import DecisionSearch"
    echo "import CompleteLift"
    echo "import QuadraticDecision"
    echo "import QuadraticTrap"
    echo "import QuadraticCrossFace"
    echo "import QuadraticSupport"
    echo "import LiftParity"
    echo "import ConnectedBipartite"
    echo "import VertexSignature"
    echo "import PairClasses"
    echo "import MatchingConstraints"
    echo "import SpectralEmbedding"
    echo "import SpectralObstruction"
    for decl in \
        GraphIsoResearch.DiameterTwoQuery.{order,degree_condition,walks,correct} \
        GraphIsoResearch.LiftAntipodes.{opposite_of_far,marked_queries_iso_iff} \
        GraphIsoResearch.RootWalkSearch.{search_correct,search_correct_of_det_ne_zero,column_bound,example8_connected,example8_regular,example8_separates} \
        GraphIsoResearch.PrimeModules.{substituteIso,switched_prime} \
        GraphIsoResearch.SpectralMoments.{moments_eq_iff,power_entry,power_entries_eq_iff} \
        GraphIsoResearch.PairPropagation.{constraints_length,search_iff_pinnedIso,search_iff_colorIso,witness_correct} \
        GraphIsoResearch.CrownProfiles.{three_same,profile_class_card,regular,connected,short_walks} \
        GraphIsoResearch.WalkMoments.{column_eq_power,profile_eq_iff,search_correct_of_visible_root} \
        GraphIsoResearch.RepeatedMoments.{power_entries_eq_iff,profile_eq_iff_all} \
        GraphIsoResearch.SpectralCells.anchored_separates_cell \
        GraphIsoResearch.SpectralCellMaps.{candidates_length,candidate_agrees} \
        GraphIsoResearch.SpectralSigns.{transitive_iff_single_coset,three_points_not_transitive} \
        GraphIsoResearch.TranslationBlocks.{coset_iff,compatible_ternary} \
        GraphIsoResearch.TranslationCandidates.{simultaneous_coset_iff,filter_candidates_iff,filtered_candidates_card} \
        GraphIsoResearch.WalkDefect.rank_le_profiles \
        GraphIsomorphismResearch.WalkPins.{injOn_unpinned,pins_length} \
        GraphIsoResearch.WalkPinSearch.{images_length,search_correct} \
        GraphIsoResearch.WalkDefectSearch.{correct,trials_eq,trials_le} \
        GraphIsoResearch.CrownDefect.{profiles_card_le_four,onFin_connected,onFin_degree,onFin_short_walks,rank_le_four} \
        GraphIsoResearch.BipartiteBalance.unique_nonneighbors \
        GraphIsomorphismResearch.BipartiteMatching.{matching_eq_iff,crownIso} \
        GraphIsoResearch.BipartiteCrown.{split,iso_iff_order} \
        GraphIsomorphismResearch.ShortBipartite.check_eq_true_iff \
        GraphIsoResearch.BipartitePromiseDecision.{decidePair_spec,decidePair_covered,decidePair_empty} \
        GraphIsoResearch.TriangleFreeCrown.{bipartite_of_large,nonbipartite_order_le_ten} \
        GraphIsoResearch.TrianglePromiseDecision.{spec,covers_triangle_free} \
        GraphIsoResearch.LiftTriangle.{paddingClique,query_clique,query_triangle} \
        GraphIsoResearch.TriangleDecisionEquivalence.{iff_triangle,iff_large_clique} \
        GraphIsoResearch.MachineDuplicate.install \
        GraphIsoResearch.MachineBoolAnd.{calls,withCopy} \
        GraphIsoResearch.MachineBoolCopy.computeAnd \
        GraphIsoResearch.MachineFramedEquality.{outputs,compute} \
        GraphIsoResearch.MachineOrderGuard.compute \
        GraphIsoResearch.SameOrderDecision.iff_large_clique_same_order \
        GraphIsoResearch.CrownPromiseMachine.{bipartite,triangle_free_large} \
        GraphIsoResearch.MachineFiniteExceptions.{Singleton.compute,computeFinite,finiteChanges} \
        GraphIsoResearch.SmallPairExceptions.{finite_bad,mem_iff,correct} \
        GraphIsoResearch.TriangleFreeMachine.{compute,decides} \
        GraphIsoResearch.BlowupCancel.cancel \
        GraphIsoResearch.TwinMatching.trim_decorated \
        GraphIsoResearch.LiftDecisionEquivalence.iff_connected_regular \
        GraphIsoResearch.LiftPreprocessingProof.{run,single,first_child} \
        GraphIsoResearch.LiftGraphCount.run \
        GraphIsoResearch.PromiseDiameter.h2_iff_simplified \
        GraphIsoResearch.LiftTableEval.run_table \
        GraphIsoResearch.MachinePairMapCalls.run_pair \
        GraphIsoResearch.LiftReductionAudit.{preprocessing_suffices,promise_equivalence} \
        GraphIsoResearch.LiftInitMachine.outputs \
        GraphIsoResearch.LiftIndexedPlan.run \
        GraphIsoResearch.LiftCellWorkspace.call_row \
        GraphIsoResearch.LiftGraphStart.run_graph \
        GraphIsoResearch.LiftRowPass.run_row \
        GraphIsoResearch.LiftSeparator.{matching_lift_geometry,matching_lift_attains_three} \
        GraphIsoResearch.LiftStreamPair.readPair_correct \
        GraphIsoResearch.LiftMarkMachine.compute \
        GraphIsoResearch.LiftCounterMachine.outputs \
        GraphIsoResearch.CompleteLift.{query_promise,query_continuation} \
        GraphIsoResearch.LiftPreprocess.preprocess_correct \
        GraphIsoResearch.LiftSize.pair_length \
        GraphIsoResearch.LiftFramedHeader.{compute,scan_graph} \
        GraphIsoResearch.LiftRowMachine.{compute,compute_time_le} \
        GraphIsoResearch.LiftMarkedRow.markedRow_eq \
        GraphIsoResearch.LiftRowLayout.{expand_all,numeric_matrix} \
        GraphIsoResearch.QuadraticSupport.support_preserves_value \
        GraphIsoResearch.PendantPaths.{shifted_bijective,decorate_iso_iff} \
        GraphIsoResearch.CrossAlignment.swapsSides_iff \
        GraphIsoResearch.QuadraticCrossFace.{restricted_official_iff,factor_order} \
        GraphIsoResearch.QuadraticDecision.official_iff \
        GraphIsoResearch.QuadraticResidual.residual_eq_abs \
        GraphIsoResearch.QuadraticRounding.exists_diagonal_le_three_mean \
        GraphIsoResearch.QuadraticTrap.strict_best_response \
        GraphIsoResearch.LiftOverlap.{same_sheet_iff,lift_iso_iff} \
        GraphIsoResearch.LiftGeometry.mates_walk_length_ge_three \
        GraphIsoResearch.LiftParity.{rootPairs_length,check_eq_true_iff_lift_iso} \
        GraphIsoResearch.CompleteLift.{encode_order,encode_iso_iff,query_correct,embed_iso_iff,iso_iff_passing_alignment,encode_walk_length,encode_connected,encode_degree} \
        GraphIsoResearch.MachineComposition.compose \
        GraphIsoResearch.MachineCompare.compute \
        OMA.S_wpc_graph_isomorphism_in_p.{canWord_eq_iff,solve_of_invariant,solve_of_canonical_words,solve_of_alignment} \
        GraphIsoResearch.DecisionSearch.{oracle_exact,recover_correct,query_count,query_length} \
        GraphIsoResearch.SpectralEmbedding.{embed_vertex_count,embed_iso_iff_any_order,embed_walk_le_two} \
        GraphIsoResearch.SpectralNullity.{joined_nullity_charZero,rank_needed} \
        GraphIsoResearch.SpectralDoubleEmbedding.{doubleEmbed_connected,doubleEmbed_vertex_count} \
        GraphIsoResearch.SpectralObstruction.{doubleJoin_iso_iff,two_repeated_eigenvalues} \
        OMA.S_wpc_graph_isomorphism_in_p.{encodeGraphPair_length,encodeGraphPair_injective,graphSearch_eq_isIsomorphic} \
        GraphIsoResearch.ConnectedBipartite.{encode_iso_iff,encode_connected,encode_bipartite,encode_vertex_count_le,short_between} \
        GraphIsomorphismResearch.{degreeSignature_search_correct,signatureExample_injective} \
        OMA.GraphIsomorphism.PairClasses.{clauses_card,colorIso_iff_clauses_satisfiable,candidateClauses_card,iso_iff_signatureClauses_satisfiable} \
        GraphIsoResearch.MatchingConstraints.{no_disequality_at_valid_median,cyclic_pairs_force_diagonal}; do
      echo "#print axioms $decl"
    done
  } > Audit.lean
  lean Audit.lean | tee axioms.txt
' bash "$src" "$build" "$statement" "$reduction"

python3 - "$build/axioms.txt" <<'PYTHON'
import re
import sys
from pathlib import Path

allowed = {"propext", "Classical.choice", "Quot.sound"}
report = re.sub(r"\n[ \t]+", " ", Path(sys.argv[1]).read_text())
for line in report.splitlines():
    if line.endswith("does not depend on any axioms"):
        continue
    match = re.fullmatch(r".+ depends on axioms: \[(.*)\]", line)
    if not match or set(match[1].split(", ")) - allowed:
        raise SystemExit(f"Unexpected axiom report: {line}")
PYTHON
