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
nested=OMAReductions/R_wpc_graph_isomorphism_in_p_R1_H2_R1
cp "$root/reductions/wpc-graph-isomorphism-in-p.R1.H2.R1.lean" "$build/$nested.lean"
robust=OMAReductions/R_wpc_graph_isomorphism_in_p_R1_H2_R1_H2_R1
cp "$root/reductions/wpc-graph-isomorphism-in-p.R1.H2.R1.H2.R1.lean" "$build/$robust.lean"

# Generate the project import, just as tools/check.sh does. Its upstream main
# contains the open conjecture. The axiom checks below detect any dependence on it.
cd "$fc"
lake env bash -eu -o pipefail -c '
  src=$1
  build=$2
  statement=$3
  reduction=$4
  nested=$5
  robust=$6
  cd "$build"
  export LEAN_PATH="$build:$LEAN_PATH"
  lean -o "$statement.olean" "$statement.lean"
  lean -DwarningAsError=true -o "$reduction.olean" "$reduction.lean"
  lean -DwarningAsError=true -o "$nested.olean" "$nested.lean"
  lean -DwarningAsError=true -o "$robust.olean" "$robust.lean"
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
      MachineFiniteExceptions SmallPairExceptions TriangleFreeMachine \
      CliqueIncidence CliqueAnchors NearClique CliqueEnumeration ExtremalCliqueIso ExtCliquePresentation \
      ExteriorEdgeCount CliqueExteriorSearch ExteriorInflation ExteriorUniqueness InflationCancellation \
      SparseExteriorPadding ExteriorInflationSize PaddedCliqueConditions ExtremalEmbedding ExtremalNumbering \
      ExtremalEncodingSize ExtremalQuery TreeExterior TreePruning TreeTraversal ExtremalTreeSearch \
      ExtremalHeader ExtremalHeaderMachine TriangleDispatch TriangleMatrixScan \
      TriangleInput TriangleClassification TriangleInputPort TriangleBitReader TriangleReadPort TriangleCleanup TriangleDecisionClock \
      TriangleCounterProgram TriangleCounterValidity TriangleCounterCompile TriangleCounterSimulation \
      TriangleStructuralRead TriangleCounterBackend TriangleController TriangleClassifierMachine TriangleBranchEquivalence \
      CutVertexStructure SeparatorDefect SeparatorTwins TrueTwinQuotient TwinClassSearch TwoEdgeCut TwoEdgeMachine \
      LiftSheetConnectivity LiftConnectivity DoubleLiftConnectivity DoubleLiftMachine RobustDecisionEquivalence \
      TwinWeightRanks TwinExpansion TwinRankCompression TwinRankStability TwinCompressedQuery \
      LiftPaddingRows LiftSheetDecoder DoubleLiftRows DoubleLiftCompression \
      TwinFreeLift RobustTwinBlocks BoundedSignPromise RobustTwinFreeFamily \
      LiftRecognition OverlapSheetQuery AntipodalHalfQuery AntipodalHalfOracle AntipodalQuerySize \
      AntipodalDispatch RobustNonLift RobustNonLiftFamily RobustTwinFreeNonLift AntipodalMatrixScan \
      PartialAntipodes PartialHalfQuery PartialQueryOrder PaletteEncoding PaletteNoOpposites PartialAntipodalQuery \
      PartialQueryOracle GuardedPartialQuery Defect64 Defect64Queries \
      ConeQuery ConeHeaderStart ConeMatrixMachine ConePreprocessing NoOppositeDecision; do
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
    echo "import CliqueAnchors"
    echo "import ExtremalHeaderMachine"
    echo "import TriangleDispatch"
    echo "import TriangleMatrixScan"
    echo "import RobustDecisionEquivalence"
    echo "import NoOppositeDecision"
    echo "import TwinRankStability"
    echo "import TwinCompressedQuery"
    echo "import LiftSheetDecoder"
    echo "import DoubleLiftCompression"
    echo "import RobustTwinFreeFamily"
    echo "import OverlapSheetQuery"
    echo "import AntipodalDispatch"
    echo "import AntipodalQuerySize"
    echo "import AntipodalMatrixScan"
    echo "import RobustNonLiftFamily"
    echo "import RobustTwinFreeNonLift"
    echo "import Defect64Queries"
    echo "import GuardedPartialQuery"
    echo "import CutVertexStructure"
    echo "import TwinClassSearch"
    echo "import TwoEdgeMachine"
    echo "import LiftConnectivity"
    echo "import ExtremalTreeSearch"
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
        GraphIsoResearch.ExtremalHeader.{row_count,adjBits_count,query_order} \
        GraphIsoResearch.ExtremalHeaderMachine.{run,clock_bound,computeQueryOrder} \
        GraphIsoResearch.TriangleInput.{compute,clock_bound} \
        GraphIsoResearch.TriangleInputPort.run \
        GraphIsoResearch.TriangleBitReader.{run,clock_eq} \
        GraphIsoResearch.TriangleReadPort.runOnBankWrite \
        GraphIsoResearch.TriangleCounterProgram.{program_valid,untouched,run_correct,run_clean,budget_polynomial} \
        GraphIsoResearch.TriangleCounterCompile.{addCopy_run,clear_run} \
        GraphIsoResearch.TriangleCounterSimulation.simulate \
        GraphIsoResearch.TriangleStructuralRead.leaf \
        GraphIsoResearch.TriangleCounterBackend.sound \
        GraphIsoResearch.TriangleCleanup.{run,time_bound} \
        GraphIsoResearch.TriangleDecisionClock.package \
        GraphIsoResearch.TriangleController.compute \
        GraphIsoResearch.TriangleClassifierMachine.decides \
        GraphIsoResearch.CutVertexStructure.{no_cut_partition,delete_connected} \
        GraphIsoResearch.SeparatorDefect.{side_sizes,budget,defect_bound} \
        GraphIsoResearch.SeparatorTwins.count \
        GraphIsoResearch.TwinWeightRanks.{sum_rank_le_sub,rank_eq_iff_of_observed_eq} \
        GraphIsoResearch.TwinRankCompression.{order_le,correct} \
        GraphIsoResearch.TwinRankStability.{copies_stable,idempotent} \
        GraphIsoResearch.TwinCompressedQuery.{order_le,pairWord_eq,decidePair_correct} \
        GraphIsoResearch.LiftPaddingRows.{row_eq_padding_iff,padding_fiber_card,large_fiber_iff_padding} \
        GraphIsoResearch.LiftSheetDecoder.{recoverCore,deleteUniversal,queryRecover,query_large_root_exists,query_apexes_exist} \
        GraphIsoResearch.DoubleLiftRows.{row_count_exact,class_weight} \
        GraphIsoResearch.DoubleLiftCompression.{spectrum,order} \
        GraphIsoResearch.TwinFreeLift.{closed_injective,rowClass_weight_one} \
        GraphIsoResearch.RobustTwinBlocks.{sign_openDistinct,sign_degree_le,liftClique} \
        GraphIsoResearch.BoundedSignPromise.robust \
        GraphIsoResearch.RobustTwinFreeFamily.{promise,distinct,compressed_order} \
        GraphIsoResearch.OverlapSheetQuery.{numbered_iso,complete_numbered_iso,complete_sheet_card} \
        GraphIsoResearch.LiftRecognition.{recoverBalanced,balancedCheck_iff_isLift} \
        GraphIsoResearch.AntipodalHalfQuery.Pairing.{half_order,extend,correct} \
        GraphIsoResearch.AntipodalHalfOracle.{word_correct,query_size,correct} \
        GraphIsoResearch.AntipodalDispatch.{query_rejected,solve_of_nonlifts} \
        GraphIsoResearch.AntipodalQuerySize.{query_count,total_bits} \
        GraphIsoResearch.AntipodalMatrixScan.{indexed_correct,sequential_correct,indexed_cost,sequential_cost} \
        GraphIsoResearch.RobustNonLiftFamily.{robust,not_signed_lift,deletion_nonvacuous,order_unbounded} \
        GraphIsoResearch.RobustTwinFreeNonLift.{robust,compressed_order,no_opposite_root,not_signed_lift} \
        GraphIsoResearch.PartialAntipodes.{exceptional_map_iff,residualPairing,residual_order} \
        GraphIsoResearch.PartialHalfQuery.System.{extend,correct_at_color,slice_order} \
        GraphIsoResearch.PaletteEncoding.{palette_card,palette_iff} \
        GraphIsoResearch.PartialAntipodalQuery.{order,correct} \
        GraphIsoResearch.PartialQueryOracle.{exceptional_queries,word_eq,correct,decidePair_correct_of_no_opposites} \
        GraphIsoResearch.GuardedPartialQuery.{correct,query_profile} \
        GraphIsoResearch.Defect64.{defective_iff,exceptional_count,remaining_opposite} \
        GraphIsoResearch.Defect64Queries.{order,candidates_count,relabeled} \
        GraphIsoResearch.TrueTwinQuotient.row_iso_iff \
        GraphIsoResearch.TwinClassSearch.{correct,separator_trials} \
        GraphIsoResearch.TwoEdgeCut.{canonical_cut,iso_iff_order} \
        GraphIsoResearch.TwoEdgeMachine.decides \
        GraphIsoResearch.LiftConnectivity.{connected_of_cross_matching,complete_query_delete_one,diameter_two_query_delete_lt,diameter_two_query_triangle,empty_input_has_small_cut} \
        GraphIsoResearch.DoubleLiftConnectivity.{queryTwice_order,regular_query_delete_lt,delete_lt_order_div_32} \
        GraphIsoResearch.DoubleLiftMachine.first_child \
        GraphIsoResearch.ConeQuery.{correct,word_correct,no_opposites} \
        GraphIsoResearch.ConeHeaderStart.{run_retained,clock_bound} \
        GraphIsoResearch.ConeMatrixMachine.{run,compute} \
        GraphIsoResearch.ConePreprocessing.compute \
        GraphIsoResearch.NoOppositeDecision.{joint_iff_unrestricted,iff_unrestricted,iff_robust} \
        GraphIsoResearch.RobustDecisionEquivalence.iff_unrestricted \
        GraphIsoResearch.TriangleBranchEquivalence.iff_unrestricted \
        GraphIsoResearch.TriangleDispatch.compute \
        GraphIsoResearch.TriangleMatrixScan.{correct,scan_value,read_bound} \
        GraphIsoResearch.CliqueIncidence.{extends_iff,signature_eq_iff_true_twins,marked_query_iff} \
        GraphIsomorphismResearch.CliqueAnchors.{tag_eq_some,injective_signature,signature_preserved,check_iff,extension_unique,recover_eq,padding_rows_repeat} \
        GraphIsoResearch.NearClique.{internal_subset,unique_external,card_le_degree_of_proper,half_regular_clique_bound,outside_nonneighbor_count,total_attachments,outside_nonneighbor_degree_sum} \
        GraphIsoResearch.CliqueEnumeration.{count,contains,extremal_count,mem_extremal} \
        GraphIsoResearch.ExtremalCliqueIso.{adj_iff_attachment,attachment_card_add_degree,extends_of_outside_iso} \
        GraphIsoResearch.ExtCliquePresentation.{split_clique,split_degree_card,split_degree,split_unique_external,lift_extends,lift} \
        GraphIsoResearch.ExteriorEdgeCount.{degree_eq,edge_count} \
        GraphIsoResearch.CliqueExteriorSearch.{queries_are_smaller,transport,correct,sparse,tree_of_connected} \
        GraphIsoResearch.ExteriorInflation.{copies_card,degree_inside,degree_outside,regular,order,outside_eq,connected_of_compl_connected,short_walks,marked_iso_iff} \
        GraphIsoResearch.ExteriorUniqueness.{three_missing,only_large} \
        GraphIsoResearch.InflationCancellation.{inside_clique,inside_neighbor_card,unique_large,map_inside,inflate_iso_iff} \
        GraphIsoResearch.SparseExteriorPadding.{core_two_neighbors,matching_unique,cancel,iso_iff,sum_edges,matching_edges,cone_edges,triple_edges,excess_eq_core,excess_ge_three,encode_edges,padded_has_neighbor,encode_degree_pos,isolated_matching_edge,encode_iso_iff} \
        GraphIsoResearch.ExteriorInflationSize.{order_bound,four_cone_order,four_cone_order_bound} \
        GraphIsoResearch.PaddedCliqueConditions.{paired,complement_connected,degree_lt} \
        GraphIsoResearch.ExtremalEmbedding.{three,positive,edge_count,bound,connected,walks,exact_order,order_bound,clique_degree,unique,correct} \
        GraphIsoResearch.ExtremalNumbering.{number_symm_outside,number_symm_copy,numberedOrder_eq_card} \
        GraphIsoResearch.ExtremalEncodingSize.pair_length_bound \
        GraphIsoResearch.ExtremalQuery.{correct,order,order_bound,promise,encoded_length,solve} \
        GraphIsoResearch.TreeExterior.{flatten_injective,code_eq_iff,flatten_length,code_length,flatten_token_lt,code_token_lt} \
        GraphIsoResearch.TreePruning.{branch_attachment,branch_adj_root_iff,branch_isTree,branch_card_lt,branch_off,componentIso_root,ofGraph_correct,unrooted_iff} \
        GraphIsoResearch.TreeTraversal.{traverse_agrees,checkFrom_correct,check_correct} \
        GraphIsoResearch.ExtremalTreeSearch.{connectedCheck_correct,treeCandidates_count,mem_treeCandidates,correct} \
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
' bash "$src" "$build" "$statement" "$reduction" "$nested" "$robust"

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
