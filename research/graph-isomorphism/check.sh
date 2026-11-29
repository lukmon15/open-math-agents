#!/usr/bin/env bash
# Check against the same formal-conjectures checkout used by tools/oma.sh.
set -euo pipefail
src="$(cd "$(dirname "$0")" && pwd)"
root="$(cd "$src/../.." && pwd)"
fc="${OMA_FC:-$root/.oma/formal-conjectures}"
build="$(mktemp -d)"
trap 'rm -rf "$build"' EXIT
mkdir "$build/OMAStatements"
statement=OMAStatements/S_wpc_graph_isomorphism_in_p
cp "$root/statements/wpc-graph-isomorphism-in-p.lean" "$build/$statement.lean"

# Generate the project import, just as tools/check.sh does. Its upstream main
# contains the open conjecture. The axiom checks below detect any dependence on it.
cd "$fc"
lake env bash -eu -o pipefail -c '
  src=$1
  build=$2
  statement=$3
  cd "$build"
  export LEAN_PATH="$build:$LEAN_PATH"
  lean -o "$statement.olean" "$statement.lean"
  for module in Encoding PermutationSearch ExactDecision Cone Bipartite ConnectedBipartite \
      VertexSignature PairClasses MatchingConstraints SpectralRank SpectralJoin SpectralGadget \
      SpectralEmbedding SpectralNullity SpectralComplement SpectralDoubleEmbedding SpectralObstruction \
      MachineStacks MachineSimulation MachineGrowth MachineComposition MachineCompare CanonicalWord \
      MachineReduction MachineColorQueries OrdinaryQueries AlignmentSearch PinnedColors DecisionSearch; do
    cp "$src/$module.lean" "$module.lean"
    lean -DwarningAsError=true -o "$module.olean" "$module.lean"
  done
  {
    echo "import ExactDecision"
    echo "import MachineReduction"
    echo "import DecisionSearch"
    echo "import ConnectedBipartite"
    echo "import VertexSignature"
    echo "import PairClasses"
    echo "import MatchingConstraints"
    echo "import SpectralEmbedding"
    echo "import SpectralObstruction"
    for decl in \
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
' bash "$src" "$build" "$statement"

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
