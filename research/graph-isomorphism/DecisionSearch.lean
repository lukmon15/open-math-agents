import OrdinaryQueries
import AlignmentSearch
import PinnedColors

/-! Recover a vertex isomorphism using an oracle for the original, uncolored
graph-pair predicate. Each call uses two graphs in the official input type. -/

namespace GraphIsoResearch.DecisionSearch

open OMA.S_wpc_graph_isomorphism_in_p
open AlignmentSearch PinnedColors OrdinaryQueries

variable {n : ℕ} (G H : SimpleGraph (Fin n))

def queryPair (pins : Assignment n) : FiniteGraph × FiniteGraph :=
  (ordinary G (leftColor pins), ordinary H (rightColor pins))

def extensionOracle (ask : FiniteGraph × FiniteGraph → Bool) (pins : Assignment n) : Bool :=
  if Consistent pins then ask (queryPair G H pins) else false

theorem oracle_exact (ask : FiniteGraph × FiniteGraph → Bool)
    (correct : ∀ p, ask p = isIsomorphic p) :
    Exact (extensionOracle G H ask) G H := by
  intro p
  change _ ↔ ∃ f : G ≃g H, Extends p f
  rw [extends_iff]
  by_cases h : Consistent p
  · simp only [extensionOracle, h, if_true, correct, isIsomorphic, decide_eq_true_eq,
      true_and, queryPair]
    exact query_correct G H _ _
  · simp [extensionOracle, h]

/-- The oracle search returns the actual vertex bijection, with correctness
of its forward and inverse maps certified by the adjacency relation. -/
def recover (ask : FiniteGraph × FiniteGraph → Bool) (correct : ∀ p, ask p = isIsomorphic p) :
    Option (G ≃g H) :=
  AlignmentSearch.solve (oracle_exact G H ask correct)

theorem recover_correct (ask : FiniteGraph × FiniteGraph → Bool)
    (correct : ∀ p, ask p = isIsomorphic p) :
    (recover G H ask correct).isSome = true ↔ Nonempty (G ≃g H) :=
  AlignmentSearch.solve_correct _

/-- The count includes inconsistent pins that are immediately rejected locally,
so it also bounds the actual number of calls to the uncolored oracle. -/
theorem query_count (ask : FiniteGraph × FiniteGraph → Bool) :
    (AlignmentSearch.search (extensionOracle G H ask)).2 ≤ n*n :=
  AlignmentSearch.search_bound _

theorem query_length (pins : Assignment n) :
    let B := n * (n + 3)
    (encodeGraphPair (queryPair G H pins)).length ≤ 3 * B^2 + 6 * B + 4 :=
  query_bits_le G H _ _

end GraphIsoResearch.DecisionSearch
