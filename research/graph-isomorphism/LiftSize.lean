import LiftPromise
import LiftHeader

namespace GraphIsoResearch.LiftSize

open OMA.S_wpc_graph_isomorphism_in_p CompleteLift
open Computability

private theorem increment_length (xs : List Bool) :
    (LiftHeader.increment xs).length ≤ xs.length + 1 := by
  induction xs with
  | nil => decide
  | cons b xs ih =>
    cases b <;> simp [LiftHeader.increment]
    omega

private theorem header_length (n : ℕ) :
    (encodeNat (8*n+14)).length ≤ (encodeNat n).length + 4 := by
  rw [← LiftHeader.stream_header]
  have := increment_length (encodeNat n)
  simp only [List.length_append, List.length_cons, List.length_nil]
  omega

private theorem square_bound (n : ℕ) : (8*n+14)^2 ≤ 484*n^2 + 196 := by
  cases n with
  | zero => decide
  | succ n =>
    ring_nf
    omega

/-- The nested framed reduction expands the input by a constant factor in
encoded bits, uniformly even when one or both graphs have no vertices. -/
theorem pair_length (g h : FiniteGraph) :
    (encodeGraphPair (query g, query h)).length ≤
      484 * (encodeGraphPair (g, h)).length := by
  simp only [encodeGraphPair_length, (query_promise g).1, (query_promise h).1]
  have hg := square_bound g.n
  have hh := square_bound h.n
  have kg := header_length g.n
  have kh := header_length h.n
  omega

end GraphIsoResearch.LiftSize
