import LiftCounterMachine
import LiftFinishMatrix

/-! The four stages of the single-graph lifting machine fit a linear clock in
the official input word length. The quadratic loops are charged to the
original adjacency matrix, whose row-major encoding already has `n²` bits. -/

namespace GraphIsoResearch.LiftWholeClock

open OMA.S_wpc_graph_isomorphism_in_p
open CompleteLift Computability Polynomial

/-- Read and transform the header, and initialize the unary order counter. -/
def phaseA (n : ℕ) : ℕ :=
  LiftCounterMachine.clock (encodeNat n).reverse 0 + ((encodeNat n).length + 2)

/-- Build the vertex category list from the unary order. -/
def phaseB (n : ℕ) : ℕ := 2 * n + 2

/-- Number of vertices of the complete quotient, before duplicating sheets. -/
def quotientSize (n : ℕ) : ℕ := 4 * (n + 1) + 3

/-- Copy the vertex category list and generate one schedule for every row. -/
def phaseC (n : ℕ) : ℕ :=
  let N := quotientSize n
  (N * (2 * N + 3) + N + 2) + (N + 1)

/-- Exact composed clock with the stages in execution order. -/
noncomputable def total (g : FiniteGraph) : ℕ :=
  LiftFinishMatrix.clock g + (phaseC g.n + (phaseB g.n + phaseA g.n))

theorem phaseA_bound (n : ℕ) : phaseA n ≤ 7 * n + 3 := by
  have hc := LiftCounterMachine.clock_bound (encodeNat n).reverse 0
  simp only [LiftCounterMachine.value_encodeNat, List.length_reverse, Nat.mul_zero,
    Nat.add_zero] at hc
  have hlen := LiftCounterMachine.length_encodeNat_le n
  unfold phaseA
  omega

theorem phaseC_eq (n : ℕ) :
    phaseC n = 2 * quotientSize n ^ 2 + 5 * quotientSize n + 3 := by
  unfold phaseC
  ring

theorem phaseD_bound (g : FiniteGraph) :
    LiftFinishMatrix.clock g ≤ 10 * quotientSize g.n ^ 2 + 8 * quotientSize g.n + 3 := by
  rw [LiftFinishMatrix.clock_eq]
  have hsize : (query g).n = 2 * quotientSize g.n := by
    rw [(query_promise g).1]
    unfold quotientSize
    omega
  change (query g).n ^ 2 + 2 * (encodeNat (query g).n).length + 3 +
      quotientSize g.n * (6 * quotientSize g.n + 4) ≤ _
  rw [hsize]
  have hlen := LiftCounterMachine.length_encodeNat_le (2 * quotientSize g.n)
  calc
    _ ≤ (2 * quotientSize g.n) ^ 2 + 2 * (2 * quotientSize g.n) + 3 +
        quotientSize g.n * (6 * quotientSize g.n + 4) := by omega
    _ = _ := by ring

theorem total_bound (g : FiniteGraph) : total g ≤ 925 * (encodeGraph g).length := by
  have ha := phaseA_bound g.n
  have hd := phaseD_bound g
  have hn : g.n ≤ g.n ^ 2 := by
    rw [pow_two]
    exact Nat.le_mul_self _
  have hlen : g.n ^ 2 + 1 ≤ (encodeGraph g).length := by
    simp only [encodeGraph, List.length_append, delimit_length, adjBits_length]
    omega
  calc
    total g ≤ 12 * quotientSize g.n ^ 2 + 13 * quotientSize g.n + 9 * g.n + 11 := by
      rw [total, phaseC_eq]
      unfold phaseB
      omega
    _ = 192 * g.n ^ 2 + 733 * g.n + 690 := by
      unfold quotientSize
      ring
    _ ≤ 925 * (encodeGraph g).length := by omega

/-- A single polynomial in the official adjacency-word length. -/
noncomputable def time : Polynomial ℕ := C 925 * X

theorem total_le_eval (g : FiniteGraph) : total g ≤ time.eval (encodeGraph g).length := by
  simpa only [time, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X] using total_bound g

end GraphIsoResearch.LiftWholeClock
