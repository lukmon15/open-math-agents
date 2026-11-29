import LiftBitLayout
import LiftRowMachine

namespace GraphIsoResearch.LiftRowLayout

open LiftBitLayout LiftRowMachine

/-- Generating two consecutive indices per base position is ordinary row order. -/
theorem pair_map {α : Type} (f : ℕ → α) (n : ℕ) :
    (List.range n).flatMap (fun i => [f (2*i), f (2*i+1)]) =
      (List.range (2*n)).map f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ, @List.range_succ (2*n+1), @List.range_succ (2*n), @List.range_succ n]
    simp [ih, List.flatMap_append, List.append_assoc]

def marker (n : ℕ) (xs : List Bool) (u v : ℕ) : Option Bool :=
  if u = v then none else some (signBit n xs u v)

theorem marker_bits (n : ℕ) (xs : List Bool) (u v : ℕ) (phase : Bool) :
    bits phase (marker n xs u v) =
      [liftBit n xs (2*u+phase.toNat) (2*v), liftBit n xs (2*u+phase.toNat) (2*v+1)] := by
  have h0 (a : ℕ) : 2*a/2 = a := by omega
  have h1 (a : ℕ) : (2*a+1)/2 = a := by omega
  have m0 (a : ℕ) : 2*a%2 = 0 := by omega
  have m1 (a : ℕ) : (2*a+1)%2 = 1 := by omega
  by_cases h : u = v <;> cases phase <;>
    simp [marker, h, bits, liftBit, h0, h1, m0, m1]

/-- A row of the numbered query is the output of the verified row machine
when given the marked signs of its base vertex. -/
theorem expand_markers (n : ℕ) (xs : List Bool) (u : ℕ) (phase : Bool) :
    expand phase ((List.range (4*(n+1)+3)).map (marker n xs u)) =
    (List.range (2*(4*(n+1)+3))).map (liftBit n xs (2*u+phase.toNat)) := by
  simp only [expand, List.flatMap_map, marker_bits, pair_map]

/-- Concatenating both expanded rows at each base vertex gives the entire
numeric matrix in the order required by the encoder. -/
theorem expand_all (n : ℕ) (xs : List Bool) :
    (List.range (4*(n+1)+3)).flatMap (fun u =>
      let row := (List.range (4*(n+1)+3)).map (marker n xs u)
      expand false row ++ expand true row) =
    (List.range (2*(4*(n+1)+3))).flatMap (fun r =>
      (List.range (2*(4*(n+1)+3))).map (liftBit n xs r)) := by
  let rows := fun r => (List.range (2*(4*(n+1)+3))).map (liftBit n xs r)
  have eqn := congrArg List.flatten (pair_map rows (4*(n+1)+3))
  simpa [List.flatMap_def, rows, expand_markers, List.flatten_flatten, Function.comp_def] using eqn

private theorem fin_values (n : ℕ) :
    (List.finRange n).map Fin.val = List.range n := by
  apply List.ext_getElem
  · simp
  · intros
    simp

open OMA.S_wpc_graph_isomorphism_in_p CompleteLift

theorem numeric_matrix (g : FiniteGraph) :
    (List.range (2*(4*(g.n+1)+3))).flatMap (fun r =>
      (List.range (2*(4*(g.n+1)+3))).map (liftBit g.n (adjBits g) r)) =
      adjBits (query g) := by
  classical
  have h : 2*(4*(g.n+1)+3) = (query g).n := Nat.mul_comm .. 
  rw [h, ← fin_values]
  simp only [List.flatMap_map, List.map_map, Function.comp_def]
  unfold adjBits
  apply congrArg (fun f => (List.finRange (query g).n).flatMap f)
  funext r
  apply congrArg (fun f => (List.finRange (query g).n).map f)
  funext c
  exact query_bit g r c

end GraphIsoResearch.LiftRowLayout
