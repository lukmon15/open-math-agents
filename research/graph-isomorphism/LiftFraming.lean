import Encoding

namespace GraphIsoResearch.LiftFraming

open OMA.S_wpc_graph_isomorphism_in_p

/-- Read one framed field. The unconsumed tail begins immediately after its terminator. -/
def readField : List Bool → Option (List Bool × List Bool)
  | false :: tail => some ([], tail)
  | true :: b :: tail => (readField tail).map fun (field, rest) => (b :: field, rest)
  | _ => none

theorem readField_delimit (field rest : List Bool) :
    readField (delimit field ++ rest) = some (field, rest) := by
  induction field with
  | nil => rfl
  | cons b field ih => simp [delimit, readField, ih]

/-- Split the unframed adjacency bits into rows of the header's order. -/
def readRows (width : ℕ) : ℕ → List Bool → List (List Bool)
  | 0, _ => []
  | rows + 1, bits => bits.take width :: readRows width rows (bits.drop width)

theorem readRows_flatten (width : ℕ) (rows : List (List Bool))
    (h : ∀ row ∈ rows, row.length = width) (tail : List Bool) :
    readRows width rows.length (rows.flatten ++ tail) = rows := by
  induction rows with
  | nil => rfl
  | cons row rows ih =>
    have len := h row (by simp)
    simp only [List.length_cons, List.flatten_cons, List.append_assoc, readRows]
    rw [← len, List.take_left, List.drop_left, len, ih (fun r hr => h r (by simp [hr]))]

/-- Total indexed lookup from raw row-major bits. On valid inputs every cell
accessed in the source graph is in range. -/
def matrixAt (n : ℕ) (bits : List Bool) (i j : ℕ) : Bool :=
  (((readRows n n bits)[i]?.getD [])[j]?).getD false

theorem matrixAt_adjBits (g : FiniteGraph) (i j : Fin g.n) :
    matrixAt g.n (adjBits g) i j = @decide _ (Classical.propDecidable (g.graph.Adj i j)) := by
  classical
  let rows := (List.finRange g.n).map fun u =>
    (List.finRange g.n).map fun v => decide (g.graph.Adj u v)
  have hl : ∀ row ∈ rows, row.length = g.n := by
    simp [rows]
  have he : rows.flatten = adjBits g := by rfl
  have read := readRows_flatten g.n rows hl []
  rw [he] at read
  simp only [rows, List.length_map, List.length_finRange, List.append_nil] at read
  simp [matrixAt, read, i.isLt, j.isLt]

/-- Lift a header-and-matrix transformer to the nested pair framing in the statement. -/
def mapPair (transform : List Bool → List Bool → List Bool × List Bool)
    (bits : List Bool) : Option (List Bool) := do
  let (first, second) ← readField bits
  let (h₁, m₁) ← readField first
  let (h₂, m₂) ← readField second
  let (k₁, a₁) := transform h₁ m₁
  let (k₂, a₂) := transform h₂ m₂
  return delimit (delimit k₁ ++ a₁) ++ (delimit k₂ ++ a₂)

theorem mapPair_correct (f : FiniteGraph → FiniteGraph)
    (transform : List Bool → List Bool → List Bool × List Bool)
    (correct : ∀ g, transform (Computability.encodeNat g.n) (adjBits g) =
      (Computability.encodeNat (f g).n, adjBits (f g))) (g h : FiniteGraph) :
    mapPair transform (encodeGraphPair (g, h)) = some (encodeGraphPair (f g, f h)) := by
  simp [mapPair, encodeGraphPair, encodeGraph, readField_delimit, correct]

end GraphIsoResearch.LiftFraming
