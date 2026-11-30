import LiftRecognition
import TriangleMatrixScan

/-! Recognition by comparing closed rows directly in a Boolean matrix. -/

namespace GraphIsoResearch.AntipodalMatrixScan

open LiftRecognition LiftAntipodes TriangleMatrixScan
open OMA.S_wpc_graph_isomorphism_in_p

variable {n : ℕ}

abbrev Reader (n : ℕ) := Fin n → Fin n → Bool × ℕ

/-- Compare equality and complementarity in the same scan, reading each
requested matrix entry once before using it for both flags. -/
def compareRows (access : Reader n) (u v : Fin n) : List (Fin n) → (Bool × Bool) × ℕ
  | [] => ((true,true),0)
  | w :: ws =>
    let a := access u w
    let b := access v w
    let tail := compareRows access u v ws
    ((decide (a.1 = b.1) && tail.1.1, decide (a.1 ≠ b.1) && tail.1.2),
      a.2 + b.2 + tail.2)

theorem compare_equal (access : Reader n) (u v : Fin n) (ws : List (Fin n)) :
    (compareRows access u v ws).1.1 = true ↔
      ∀ w ∈ ws, (access u w).1 = (access v w).1 := by
  induction ws with
  | nil => simp [compareRows]
  | cons w ws ih => simp [compareRows, ih]

theorem compare_opposite (access : Reader n) (u v : Fin n) (ws : List (Fin n)) :
    (compareRows access u v ws).1.2 = true ↔
      ∀ w ∈ ws, (access u w).1 ≠ (access v w).1 := by
  induction ws with
  | nil => simp [compareRows]
  | cons w ws ih => simp [compareRows, ih]

theorem compare_cost (access : Reader n) (u v : Fin n) (ws : List (Fin n))
    (cap : ℕ) (bound : ∀ i j, (access i j).2 ≤ cap) :
    (compareRows access u v ws).2 ≤ ws.length * (2 * cap) := by
  induction ws with
  | nil => simp [compareRows]
  | cons w ws ih =>
    simp only [compareRows, List.length_cons, Nat.add_mul, Nat.one_mul]
    have hu := bound u w
    have hv := bound v w
    omega

/-- For one selected row, compare each candidate once and tally the two flags. -/
def countRows (access : Reader n) (u : Fin n) (cols : List (Fin n)) :
    List (Fin n) → (ℕ × ℕ) × ℕ
  | [] => ((0,0),0)
  | v :: vs =>
    let pair := compareRows access u v cols
    let tail := countRows access u cols vs
    ((tail.1.1 + (if pair.1.1 then 1 else 0), tail.1.2 + (if pair.1.2 then 1 else 0)),
      pair.2 + tail.2)

theorem count_equal (access : Reader n) (u : Fin n) (cols vs : List (Fin n)) :
    (countRows access u cols vs).1.1 =
      vs.countP (fun v => (compareRows access u v cols).1.1) := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp [countRows, List.countP_cons, ih]

theorem count_opposite (access : Reader n) (u : Fin n) (cols vs : List (Fin n)) :
    (countRows access u cols vs).1.2 =
      vs.countP (fun v => (compareRows access u v cols).1.2) := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp [countRows, List.countP_cons, ih]

theorem count_cost (access : Reader n) (u : Fin n) (cols vs : List (Fin n))
    (cap : ℕ) (bound : ∀ i j, (access i j).2 ≤ cap) :
    (countRows access u cols vs).2 ≤ vs.length * (cols.length * (2 * cap)) := by
  induction vs with
  | nil => simp [countRows]
  | cons v vs ih =>
    simp only [countRows, List.length_cons, Nat.add_mul, Nat.one_mul]
    have h := compare_cost access u v cols cap bound
    omega

/-- Scan every row and report whether both multiplicities agree at every row. -/
def scanRows (access : Reader n) (cols candidates : List (Fin n)) :
    List (Fin n) → Bool × ℕ
  | [] => (true,0)
  | u :: us =>
    let counts := countRows access u cols candidates
    let tail := scanRows access cols candidates us
    (decide (counts.1.1 = counts.1.2) && tail.1, counts.2 + tail.2)

theorem scan_value (access : Reader n) (cols vs us : List (Fin n)) :
    (scanRows access cols vs us).1 = true ↔ ∀ u ∈ us,
      (countRows access u cols vs).1.1 = (countRows access u cols vs).1.2 := by
  induction us with
  | nil => simp [scanRows]
  | cons u us ih => simp [scanRows, ih]

theorem scan_cost (access : Reader n) (cols vs us : List (Fin n))
    (cap : ℕ) (bound : ∀ i j, (access i j).2 ≤ cap) :
    (scanRows access cols vs us).2 ≤ us.length * (vs.length * (cols.length * (2 * cap))) := by
  induction us with
  | nil => simp [scanRows]
  | cons u us ih =>
    simp only [scanRows, List.length_cons, Nat.add_mul, Nat.one_mul]
    have h := count_cost access u cols vs cap bound
    omega

/-- One unit charges one indexed payload-bit lookup. The diagonal is
known to be true in the closed row, so it needs no payload lookup. -/
def indexed (bits : List Bool) : Reader n := fun u v =>
  if u = v then (true, 0) else (atOffset bits (u.val*n+v.val), 1)

/-- A sequential stack scan can take up to the full payload length per lookup. -/
def sequential (bits : List Bool) : Reader n := fun u v =>
  if u = v then (true, 0) else TriangleMatrixScan.read bits (u.val*n+v.val)

def scan (access : Reader n) : Bool × ℕ :=
  scanRows access (List.finRange n) (List.finRange n) (List.finRange n)

theorem indexed_cost (bits : List Bool) :
    (scan (indexed (n := n) bits)).2 ≤ 2 * n^3 := by
  have bound (u v : Fin n) : (indexed bits u v).2 ≤ 1 := by
    simp only [indexed]
    split
    · exact Nat.zero_le _
    · exact le_rfl
  have h := scan_cost (indexed bits) (List.finRange n) (List.finRange n) (List.finRange n) 1 bound
  simp only [List.length_finRange, Nat.mul_one] at h
  calc
    _ ≤ n * (n * (n * 2)) := h
    _ = _ := by ring

theorem sequential_cost (bits : List Bool) :
    (scan (sequential (n := n) bits)).2 ≤ 2 * n^3 * bits.length := by
  have bound (u v : Fin n) : (sequential bits u v).2 ≤ bits.length := by
    simp only [sequential]
    split
    · exact Nat.zero_le _
    · exact TriangleMatrixScan.read_cost _ _
  have h := scan_cost (sequential bits) (List.finRange n) (List.finRange n)
    (List.finRange n) bits.length bound
  simp only [List.length_finRange] at h
  calc
    _ ≤ n * (n * (n * (2 * bits.length))) := h
    _ = _ := by ring

private theorem atOffset_get (bits : List Bool) (k : ℕ) :
    atOffset bits k = (bits[k]?).getD false := by
  induction bits generalizing k with
  | nil => cases k <;> rfl
  | cons b bs ih => cases k <;> simp [atOffset, ih]

private theorem indexed_closed (g : FiniteGraph) [DecidableRel g.graph.Adj]
    (u v : Fin g.n) :
    (indexed (adjBits g) u v).1 = true ↔ v ∈ closedNeighbors g.graph u := by
  have bit : atOffset (adjBits g) (u.val*g.n+v.val) = true ↔ g.graph.Adj u v := by
    classical
    rw [atOffset_get, LiftBitLayout.source_bit]
    simp
  rw [mem_closedNeighbors, indexed]
  by_cases same : u = v
  · subst v
    simp
  · simp [same, Ne.symm same, bit]

private theorem sequential_closed (g : FiniteGraph) [DecidableRel g.graph.Adj]
    (u v : Fin g.n) :
    (sequential (adjBits g) u v).1 = true ↔ v ∈ closedNeighbors g.graph u := by
  have eq : (sequential (adjBits g) u v).1 = (indexed (adjBits g) u v).1 := by
    unfold sequential indexed
    split
    · rfl
    · exact TriangleMatrixScan.read_value _ _
  rw [eq]
  exact indexed_closed g u v

private theorem countP_finRange (p : Fin n → Bool) :
    (List.finRange n).countP p = (Finset.univ.filter (fun v => p v)).card := by
  rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup
      ((List.nodup_finRange n).filter p), List.toFinset_filter, List.toFinset_finRange]

private theorem bool_opposite (a b : Bool) : a ≠ b ↔ (a = true ↔ ¬ b = true) := by
  cases a <;> cases b <;> decide

theorem scan_correct (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (access : Reader n)
    (closed : ∀ u v, (access u v).1 = true ↔ v ∈ closedNeighbors G u) :
    (scan access).1 = balancedCheck G := by
  let vs := List.finRange n
  have equal (u v : Fin n) : (compareRows access u v vs).1.1 = true ↔ v ∈ sameRow G u := by
    rw [compare_equal, mem_sameRow]
    simp only [vs, List.mem_finRange, forall_const]
    constructor
    · intro h
      ext w
      rw [← closed, ← closed, h]
    · intro h w
      apply Bool.eq_iff_iff.mpr
      rw [closed, closed, h]
  have opposite (u v : Fin n) :
      (compareRows access u v vs).1.2 = true ↔ v ∈ oppositeRow G u := by
    simp only [compare_opposite, mem_oppositeRow, LiftAntipodes.Opposite, vs,
      List.mem_finRange, forall_const, bool_opposite, closed]
  have countEq (u : Fin n) : (countRows access u vs vs).1.1 = (sameRow G u).card := by
    rw [count_equal, countP_finRange]
    congr 1
    ext v
    exact (Finset.mem_filter.trans (by simp only [Finset.mem_univ, true_and])).trans (equal u v)
  have countOpp (u : Fin n) : (countRows access u vs vs).1.2 = (oppositeRow G u).card := by
    rw [count_opposite, countP_finRange]
    congr 1
    ext v
    exact (Finset.mem_filter.trans (by simp only [Finset.mem_univ, true_and])).trans (opposite u v)
  apply Bool.eq_iff_iff.mpr
  rw [scan, scan_value, balancedCheck_true]
  simp only [countEq, countOpp, vs, List.mem_finRange, forall_const]

theorem indexed_correct (g : FiniteGraph) [DecidableRel g.graph.Adj] :
    (scan (indexed (n := g.n) (adjBits g))).1 = balancedCheck g.graph :=
  scan_correct g.graph _ (indexed_closed g)

theorem sequential_correct (g : FiniteGraph) [DecidableRel g.graph.Adj] :
    (scan (sequential (n := g.n) (adjBits g))).1 = balancedCheck g.graph :=
  scan_correct g.graph _ (sequential_closed g)

end GraphIsoResearch.AntipodalMatrixScan
