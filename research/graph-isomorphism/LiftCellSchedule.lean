import LiftCellMachine
import LiftMarkedRow

namespace GraphIsoResearch.LiftCellSchedule

open LiftCellMachine LiftMarkedRow

/-- An absent entry reads the next source bit. A present entry supplies a fixed sign. -/
def rowPlan (n u : ℕ) : List (Option Bool) :=
  if u < 2 then
    (List.replicate (n+2) (some true)) ++ List.replicate (3*n+5) (some false)
  else if u < n+2 then
    [some true, some true] ++ List.replicate n none ++ List.replicate (3*n+5) (some false)
  else List.replicate (4*(n+1)+3) (some false)

def ordinary : Option Bool → Instruction
  | none => .read
  | some b => .constant b

/-- Marking a diagonal read preserves consumption of the original diagonal bit. -/
def schedule : ℕ → List (Option Bool) → List Instruction
  | _, [] => []
  | 0, x::xs => .diagonal x.isNone :: xs.map ordinary
  | k+1, x::xs => ordinary x :: schedule k xs

private def fill : List (Option Bool) → List Bool → List Bool × List Bool
  | [], rest => ([], rest)
  | x::xs, rest =>
    let bit := x.getD (rest.headD false)
    let more := fill xs (if x.isNone then rest.tail else rest)
    (bit::more.1, more.2)

private theorem ordinary_run (plan : List (Option Bool)) (rest : List Bool) :
    evaluate (plan.map ordinary) rest = ((fill plan rest).1.map some, (fill plan rest).2) := by
  induction plan generalizing rest with
  | nil => rfl
  | cons x xs ih => cases x <;> cases rest <;> simp [evaluate, ordinary, fill, ih]

private theorem schedule_run (k : ℕ) (plan : List (Option Bool)) (rest : List Bool) :
    evaluate (schedule k plan) rest = (markAt k (fill plan rest).1, (fill plan rest).2) := by
  induction plan generalizing k rest with
  | nil => cases k <;> rfl
  | cons x xs ih =>
    cases k <;> cases x <;> cases rest <;>
      simp [schedule, evaluate, ordinary, fill, markAt, ordinary_run, ih]

private theorem fill_known (xs : List Bool) (tail : List (Option Bool)) (rest : List Bool) :
    fill (xs.map some ++ tail) rest = (xs ++ (fill tail rest).1, (fill tail rest).2) := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [fill, ih]

private theorem fill_read (xs : List Bool) (tail : List (Option Bool)) (rest : List Bool) :
    fill (List.replicate xs.length none ++ tail) (xs ++ rest) =
      (xs ++ (fill tail rest).1, (fill tail rest).2) := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [List.replicate_succ, fill, ih]

private theorem fill_rep (k : ℕ) (b : Bool) (tail : List (Option Bool)) (rest : List Bool) :
    fill (List.replicate k (some b) ++ tail) rest =
      (List.replicate k b ++ (fill tail rest).1, (fill tail rest).2) := by
  simpa using fill_known (List.replicate k b) tail rest

/-- The row instructions run on the unmodified source bits and leave precisely
the suffix after the row. Cone and padding rows consume no input. -/
theorem row_run (n u : ℕ) (row rest : List Bool)
    (width : 2 ≤ u → u < n+2 → row.length = n) :
    evaluate (schedule u (rowPlan n u)) (if 2 ≤ u ∧ u < n+2 then row ++ rest else rest) =
      (markedRow n u row, rest) := by
  rw [schedule_run]
  have rep (k : ℕ) (b : Bool) : fill (List.replicate k (some b)) rest =
      (List.replicate k b, rest) := by simpa [fill] using fill_rep k b [] rest
  by_cases cone : u < 2
  · have out : ¬(2 ≤ u ∧ u < n+2) := by omega
    simp [rowPlan, cone, out, fill_rep, rep, markedRow_cone n u row cone]
  · have lo : 2 ≤ u := by omega
    by_cases core : u < n+2
    · have hr := fill_read row (List.replicate (3*n+5) (some false)) rest
      rw [width lo core] at hr
      simp [rowPlan, cone, lo, core, fill, hr, rep, markedRow_source n u row lo core]
    · simp [rowPlan, cone, core, rep, markedRow_padding n u row (by omega)]

theorem schedule_length (k : ℕ) (plan : List (Option Bool)) :
    (schedule k plan).length = plan.length := by
  induction plan generalizing k with
  | nil => cases k <;> rfl
  | cons x xs ih => cases k <;> simp [schedule, ih]

theorem rowPlan_length (n u : ℕ) : (rowPlan n u).length = 4*(n+1)+3 := by
  unfold rowPlan
  split
  · simp; omega
  · split
    · simp; omega
    · simp

/-- One entire base row runs in the cell machine with one transition per
column and a final halt. Both layer outputs and the unread suffix are exact. -/
theorem machine_row (n u : ℕ) (row rest low high : List Bool)
    (width : 2 ≤ u → u < n+2 → row.length = n) :
    (flip Option.bind machine.step)^[4*(n+1)+4]
      (some (scanning (schedule u (rowPlan n u))
        (if 2 ≤ u ∧ u < n+2 then row ++ rest else rest) low high)) =
      some (stopped rest
        ((LiftRowMachine.expand false (markedRow n u row)).reverse ++ low)
        ((LiftRowMachine.expand true (markedRow n u row)).reverse ++ high)) := by
  simpa only [row_run n u row rest width, schedule_length, rowPlan_length,
    Nat.add_assoc, Nat.reduceAdd] using run_scanning (schedule u (rowPlan n u))
      (if 2 ≤ u ∧ u < n+2 then row ++ rest else rest) low high

/-- Total transition count of the cell evaluator over every row of both
graphs. The bound concerns these scans, excluding scheduling and framing. -/
theorem pair_scan_clock (g h : OMA.S_wpc_graph_isomorphism_in_p.FiniteGraph) :
    (4*(g.n+1)+3)*(4*(g.n+1)+4) + (4*(h.n+1)+3)*(4*(h.n+1)+4) ≤
      76 * (OMA.S_wpc_graph_isomorphism_in_p.encodeGraphPair (g,h)).length := by
  have cost (n : ℕ) : (4*(n+1)+3)*(4*(n+1)+4) ≤ 76*n^2+56 := by
    cases n with
    | zero => decide
    | succ n => ring_nf; omega
  have := cost g.n
  have := cost h.n
  simp only [OMA.S_wpc_graph_isomorphism_in_p.encodeGraphPair_length]
  omega

end GraphIsoResearch.LiftCellSchedule
