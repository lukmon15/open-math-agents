import LiftMarkedRow
import LiftRowLayout
import Mathlib.Tactic

/-! Sequential row generation with exact consumption of the source matrix. -/
namespace GraphIsoResearch.LiftStreaming
open LiftMarkedRow LiftRowLayout LiftRowMachine

def isSourceRow (n u : ℕ) : Bool := decide (2 ≤ u ∧ u < n+2)

def outputRow (n u : ℕ) (row : List Bool) : List Bool :=
  let marked := markedRow n u row
  expand false marked ++ expand true marked

/-- Emit two rows per base vertex. Source rows consume n bits; cone and padding
    rows leave the input untouched. The second result is the unconsumed suffix. -/
def loop (n : ℕ) : ℕ → ℕ → List Bool → List Bool × List Bool
  | 0, _, rest => ([], rest)
  | count+1, u, rest =>
    let active := isSourceRow n u
    let row := if active then rest.take n else []
    let next := if active then rest.drop n else rest
    let tail := loop n count (u+1) next
    (outputRow n u row ++ tail.1, tail.2)

def expected (n : ℕ) (bits : List Bool) : ℕ → ℕ → List Bool
  | 0, _ => []
  | count+1, u =>
    outputRow n u (sourceRow n bits u) ++ expected n bits count (u+1)

private lemma active_remaining (n u : ℕ) (bits : List Bool) (hbits : bits.length = n*n)
    (hlo : 2 ≤ u) (hhi : u < n+2) :
    n ≤ (bits.drop ((u-2)*n)).length := by
  rw [List.length_drop, hbits]
  have h : u-2+1 ≤ n := by omega
  have hm := Nat.mul_le_mul_right n h
  rw [Nat.add_mul, Nat.one_mul] at hm
  omega

private lemma source_input (n u : ℕ) (bits suffix : List Bool) (hbits : bits.length = n*n)
    (hlo : 2 ≤ u) (hhi : u < n+2) :
    ((bits.drop ((u-2)*n)) ++ suffix).take n = sourceRow n bits u := by
  rw [List.take_append_of_le_length (active_remaining n u bits hbits hlo hhi)]
  rfl

private lemma active_next (n u : ℕ) (bits suffix : List Bool) (hbits : bits.length = n*n)
    (hlo : 2 ≤ u) (hhi : u < n+2) :
    ((bits.drop ((u-2)*n)) ++ suffix).drop n =
      bits.drop (((u+1)-2)*n) ++ suffix := by
  rw [List.drop_append_of_le_length (active_remaining n u bits hbits hlo hhi), List.drop_drop]
  congr 2
  have he : (u+1)-2 = (u-2)+1 := by omega
  rw [he, Nat.add_mul, Nat.one_mul]

private lemma padding_drop (n u : ℕ) (bits : List Bool) (hbits : bits.length = n*n)
    (hu : n+2 ≤ u) : bits.drop ((u-2)*n) = [] := by
  apply List.drop_eq_nil_of_le
  rw [hbits]
  have h : n ≤ u-2 := by omega
  simpa using Nat.mul_le_mul_right n h

private lemma inactive_next (n u : ℕ) (bits : List Bool) (hbits : bits.length = n*n)
    (h : ¬ (2 ≤ u ∧ u < n+2)) :
    bits.drop ((u-2)*n) = bits.drop (((u+1)-2)*n) := by
  by_cases hu : u < 2
  · have h1 : u-2 = 0 := by omega
    have h2 : (u+1)-2 = 0 := by omega
    simp [h1,h2]
  · have hp : n+2 ≤ u := by omega
    rw [padding_drop n u bits hbits hp, padding_drop n (u+1) bits hbits (by omega)]

private lemma inactive_row (n u : ℕ) (bits : List Bool)
    (h : ¬ (2 ≤ u ∧ u < n+2)) :
    outputRow n u [] = outputRow n u (sourceRow n bits u) := by
  unfold outputRow
  by_cases hu : u < 2
  · rw [markedRow_cone n u [] hu, markedRow_cone n u _ hu]
  · have hp : n+2 ≤ u := by omega
    rw [markedRow_padding n u [] hp, markedRow_padding n u _ hp]

theorem loop_correct (n count u : ℕ) (bits suffix : List Bool) (hbits : bits.length = n*n) :
    loop n count u (bits.drop ((u-2)*n) ++ suffix) =
      (expected n bits count u, bits.drop (((u+count)-2)*n) ++ suffix) := by
  induction count generalizing u with
  | zero => simp [loop, expected]
  | succ count ih =>
    by_cases h : 2 ≤ u ∧ u < n+2
    · have hi := ih (u+1)
      have hidx : u+1-2 = u-1 := by omega
      rw [hidx] at hi
      have hs := source_input n u bits suffix hbits h.1 h.2
      have hn := active_next n u bits suffix hbits h.1 h.2
      simp [loop, expected, isSourceRow, h, hs, hn, hi, Nat.add_comm, Nat.add_left_comm]
    · have hi := ih (u+1)
      have hidx : u+1-2 = u-1 := by omega
      rw [hidx] at hi
      have hn := inactive_next n u bits hbits h
      have hr := inactive_row n u bits h
      simp [loop, expected, isSourceRow, h, hr, hn, hi, Nat.add_comm, Nat.add_left_comm]

/-- The recursive reference output enumerates the marked rows in base order. -/
theorem expected_eq (n count u : ℕ) (bits : List Bool) (hbits : bits.length = n*n) :
    expected n bits count u =
      (List.range' u count).flatMap (fun v =>
        let row := (List.range (4*(n+1)+3)).map (marker n bits v)
        expand false row ++ expand true row) := by
  induction count generalizing u with
  | zero => simp [expected]
  | succ count ih =>
    simp only [expected, List.range'_succ, List.flatMap_cons, ih]
    rw [outputRow, markedRow_eq n u bits hbits]
    rfl

/-- The full loop emits the exact numeric lift, consuming the matrix and
    leaving any trailing input unchanged. -/
theorem full_correct (n : ℕ) (bits suffix : List Bool) (hbits : bits.length = n*n) :
    loop n (4*(n+1)+3) 0 (bits ++ suffix) =
      ((List.range (2*(4*(n+1)+3))).flatMap (fun r =>
        (List.range (2*(4*(n+1)+3))).map (LiftBitLayout.liftBit n bits r)), suffix) := by
  have h := loop_correct n (4*(n+1)+3) 0 bits suffix hbits
  have hd := padding_drop n (4*(n+1)+3) bits hbits (by omega)
  simp only [Nat.zero_sub, Nat.zero_mul, List.drop_zero, Nat.zero_add, hd, List.nil_append] at h
  rw [expected_eq n (4*(n+1)+3) 0 bits hbits] at h
  simpa [List.range'_eq_map_range, expand_all] using h

/-- Each base position contributes two Boolean rows of length twice the
    padded base order. -/
theorem expected_length (n count u : ℕ) (bits : List Bool) (hbits : bits.length = n*n) :
    (expected n bits count u).length = count * (4 * (4*(n+1)+3)) := by
  induction count generalizing u with
  | zero => simp [expected]
  | succ count ih =>
    simp only [expected, List.length_append, outputRow, expand_length,
      markedRow_length n u (sourceRow n bits u)
        (fun _ hu => sourceRow_length n bits u hbits hu), ih, Nat.add_mul, Nat.one_mul]
    omega

end GraphIsoResearch.LiftStreaming
