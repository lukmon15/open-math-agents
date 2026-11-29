import LiftBitLayout

/-! Streaming preparation of one row of the signed base graph. -/
namespace GraphIsoResearch.LiftMarkedRow

open GraphIsoResearch.LiftBitLayout
open OMA.S_wpc_graph_isomorphism_in_p
open scoped Classical

/-- Read a source row from the original matrix when the base row is original. -/
def sourceRow (n : ℕ) (bits : List Bool) (u : ℕ) : List Bool :=
  (bits.drop ((u - 2) * n)).take n

private theorem sourceRow_end_le {n u : ℕ} (hu : u < n + 2) :
    (u - 2) * n + n ≤ n * n := by
  by_cases hz : n = 0
  · simp [hz]
  · have h : u - 2 + 1 ≤ n := by omega
    simpa [Nat.add_mul] using Nat.mul_le_mul_right n h

theorem sourceRow_length (n : ℕ) (bits : List Bool) (u : ℕ)
    (hbits : bits.length = n*n) (hu : u < n + 2) :
    (sourceRow n bits u).length = n := by
  unfold sourceRow
  apply List.length_take_of_le
  rw [List.length_drop, hbits]
  have := sourceRow_end_le hu
  omega

theorem original_sourceRow_get (g : FiniteGraph) (i j : Fin g.n) :
    (sourceRow g.n (adjBits g) (i.val + 2))[j.val]? =
      some (decide (g.graph.Adj i j)) := by
  classical
  rw [sourceRow, List.getElem?_take_of_lt j.isLt, List.getElem?_drop]
  simpa using source_bit g i j

private def rawRow (n u : ℕ) (row : List Bool) : List Bool :=
  if u < 2 then
    List.replicate (n + 2) true ++ List.replicate (3*n + 5) false
  else if u < n + 2 then
    (List.replicate 2 true ++ row) ++ List.replicate (3*n + 5) false
  else
    List.replicate (4*(n+1)+3) false

/-- Emit an absent sign at exactly the diagonal position. -/
def markAt : ℕ → List Bool → List (Option Bool)
  | _, [] => []
  | 0, _ :: xs => none :: xs.map some
  | k+1, x :: xs => some x :: markAt k xs

theorem markAt_length (u : ℕ) (xs : List Bool) :
    (markAt u xs).length = xs.length := by
  induction xs generalizing u with
  | nil => simp [markAt]
  | cons x xs ih => cases u <;> simp [markAt, ih]

theorem markAt_get (u v : ℕ) (xs : List Bool) :
    (markAt u xs)[v]? = (xs[v]?).map (fun s => if u = v then none else some s) := by
  induction xs generalizing u v with
  | nil => simp [markAt]
  | cons x xs ih => cases u <;> cases v <;> simp [markAt, ih]

/-- Make one marked row from a supplied original row.
Cone and padding rows do not use the supplied bits. -/
def markedRow (n u : ℕ) (row : List Bool) : List (Option Bool) :=
  markAt u (rawRow n u row)

theorem markedRow_cone (n u : ℕ) (row : List Bool) (hu : u < 2) :
    markedRow n u row =
      markAt u (List.replicate (n + 2) true ++ List.replicate (3*n + 5) false) := by
  simp [markedRow, rawRow, hu]

theorem markedRow_source (n u : ℕ) (row : List Bool) (hu : 2 ≤ u) (hcore : u < n + 2) :
    markedRow n u row =
      markAt u ((List.replicate 2 true ++ row) ++ List.replicate (3*n + 5) false) := by
  simp [markedRow, rawRow, Nat.not_lt.mpr hu, hcore]

theorem markedRow_padding (n u : ℕ) (row : List Bool) (hu : n + 2 ≤ u) :
    markedRow n u row = markAt u (List.replicate (4*(n+1)+3) false) := by
  have h : ¬ u < 2 := by omega
  simp [markedRow, rawRow, h, Nat.not_lt.mpr hu]

private theorem rawRow_length (n u : ℕ) (row : List Bool)
    (hrow : 2 ≤ u → u < n + 2 → row.length = n) :
    (rawRow n u row).length = 4*(n+1)+3 := by
  unfold rawRow
  split
  · simp
    omega
  · rename_i hspecial
    split
    · rename_i hu
      simp [hrow (by omega) hu]
      omega
    · simp

/-- The emitted row has the full padded width. Only original rows need source bits. -/
theorem markedRow_length (n u : ℕ) (row : List Bool)
    (hrow : 2 ≤ u → u < n + 2 → row.length = n) :
    (markedRow n u row).length = 4*(n+1)+3 := by
  rw [markedRow, markAt_length, rawRow_length n u row hrow]

private theorem appendPadding_get (n u v : ℕ) (bits core : List Bool)
    (hlen : core.length = n + 2) (hv : v < 4*(n+1)+3)
    (hcore : v < n + 2 → core[v]? = some (signBit n bits u v)) :
    (core ++ List.replicate (3*n + 5) false)[v]? = some (signBit n bits u v) := by
  by_cases hvcore : v < n + 2
  · rw [List.getElem?_append_left (by rwa [hlen])]
    exact hcore hvcore
  · rw [List.getElem?_append_right (by rw [hlen]; omega), hlen]
    rw [List.getElem?_replicate_of_lt (by omega)]
    simp [signBit, show n + 2 ≤ v by omega]

private theorem rawRow_get_ne (n u v : ℕ) (bits : List Bool)
    (hbits : bits.length = n*n) (hv : v < 4*(n+1)+3) (hne : u ≠ v) :
    (rawRow n u (sourceRow n bits u))[v]? = some (signBit n bits u v) := by
  unfold rawRow
  split
  · rename_i hu
    apply appendPadding_get n u v bits _ (by simp) hv
    intro hvcore
    rw [List.getElem?_replicate_of_lt hvcore]
    simp [signBit, hu, hne, Nat.not_le.mpr hvcore, show ¬ n + 2 ≤ u by omega]
  · rename_i hu
    split
    · rename_i hucore
      have hrow := sourceRow_length n bits u hbits hucore
      apply appendPadding_get n u v bits _ (by
        simp only [List.length_append, List.length_replicate, hrow]
        omega) hv
      intro hvcore
      by_cases hspecial : v < 2
      · rw [List.getElem?_append_left (by simpa using hspecial),
          List.getElem?_replicate_of_lt hspecial]
        simp [signBit, Nat.not_le.mpr hucore, Nat.not_le.mpr hvcore, hspecial, hne]
      · rw [List.getElem?_append_right (by simp; omega), List.length_replicate]
        have hj : v - 2 < n := by omega
        rw [sourceRow, List.getElem?_take_of_lt hj, List.getElem?_drop]
        have hidx : (u - 2) * n + (v - 2) < bits.length := by
          rw [hbits]
          exact (Nat.add_lt_add_left hj _).trans_le (sourceRow_end_le hucore)
        rw [List.getElem?_eq_getElem hidx]
        simp [signBit, Nat.not_le.mpr hucore, Nat.not_le.mpr hvcore, hu, hspecial, hidx]
    · rename_i hucore
      rw [List.getElem?_replicate_of_lt hv]
      simp [signBit, Nat.le_of_not_gt hucore]

/-- The diagonal is absent. Every other entry is precisely the sign bit used
by the checked numeric lift. -/
theorem markedRow_get (n u v : ℕ) (bits : List Bool) (hbits : bits.length = n*n)
    (hv : v < 4*(n+1)+3) :
    (markedRow n u (sourceRow n bits u))[v]? =
      some (if u = v then none else some (signBit n bits u v)) := by
  rw [markedRow, markAt_get]
  by_cases h : u = v
  · rw [if_pos h, List.getElem?_eq_getElem (by
      rw [rawRow_length n u _ (fun _ hu => sourceRow_length n bits u hbits hu)]
      exact hv)]
    simp [h]
  · rw [rawRow_get_ne n u v bits hbits hv h]
    rfl

theorem markedRow_eq (n u : ℕ) (bits : List Bool) (hbits : bits.length = n*n) :
    markedRow n u (sourceRow n bits u) =
      (List.range (4*(n+1)+3)).map (fun v =>
        if u = v then none else some (signBit n bits u v)) := by
  apply List.ext_getElem?
  intro v
  rw [List.getElem?_map]
  by_cases hv : v < 4*(n+1)+3
  · rw [markedRow_get n u v bits hbits hv, List.getElem?_range hv]
    rfl
  · rw [List.getElem?_eq_none (by
      rw [markedRow_length n u _ (fun _ hu => sourceRow_length n bits u hbits hu)]
      exact Nat.le_of_not_gt hv)]
    rw [List.getElem?_eq_none (by simpa using Nat.le_of_not_gt hv)]
    rfl

theorem graph_markedRow_get (g : FiniteGraph) (u v : ℕ) (hv : v < 4*(g.n+1)+3) :
    (markedRow g.n u (sourceRow g.n (adjBits g) u))[v]? =
      some (if u = v then none else some (signBit g.n (adjBits g) u v)) :=
  markedRow_get g.n u v (adjBits g) (by simpa [pow_two] using adjBits_length g) hv

/-- At order zero no source row is read, even if arbitrary bits are supplied. -/
theorem markedRow_zero_no_source (u : ℕ) (row : List Bool) :
    markedRow 0 u row = markedRow 0 u [] := by
  unfold markedRow rawRow
  by_cases hu : u < 2 <;> simp [hu]

end GraphIsoResearch.LiftMarkedRow
