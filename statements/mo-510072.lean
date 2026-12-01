import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.Solvable

/-!
# Algorithm for recognizing elements of subgroups in the derived series of a free group

Source: https://mathoverflow.net/questions/510072

A word is a list of signed letters, with `true` denoting the positive sign. Both the
word and the derived depth are inputs. Depth zero denotes the whole free group. The
alphabet can be any type with decidable equality, including arbitrary generator names
encoded as natural numbers.

Start with every pair of prefixes equivalent. In each round, record signed edge counts
along each prefix. An edge is identified by its positive source vertex in the previous
table and its generator label. Two prefixes remain equivalent exactly when their previous
endpoints and all their signed edge counts agree. Once a table is fixed under refinement,
the result is the same at every later depth.

The algorithm also returns a count of its bounded loop slots. Each slot takes a constant
number of indexed accesses, integer operations, or equality tests on generator names.
For a word of length `n`, the signed counters have magnitude at most `n`. The cap on the
number of rounds gives polynomial bit complexity for binary-encoded generator names and
depth, including the cost of reading the input.
-/

namespace OMA.S_mo_510072

abbrev PrefixTable (n : ℕ) := Vector (Vector Bool (n + 1)) (n + 1)

/-- A computed value together with its count of loop slots. -/
structure Counted (α : Type*) where
  value : α
  steps : ℕ

/-- Charge one slot for each entry, in addition to the charges incurred by that entry. -/
def tabulate {α : Type*} {n : ℕ} (f : Fin n → Counted α) : Counted (Vector α n) :=
  let entries := Vector.ofFn f
  ⟨entries.map (·.value), n + (entries.toList.map (·.steps)).sum⟩

def positiveSource {n : ℕ} (positive : Bool) (e : Fin n) : Fin (n + 1) :=
  if positive then e.castSucc else e.succ

def edgeSign (positive : Bool) : ℤ :=
  if positive then 1 else -1

def counts {α : Type*} [DecidableEq α] {n : ℕ} (letters : Vector (α × Bool) n)
    (t : PrefixTable n) : Counted (Vector (Vector ℤ n) (n + 1)) :=
  tabulate fun i : Fin (n + 1) =>
    tabulate fun e : Fin n =>
      let terms := List.ofFn fun j : Fin n =>
        let a := letters[j.val]
        let b := letters[e.val]
        let u := positiveSource a.2 j
        let v := positiveSource b.2 e
        if j.val < i.val ∧ a.1 = b.1 ∧ t[u.val][v.val] = true then edgeSign a.2 else 0
      ⟨terms.sum, terms.length⟩

def refine {α : Type*} [DecidableEq α] {n : ℕ} (letters : Vector (α × Bool) n)
    (t : PrefixTable n) : Counted (PrefixTable n) :=
  let c := counts letters t
  let r := tabulate fun i : Fin (n + 1) =>
    tabulate fun j : Fin (n + 1) =>
      let edges := List.finRange n
      ⟨t[i.val][j.val] && edges.all (fun e => c.value[i.val][e.val] == c.value[j.val][e.val]),
        edges.length⟩
  ⟨r.value, c.steps + r.steps⟩

def prefixTables {α : Type*} [DecidableEq α] {n : ℕ} (letters : Vector (α × Bool) n) :
    ℕ → Counted (PrefixTable n)
  | 0 => tabulate fun _ => tabulate fun _ => ⟨true, 0⟩
  | d + 1 =>
    let old := prefixTables letters d
    let next := refine letters old.value
    ⟨next.value, old.steps + next.steps⟩

def recognize {α : Type*} [DecidableEq α] (d : ℕ) (w : List (α × Bool)) : Counted Bool :=
  let letters : Vector (α × Bool) w.length := ⟨w.toArray, List.size_toArray⟩
  let result := prefixTables letters (min d ((w.length + 1)^2))
  ⟨result.value[0][w.length], result.steps + w.length + 1⟩

theorem main :
    ∀ (α : Type*) [DecidableEq α] (d : ℕ) (w : List (α × Bool)),
      ((recognize d w).value = true ↔ FreeGroup.mk w ∈ derivedSeries (FreeGroup α) d) ∧
      (recognize d w).steps ≤ 6 * (min d ((w.length + 1)^2) + 1) * (w.length + 1)^3 := by sorry

end OMA.S_mo_510072
