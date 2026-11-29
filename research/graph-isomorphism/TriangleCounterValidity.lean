import TriangleCounterProgram

namespace GraphIsoResearch.TriangleCounterProgram

/-- Registers whose unary stack can change during this piece of code. -/
def writes : Code → Finset Counter
  | .empty | .record => ∅
  | .inc r | .clear r | .addCopy _ r => {r}
  | .read _ => {.index}
  | .seq a b => writes a ∪ writes b
  | .repeat r body => insert r (writes body)

/-- The countdown belongs to the loop. Preserving copies have disjoint ports. -/
def valid : Code → Bool
  | .seq a b => valid a && valid b
  | .repeat r body => decide (r ∉ writes body) && valid body
  | .addCopy src dst => decide (src ≠ dst)
  | _ => true

private theorem repeat_preserves (r q : Counter) (hr : q ≠ r)
    (body : State → State × ℕ) (preserves : ∀ s, (body s).1.reg q = s.reg q)
    (n : ℕ) (s : State) : (repeatRun r body n s).1.reg q = s.reg q := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    simp only [repeatRun]
    rw [ih, preserves]
    simp [write, Function.update_of_ne hr]

/-- Compilation may use any untouched counter as a caller-owned countdown. -/
theorem untouched (bits : List Bool) (c : Code) (q : Counter) (h : q ∉ writes c) (s : State) :
    (run bits c s).1.reg q = s.reg q := by
  induction c generalizing s with
  | empty | record => rfl
  | inc r | clear r | addCopy _ r =>
    have ne : q ≠ r := by simpa [writes] using h
    simp [run,write,Function.update_of_ne ne]
  | read b =>
    have ne : q ≠ .index := by simpa [writes] using h
    simp [run,write,Function.update_of_ne ne]
  | seq a b ia ib =>
    have ab : q ∉ writes a ∧ q ∉ writes b := by simpa [writes] using h
    exact (ib ab.2 _).trans (ia ab.1 s)
  | «repeat» r body ih =>
    have ab : q ≠ r ∧ q ∉ writes body := by simpa [writes] using h
    exact repeat_preserves r q ab.1 _ (ih ab.2) _ s

theorem program_valid : valid program = true := by decide

end GraphIsoResearch.TriangleCounterProgram
