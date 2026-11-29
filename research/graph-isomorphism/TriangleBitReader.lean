import Mathlib.Computability.TuringMachine.Computable
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic

/-! Read one bit at a unary index and restore the payload stack. -/

namespace GraphIsoResearch.TriangleBitReader

open Turing Turing.TM2

abbrev Key := Option Bool
abbrev Reg := Option Bool × Option Bool

def tape : Key := some false
def scratch : Key := some true
def index : Key := none

abbrev Alphabet : Key → Type := fun _ => Bool

/-- The first register slot holds the temporary symbol, and the second retains
the result throughout rewinding. -/
def instruction : Bool → Stmt Alphabet Bool Reg
  | false =>
    .pop index (fun v x => (x.map fun _ => false, v.2))
      (.branch (fun v => v.1.isNone)
        (.peek tape (fun _ x => (none, x)) (.goto (fun _ => true)))
        (.pop tape (fun v x => (x, v.2))
          (.branch (fun v => v.1.isNone)
            (.goto (fun _ => false))
            (.push scratch (fun v => v.1.getD false) (.goto (fun _ => false))))))
  | true =>
    .pop scratch (fun v x => (x, v.2))
      (.branch (fun v => v.1.isNone)
        .halt (.push tape (fun v => v.1.getD false) (.goto (fun _ => true))))

/-- The first label advances to the selected position and the second rewinds. -/
def machine : FinTM2 where
  K := Key
  k₀ := tape
  k₁ := tape
  Γ := Alphabet
  Λ := Bool
  main := false
  σ := Reg
  initialState := (none, none)
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := instruction

def cfg (label : Option Bool) (bits reverse : List Bool) (unary : List Bool)
    (reg : Reg) : machine.Cfg where
  l := label
  var := reg
  stk
    | none => unary
    | some false => bits
    | some true => reverse

private theorem cfg_eq {a b : machine.Cfg} (hl : a.l = b.l) (hv : a.var = b.var)
    (hs : a.stk = b.stk) : a = b := by cases a; cases b; congr

private theorem advance_cons (b : Bool) (bits reverse : List Bool) (unary : List Bool)
    (reg : Reg) :
    machine.step (cfg (some false) (b :: bits) reverse (true :: unary) reg) =
      some (cfg (some false) bits (b :: reverse) unary (some b, reg.2)) := by
  apply congrArg some
  apply cfg_eq <;> try rfl
  funext k
  cases k with
  | none => rfl
  | some k => cases k <;> rfl

private theorem advance_empty (reverse : List Bool) (unary : List Bool) (reg : Reg) :
    machine.step (cfg (some false) [] reverse (true :: unary) reg) =
      some (cfg (some false) [] reverse unary (none, reg.2)) := by
  apply congrArg some
  apply cfg_eq <;> try rfl
  funext k
  cases k with
  | none => rfl
  | some k => cases k <;> rfl

private theorem switch (bits reverse : List Bool) (reg : Reg) :
    machine.step (cfg (some false) bits reverse [] reg) =
      some (cfg (some true) bits reverse [] (none, bits.head?)) := by
  apply congrArg some
  apply cfg_eq <;> try rfl
  funext k
  cases k with
  | none => rfl
  | some k => cases k <;> rfl

private theorem rewind_cons (bits : List Bool) (b : Bool) (reverse : List Bool) (reg : Reg) :
    machine.step (cfg (some true) bits (b :: reverse) [] reg) =
      some (cfg (some true) (b :: bits) reverse [] (some b, reg.2)) := by
  apply congrArg some
  apply cfg_eq <;> try rfl
  funext k
  cases k with
  | none => rfl
  | some k => cases k <;> rfl

private theorem rewind_empty (bits : List Bool) (reg : Reg) :
    machine.step (cfg (some true) bits [] [] reg) =
      some (cfg none bits [] [] (none, reg.2)) := by
  apply congrArg some
  apply cfg_eq <;> try rfl
  funext k
  cases k with
  | none => rfl
  | some k => cases k <;> rfl

theorem scan (k : ℕ) (bits reverse : List Bool) (reg : Reg) :
    (flip Option.bind machine.step)^[k+1]
      (some (cfg (some false) bits reverse (List.replicate k true) reg)) =
      some (cfg (some true) (bits.drop k) ((bits.take k).reverse ++ reverse) []
        (none, (bits.drop k).head?)) := by
  induction k generalizing bits reverse reg with
  | zero => exact switch bits reverse reg
  | succ k ih =>
    rw [Nat.succ_add, Function.iterate_succ_apply]
    cases bits with
    | nil =>
      change (flip Option.bind machine.step)^[k+1]
        (machine.step (cfg (some false) [] reverse (true :: List.replicate k true) reg)) = _
      rw [advance_empty, ih]
      simp
    | cons b bits =>
      change (flip Option.bind machine.step)^[k+1]
        (machine.step (cfg (some false) (b :: bits) reverse (true :: List.replicate k true) reg)) = _
      rw [advance_cons, ih]
      simp [List.take_succ_cons, List.drop_succ_cons, List.reverse_cons, List.append_assoc]

theorem rewind (bits reverse : List Bool) (reg : Reg) :
    (flip Option.bind machine.step)^[reverse.length+1]
      (some (cfg (some true) bits reverse [] reg)) =
      some (cfg none (reverse.reverse ++ bits) [] [] (none, reg.2)) := by
  induction reverse generalizing bits reg with
  | nil => exact rewind_empty bits reg
  | cons b rest ih =>
    rw [List.length_cons, Nat.add_succ, Function.iterate_succ_apply]
    change (flip Option.bind machine.step)^[rest.length+1]
      (machine.step (cfg (some true) bits (b :: rest) [] reg)) = _
    rw [rewind_cons, ih]
    simp [List.reverse_cons, List.append_assoc]

def clock (k : ℕ) (bits : List Bool) : ℕ := (bits.take k).length + 1 + (k + 1)

theorem clock_eq (k : ℕ) (bits : List Bool) :
    clock k bits = k + min k bits.length + 2 := by
  rw [clock, List.length_take]
  omega

theorem clock_bound (k : ℕ) (bits : List Bool) : clock k bits ≤ k + bits.length + 2 := by
  rw [clock_eq]
  exact Nat.add_le_add_right (Nat.add_le_add_left (min_le_right _ _) _) _

/-- Read the zero-based index, returning none out of range. The tape is
restored exactly, and the unary counter and scratch stacks are both empty. -/
theorem run (k : ℕ) (bits : List Bool) (reg : Reg) :
    (flip Option.bind machine.step)^[clock k bits]
      (some (cfg (some false) bits [] (List.replicate k true) reg)) =
      some (cfg none bits [] [] (none, bits[k]?)) := by
  have h := scan k bits [] reg
  rw [List.append_nil] at h
  have hrew := rewind (bits.drop k) (bits.take k).reverse (none, (bits.drop k).head?)
  rw [List.length_reverse, List.reverse_reverse, List.take_append_drop] at hrew
  rw [clock, Function.iterate_add_apply, h, hrew]
  simp [List.head?_drop]

end GraphIsoResearch.TriangleBitReader
