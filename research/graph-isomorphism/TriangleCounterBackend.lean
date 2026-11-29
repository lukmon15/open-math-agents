import TriangleCounterCompile
import TriangleCounterSimulation
import TriangleStructuralRead
import Mathlib.Tactic

namespace GraphIsoResearch.TriangleCounterBackend
open Turing.TM2 StateTransition Function
open TriangleCounterProgram TriangleCounterCompile TriangleCounterSimulation TriangleStructuralRead
open GraphIsoResearch.MachinePairTransfer (atLabel)

variable {L : Type} [DecidableEq L]
abbrev Reg := TriangleStructuralRead.Register Flags
abbrev Instruction (L : Type) := Stmt (fun _ : Stack => Bool) L Reg

private def caller (s : State) : Flags × Option Bool := (flags s, none)

def stateAt (matrix : List Bool) (l : L) (s : State) : Cfg (fun _ : Stack => Bool) L Reg :=
  atLabel l (caller s) (bank matrix s)

def recordFlag (f : Flags × Option Bool) : Flags × Option Bool :=
  ((f.1.1, f.1.2 || (f.1.1 .first && f.1.1 .second && f.1.1 .third)), none)

private def fallback : Flags := (fun _ => false, false)

noncomputable def backend (matrix : List Bool) :
    Backend L (Cfg (fun _ : Stack => Bool) L Reg) (Instruction L) where
  config := stateAt matrix
  step := step
  inc := fun r next => incCode (.inl r) next
  dec := fun r no yes => decCode (.inl r) no yes
  clear := fun r loop next => clearCode (.inl r) loop next
  addCopy := fun src dst labels next b => copyCode (.inl src) (.inr 2) (.inl dst)
    (labels false) (labels true) next b
  read := fun b labels next flag => match flag with
    | none => TriangleStructuralRead.dispatch (writeFlag b) next
    | some a => TriangleStructuralRead.code readPorts (Function.Embedding.some.trans labels)
        (labels none) fallback a
  record := fun next => registerCode recordFlag next

private theorem bank_write (matrix : List Bool) (s : State) (r : Counter) (n : ℕ) :
    bank matrix (write s r n) = update (bank matrix s) (.inl r) (List.replicate n true) := by
  funext k
  cases k with
  | inl k =>
    by_cases h : k = r
    · subst k; simp [bank, write]
    · simp [bank, write, Function.update, h]
  | inr k => simp [bank]

private theorem flags_write (s : State) (r : Counter) (n : ℕ) : flags (write s r n) = flags s := rfl

omit [DecidableEq L] in
theorem sound (matrix : List Bool) (p : L → Instruction L) : Sound (backend matrix) matrix p where
  inc := by
    intro r l next hp s
    have h := inc_step p (.inl r) l next hp (caller s) (bank matrix s)
    change step p (stateAt matrix l s) = some (stateAt matrix next (write s r (s.reg r+1)))
    simpa [stateAt, caller, flags_write, bank_write, bank, List.replicate_succ] using h
  dec_zero := by
    intro r l no yes hp s hz
    have h := dec_zero p (.inl r) l no yes hp (caller s) (bank matrix s) (by simp [bank, hz])
    exact h
  dec_succ := by
    intro r l no yes hp s k hk
    have h := dec_succ p (.inl r) l no yes hp (caller s) (bank matrix s) true
      (List.replicate k true) (by simp [bank, hk, List.replicate_succ])
    change step p (stateAt matrix l s) = some (stateAt matrix yes (write s r k))
    simpa [stateAt, caller, flags_write, bank_write] using h
  clear := by
    intro r l next hp s
    have h := clear_run p (.inl r) l next hp (caller s) (bank matrix s)
      (List.replicate (s.reg r) true)
    simp only [List.length_replicate] at h
    have hs : update (bank matrix s) (.inl r) (List.replicate (s.reg r) true) = bank matrix s := by
      change update (bank matrix s) (.inl r) ((bank matrix s) (.inl r)) = _
      exact update_eq_self _ _
    rw [hs] at h
    change (flip Option.bind (step p))^[s.reg r+1] (some (stateAt matrix l s)) =
      some (stateAt matrix next (write s r 0))
    simpa [stateAt, caller, flags_write, bank_write] using h
  addCopy := by
    intro src dst hne labels next hp s
    have copyH : p (labels false) = copyCode (.inl src) (.inr 2) (.inl dst)
      (labels false) (labels true) next false := hp false
    have restoreH : p (labels true) = copyCode (.inl src) (.inr 2) (.inl dst)
      (labels false) (labels true) next true := hp true
    have h := addCopy_run p (by intro e; cases e) (by intro e; exact hne (Sum.inl.inj e))
      (by intro e; cases e) (labels false) (labels true) next copyH restoreH
      (caller s) (bank matrix s) (s.reg src) (List.replicate (s.reg dst) true)
    have startEq : MachineDuplicate.place3 (.inl src) (.inr (2 : Fin 3)) (.inl dst)
        (bank matrix s) (List.replicate (s.reg src) true) [] (List.replicate (s.reg dst) true) = bank matrix s := by
      change update (update (update (bank matrix s) (.inl src) ((bank matrix s) (.inl src)))
        (.inr 2) ((bank matrix s) (.inr 2))) (.inl dst) ((bank matrix s) (.inl dst)) = _
      rw [update_eq_self, update_eq_self, update_eq_self]
    rw [startEq] at h
    have endEq : MachineDuplicate.place3 (.inl src) (.inr (2 : Fin 3)) (.inl dst)
        (bank matrix s) (List.replicate (s.reg src) true) []
        (List.replicate (s.reg src) true ++ List.replicate (s.reg dst) true) =
        bank matrix (write s dst (s.reg dst+s.reg src)) := by
      rw [bank_write]
      change update (update (update (bank matrix s) (.inl src) ((bank matrix s) (.inl src)))
        (.inr 2) ((bank matrix s) (.inr 2))) (.inl dst)
        (List.replicate (s.reg src) true ++ List.replicate (s.reg dst) true) = _
      rw [update_eq_self, update_eq_self, ← List.replicate_add, Nat.add_comm]
    rw [endEq] at h
    have cost : (s.reg src+1)+(s.reg src+1) = (run matrix (.addCopy src dst) s).2 := by simp [run]; omega
    rw [cost] at h
    change (flip Option.bind (step p))^[(run matrix (.addCopy src dst) s).2]
      (some (stateAt matrix (labels false) s)) =
      some (stateAt matrix next (run matrix (.addCopy src dst) s).1)
    exact h
  read := by
    intro b labels next hp s
    have hs : ∀ k, p ((Function.Embedding.some.trans labels) k) =
        TriangleStructuralRead.code readPorts (Function.Embedding.some.trans labels) (labels none) fallback k := by
      intro k
      exact hp (some k)
    have hr : p (labels none) = TriangleStructuralRead.dispatch (writeFlag b) next := hp none
    have h := TriangleStructuralRead.leaf p (Function.Embedding.some.trans labels) (labels none)
      next fallback b hs hr matrix s
    exact h
  record := by
    intro l next hp s
    have h := register_step p recordFlag l next hp (caller s) (bank matrix s)
    have hb : bank matrix (run matrix .record s).1 = bank matrix s := by
      funext k
      cases k <;> rfl
    change step p (stateAt matrix l s) =
      some (atLabel next (flags (run matrix .record s).1, none) (bank matrix (run matrix .record s).1))
    rw [hb]
    simpa only [stateAt, caller, flags, recordFlag, run] using h

omit [DecidableEq L] in
/-- The generated instructions do not depend on the matrix stored in the bank. -/
theorem compile_eq (a b : List Bool) (c : Code) (labels : Labels c ↪ L)
    (next : L) (l : Labels c) :
    compile (backend a) c labels next l = compile (backend b) c labels next l := by
  induction c generalizing next with
  | empty => exact nomatch l
  | seq x y ihx ihy =>
    cases l with
    | inl l => exact ihx _ _ l
    | inr l => exact ihy _ _ l
  | «repeat» r body ih =>
    cases l with
    | none => rfl
    | some l => exact ih _ _ l
  | inc r => rfl
  | clear r => rfl
  | addCopy src dst => rfl
  | read flag => cases l <;> rfl
  | record => rfl

omit [DecidableEq L] in
/-- Any valid structured program compiled with matrix-independent instructions
executes on the concrete Bool stacks in exactly its abstract cost. -/
theorem execute (matrix : List Bool) (p : L → Instruction L) (c : Code)
    (validCode : valid c = true) (labels : Labels c ↪ L) (next : L)
    (agree : ∀ l, p (labels l) = compile (backend []) c labels next l) (s : State) :
    (flip Option.bind (step p))^[(run matrix c s).2]
      (some (stateAt matrix (entry c labels next) s)) =
      some (stateAt matrix next (run matrix c s).1) := by
  have compiled : ∀ l, p (labels l) = compile (backend matrix) c labels next l := by
    intro l
    exact (agree l).trans (compile_eq [] matrix c labels next l)
  exact TriangleCounterSimulation.simulate (backend matrix) matrix p (sound matrix p)
    c validCode labels next compiled s

end GraphIsoResearch.TriangleCounterBackend
