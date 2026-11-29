import TriangleReadPort
import MachinePairTransfer
import TriangleCounterProgram

/-! The read-and-dispatch subroutine in the structural compiler's register layout. -/

namespace GraphIsoResearch.TriangleStructuralRead

open Turing.TM2 MachinePorts GraphIsomorphismResearch.MachineSimulation
open GraphIsoResearch.MachinePairTransfer (atLabel)

variable {K L S : Type} [DecidableEq K]

abbrev Register (S : Type) := (S × Option Bool) × Option Bool

abbrev Program (K L S : Type) := L → Stmt (fun _ : K => Bool) L (Register S)

private def assoc (S : Type) : TriangleReadPort.Reg S ≃ Register S where
  toFun x := ((x.1, x.2.1), x.2.2)
  invFun x := (x.1.1, x.1.2, x.2)
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

private def changeRegister {A B : Type} (e : A ≃ B) :
    Context (fun _ : K => Bool) (fun _ : K => Bool) L L A B where
  stack := Function.Embedding.refl _
  symbol := fun _ => Equiv.refl _
  label := Function.Embedding.refl _
  reg := e
  read := e.symm
  write := fun _ a => e a
  read_reg := e.symm_apply_apply
  write_reg := fun _ _ => rfl
  embedStacks := id
  lookup := fun s k => (List.map_id (s k)).symm
  update := fun s k xs => by
    change Function.update s k xs = Function.update s k (xs.map id)
    rw [List.map_id]
  finish := none

private theorem compile_inverse {A B : Type} (e : A ≃ B)
    (q : Stmt (fun _ : K => Bool) L A) :
    (changeRegister e.symm).compile ((changeRegister e).compile q) = q := by
  induction q with
  | push k f q ih | peek k f q ih | pop k f q ih =>
    simp only [Context.compile, ih]
    simp [changeRegister]
  | load f q ih =>
    simp only [Context.compile, ih]
    simp [changeRegister]
  | branch f q r iq ir =>
    simp only [Context.compile, iq, ir]
    simp [changeRegister]
  | goto f => simp [Context.compile, changeRegister]
  | halt => rfl

noncomputable def code (ports : Ports TriangleBitReader.Alphabet (fun _ : K => Bool))
    (labels : Bool ↪ L) (ret : L) (fallback : S) (label : Bool) :
    Stmt (fun _ : K => Bool) L (Register S) :=
  (changeRegister (assoc S)).compile (TriangleReadPort.code ports labels ret fallback label)

def dispatch (write : S → Bool → S) (next : L) : Stmt (fun _ : K => Bool) L (Register S) :=
  (changeRegister (assoc S)).compile (TriangleReadPort.dispatchWrite write next next)

/-- The caller and temporary reader fields use the compiler's left-associated
register layout. At entry and return both temporary fields are empty. -/
theorem runOnBank (ports : Ports TriangleBitReader.Alphabet (fun _ : K => Bool))
    (bank : K → List Bool) (labels : Bool ↪ L) (ret next : L)
    (state fallback : S) (write : S → Bool → S) (program : Program K L S)
    (readCode : ∀ l, program (labels l) = code ports labels ret fallback l)
    (retCode : program ret = dispatch write next)
    (bits : List Bool) (k : ℕ) (ready : TriangleReadPort.Ready ports bank bits k) :
    (flip Option.bind (step program))^[TriangleBitReader.clock k bits + 1]
      (some (atLabel (labels false) (state, none) bank)) =
      some (atLabel next (write state (bits[k]?.getD false), none)
        (Function.update bank (ports.index TriangleBitReader.index) [])) := by
  let ctx : Context (fun _ : K => Bool) (fun _ : K => Bool) L L
      (TriangleReadPort.Reg S) (Register S) := changeRegister (assoc S)
  let source (label : L) := (changeRegister (assoc S).symm).compile (program label)
  have hs (label : L) : program (ctx.label label) = ctx.compile (source label) :=
    (compile_inverse (assoc S).symm (program label)).symm
  have sourceRead (label : Bool) :
      source (labels label) = TriangleReadPort.code ports labels ret fallback label := by
    change (changeRegister (assoc S).symm).compile (program (labels label)) = _
    rw [readCode, code, compile_inverse]
  have sourceReturn : source ret = TriangleReadPort.dispatchWrite write next next := by
    change (changeRegister (assoc S).symm).compile (program ret) = _
    rw [retCode, dispatch, compile_inverse]
  have h := TriangleReadPort.runOnBankWrite ports bank labels ret next next state fallback
    write source sourceRead sourceReturn bits k ready
  rw [ite_self] at h
  exact iterate_some ctx.cfg (fun {_ _} step => ctx.simulate_step hs step) _ h

section Leaf

open TriangleCounterProgram

abbrev Stack := Counter ⊕ Fin 3
abbrev Flags := (Bit → Bool) × Bool

def flags (s : State) : Flags := (s.bit, s.found)

def initialFlags : Flags := (fun _ => false, false)

@[simp] theorem flags_initial (n : ℕ) : flags (initial n) = initialFlags := rfl

def bank (matrix : List Bool) (s : State) : Stack → List Bool
  | .inl r => List.replicate (s.reg r) true
  | .inr d => if d = 0 then matrix else []

def readPorts : Ports TriangleBitReader.Alphabet (fun _ : Stack => Bool) where
  index :=
    { toFun := fun k => match k with
        | none => .inl .index
        | some false => .inr 0
        | some true => .inr 1
      inj' := by
        intro a b h
        cases a with
        | none => cases b with
          | none => rfl
          | some b => cases b <;> contradiction
        | some a =>
          cases b with
          | none => cases a <;> contradiction
          | some b => cases a <;> cases b <;> first | rfl | contradiction }
  symbol := fun _ => Equiv.refl Bool

def writeFlag (which : Bit) (before : Flags) (value : Bool) : Flags :=
  (Function.update before.1 which value, before.2)

theorem ready (matrix : List Bool) (s : State) :
    TriangleReadPort.Ready readPorts (bank matrix s) matrix (s.reg .index) := by
  intro j
  cases j with
  | none => exact List.map_id _
  | some j =>
    cases j
    · exact List.map_id _
    · rfl

private theorem atOffset_eq (bits : List Bool) (k : ℕ) :
    TriangleMatrixScan.atOffset bits k = (bits[k]?).getD false := by
  induction bits generalizing k with
  | nil => simp [TriangleMatrixScan.atOffset]
  | cons b bs ih => cases k <;> simp [TriangleMatrixScan.atOffset, ih]

theorem bank_clear_index (matrix : List Bool) (s : State) (which : Bit) :
    Function.update (bank matrix s) (.inl .index) [] =
      bank matrix (TriangleCounterProgram.run matrix (.read which) s).1 := by
  funext j
  cases j with
  | inl j =>
    by_cases h : j = .index
    · subst j
      simp [bank, TriangleCounterProgram.run, TriangleCounterProgram.write]
    · change Function.update (bank matrix s) (Sum.inl .index) [] (Sum.inl j) =
        List.replicate (Function.update s.reg .index 0 j) true
      rw [Function.update_of_ne (fun he => h (Sum.inl.inj he)), Function.update_of_ne h]
      rfl
  | inr j =>
    rw [Function.update_of_ne Sum.inr_ne_inl]
    rfl

/-- Simulate one abstract read leaf, including its exact cost and flag update. -/
theorem leaf (p : Program Stack L Flags) (labels : Bool ↪ L) (ret next : L)
    (fallback : Flags) (which : Bit)
    (readCode : ∀ l, p (labels l) = code readPorts labels ret fallback l)
    (returnCode : p ret = dispatch (writeFlag which) next)
    (matrix : List Bool) (s : State) :
    let result := TriangleCounterProgram.run matrix (.read which) s
    (flip Option.bind (step p))^[result.2]
      (some (atLabel (labels false) (flags s, none) (bank matrix s))) =
      some (atLabel next (flags result.1, none) (bank matrix result.1)) := by
  have run := runOnBank readPorts (bank matrix s) labels ret next (flags s)
    fallback (writeFlag which) p readCode returnCode matrix (s.reg .index) (ready matrix s)
  have hb := bank_clear_index matrix s which
  change Function.update (bank matrix s) (readPorts.index TriangleBitReader.index) [] = _ at hb
  rw [TriangleBitReader.clock_eq, hb, ← atOffset_eq] at run
  exact run

end Leaf

end GraphIsoResearch.TriangleStructuralRead
