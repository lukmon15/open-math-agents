import TriangleBitReader
import MachinePorts

/-! Install a random-access read in a larger controller. -/

namespace GraphIsoResearch.TriangleReadPort

open Turing TM2 MachinePorts GraphIsomorphismResearch.MachineSimulation

variable {J P S : Type} [DecidableEq J] {A : J → Type}

abbrev Reg (S : Type) := S × TriangleBitReader.Reg

def idle (state : S) : Reg S := (state, none, none)

/-- The caller chooses stack ports and reserves two labels for the reader.
The halt of the private reader enters the caller's dispatch label. -/
noncomputable def context (ports : Ports TriangleBitReader.Alphabet A)
    (saved : ∀ j, List (A j)) (labels : Bool ↪ P) (ret : P) (state : S) :
    Context TriangleBitReader.Alphabet A Bool P TriangleBitReader.Reg (Reg S) :=
  ports.context saved labels (some ret)
    (fun reader => (state, reader)) Prod.snd (fun live reader => (live.1, reader))
    (fun _ => rfl) (fun _ _ => rfl)

private theorem compile_independent (ports : Ports TriangleBitReader.Alphabet A)
    (saved alternate : ∀ j, List (A j)) (labels : Bool ↪ P) (ret : P)
    (state other : S) (q : Stmt TriangleBitReader.Alphabet Bool TriangleBitReader.Reg) :
    (context ports saved labels ret state).compile q =
      (context ports alternate labels ret other).compile q := by
  induction q <;> simp only [Context.compile, *] <;> rfl

/-- Code for the reserved advance and rewind labels. -/
noncomputable def code (ports : Ports TriangleBitReader.Alphabet A)
    (labels : Bool ↪ P) (ret : P) (fallback : S) (label : Bool) :
    Stmt A P (Reg S) :=
  (context ports (fun _ => []) labels ret fallback).compile (TriangleBitReader.instruction label)

/-- Branch on the bit, optionally update caller state, and reset temporary
reader state. Missing bits count as false. -/
def dispatchWrite (write : S → Bool → S) (yes no : P) : Stmt A P (Reg S) :=
  .branch (fun reg => reg.2.2.getD false)
    (.load (fun reg => idle (write reg.1 true)) (.goto (fun _ => yes)))
    (.load (fun reg => idle (write reg.1 false)) (.goto (fun _ => no)))

def dispatch (yes no : P) : Stmt A P (Reg S) :=
  dispatchWrite (fun state _ => state) yes no

/-- Install the input tape and unary index with an empty reverse stack. -/
noncomputable def entering (ports : Ports TriangleBitReader.Alphabet A)
    (saved : ∀ j, List (A j)) (labels : Bool ↪ P) (ret : P) (state : S)
    (bits : List Bool) (k : ℕ) : Cfg A P (Reg S) :=
  (context ports saved labels ret state).cfg
    (TriangleBitReader.cfg (some false) bits [] (List.replicate k true) (none, none))

/-- Read leaves the tape intact and consumes the index. All off-port stacks
are retained, and the caller register and reader's idle state are restored. -/
noncomputable def returned (ports : Ports TriangleBitReader.Alphabet A)
    (saved : ∀ j, List (A j)) (label : P) (state : S) (bits : List Bool) :
    Cfg A P (Reg S) where
  l := some label
  var := idle state
  stk := ports.install (TriangleBitReader.cfg none bits [] [] (none, none)).stk saved

theorem runWrite (ports : Ports TriangleBitReader.Alphabet A) (saved : ∀ j, List (A j))
    (labels : Bool ↪ P) (ret yes no : P) (state fallback : S)
    (write : S → Bool → S) (program : P → Stmt A P (Reg S))
    (readCode : ∀ l, program (labels l) = code ports labels ret fallback l)
    (retCode : program ret = dispatchWrite write yes no)
    (bits : List Bool) (k : ℕ) :
    (flip Option.bind (step program))^[TriangleBitReader.clock k bits + 1]
      (some (entering ports saved labels ret state bits k)) =
      some (returned ports saved (if bits[k]?.getD false then yes else no)
        (write state (bits[k]?.getD false)) bits) := by
  let ctx := context ports saved labels ret state
  have compiled (l : Bool) :
      program (ctx.label l) = ctx.compile (TriangleBitReader.machine.m l) :=
    (readCode l).trans (compile_independent ports (fun _ => []) saved labels ret fallback state
      (TriangleBitReader.instruction l))
  have h := iterate_some ctx.cfg (g := step program)
    (fun {_ _} hs => ctx.simulate_step compiled hs) _
    (TriangleBitReader.run k bits (none, none))
  change (flip Option.bind (step program))^[TriangleBitReader.clock k bits]
    (some (entering ports saved labels ret state bits k)) =
      some (ctx.cfg (TriangleBitReader.cfg none bits [] [] (none, bits[k]?))) at h
  rw [Function.iterate_succ_apply', h]
  change step program (ctx.cfg (TriangleBitReader.cfg none bits [] [] (none, bits[k]?))) = _
  have retStep : step program (ctx.cfg (TriangleBitReader.cfg none bits [] [] (none, bits[k]?))) =
      some (stepAux (dispatchWrite write yes no) (state, none, bits[k]?)
        (ports.install (TriangleBitReader.cfg none bits [] [] (none, none)).stk saved)) := by
    change some (stepAux (program ret) (state, none, bits[k]?) _) = _
    rw [retCode]
    rfl
  rw [retStep]
  cases hbit : bits[k]?.getD false <;> simp only [dispatchWrite, stepAux, hbit, Bool.false_eq_true,
    ↓reduceIte, Bool.cond_false, Bool.cond_true] <;> rfl

theorem run (ports : Ports TriangleBitReader.Alphabet A) (saved : ∀ j, List (A j))
    (labels : Bool ↪ P) (ret yes no : P) (state fallback : S)
    (program : P → Stmt A P (Reg S))
    (readCode : ∀ l, program (labels l) = code ports labels ret fallback l)
    (retCode : program ret = dispatch yes no) (bits : List Bool) (k : ℕ) :
    (flip Option.bind (step program))^[TriangleBitReader.clock k bits + 1]
      (some (entering ports saved labels ret state bits k)) =
      some (returned ports saved (if bits[k]?.getD false then yes else no) state bits) :=
  runWrite ports saved labels ret yes no state fallback (fun v _ => v)
    program readCode retCode bits k

/-- The caller's existing physical bank already holds the specified tape and
index and has an empty scratch stack. -/
def Ready (ports : Ports TriangleBitReader.Alphabet A) (bank : ∀ j, List (A j))
    (bits : List Bool) (k : ℕ) : Prop :=
  ∀ j, ((TriangleBitReader.cfg (some false) bits [] (List.replicate k true) (none, none)).stk j).map
    (ports.symbol j) = bank (ports.index j)

omit [DecidableEq J] in
private theorem installed_input (ports : Ports TriangleBitReader.Alphabet A)
    (bank : ∀ j, List (A j)) (bits : List Bool) (k : ℕ)
    (ready : Ready ports bank bits k) :
    ports.install (TriangleBitReader.cfg (some false) bits [] (List.replicate k true)
      (none, none)).stk bank = bank :=
  ports.install_eq _ _ _ ready (fun _ _ => rfl)

private theorem installed_output (ports : Ports TriangleBitReader.Alphabet A)
    (bank : ∀ j, List (A j)) (bits : List Bool) (k : ℕ)
    (ready : Ready ports bank bits k) :
    ports.install (TriangleBitReader.cfg none bits [] [] (none, none)).stk bank =
      Function.update bank (ports.index TriangleBitReader.index) [] := by
  let input : ∀ j : TriangleBitReader.Key, List (TriangleBitReader.Alphabet j) :=
    (TriangleBitReader.cfg (some false) bits [] (List.replicate k true) (none, none)).stk
  have eq : (TriangleBitReader.cfg none bits [] [] (none, none)).stk =
      Function.update input TriangleBitReader.index [] := by
    funext j
    cases j with
    | none => rfl
    | some j => cases j <;> rfl
  rw (config := {transparency := .default})
    [eq, ports.install_update, installed_input ports bank bits k ready]
  rfl

/-- The read-and-branch starts on the caller bank itself and changes only the
physical index stack. The last transition resets the reader's register. -/
theorem runOnBankWrite (ports : Ports TriangleBitReader.Alphabet A)
    (bank : ∀ j, List (A j)) (labels : Bool ↪ P) (ret yes no : P)
    (state fallback : S) (write : S → Bool → S) (program : P → Stmt A P (Reg S))
    (readCode : ∀ l, program (labels l) = code ports labels ret fallback l)
    (retCode : program ret = dispatchWrite write yes no) (bits : List Bool) (k : ℕ)
    (ready : Ready ports bank bits k) :
    (flip Option.bind (step program))^[TriangleBitReader.clock k bits + 1]
      (some ⟨some (labels false), idle state, bank⟩) =
      some ⟨some (if bits[k]?.getD false then yes else no), idle (write state (bits[k]?.getD false)),
        Function.update bank (ports.index TriangleBitReader.index) []⟩ := by
  have hi : entering ports bank labels ret state bits k = ⟨some (labels false), idle state, bank⟩ :=
    congrArg (fun stores => Cfg.mk (some (labels false)) (idle state) stores)
      (installed_input ports bank bits k ready)
  have ho (label : P) : returned ports bank label (write state (bits[k]?.getD false)) bits =
      ⟨some label, idle (write state (bits[k]?.getD false)), Function.update bank (ports.index TriangleBitReader.index) []⟩ :=
    congrArg (fun stores => Cfg.mk (some label) (idle (write state (bits[k]?.getD false))) stores)
      (installed_output ports bank bits k ready)
  rw [← hi, runWrite ports bank labels ret yes no state fallback write program readCode retCode, ho]

theorem runOnBank (ports : Ports TriangleBitReader.Alphabet A)
    (bank : ∀ j, List (A j)) (labels : Bool ↪ P) (ret yes no : P)
    (state fallback : S) (program : P → Stmt A P (Reg S))
    (readCode : ∀ l, program (labels l) = code ports labels ret fallback l)
    (retCode : program ret = dispatch yes no) (bits : List Bool) (k : ℕ)
    (ready : Ready ports bank bits k) :
    (flip Option.bind (step program))^[TriangleBitReader.clock k bits + 1]
      (some ⟨some (labels false), idle state, bank⟩) =
      some ⟨some (if bits[k]?.getD false then yes else no), idle state,
        Function.update bank (ports.index TriangleBitReader.index) []⟩ :=
  runOnBankWrite ports bank labels ret yes no state fallback (fun v _ => v)
    program readCode retCode bits k ready

theorem clock_bound (k : ℕ) (bits : List Bool) :
    TriangleBitReader.clock k bits + 1 ≤ k + bits.length + 3 := by
  exact Nat.add_le_add_right (TriangleBitReader.clock_bound k bits) 1

end GraphIsoResearch.TriangleReadPort
