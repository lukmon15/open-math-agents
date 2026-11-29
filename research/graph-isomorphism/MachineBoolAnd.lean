import MachineComposition
import MachinePorts
import LiftCellWorkspace
import Mathlib.Computability.TuringMachine.Computable

/-! A one-step conjunction continuation for two results on a shared input. -/

namespace GraphIsoResearch.MachineBoolAnd

open Turing Turing.TM2 Polynomial
open Computability (encodeBool)

/-- The first test's result occupies the head of the two-bit word. -/
def encodeResults (p : Bool × Bool) : List Bool := [p.1, p.2]

def conjunction (p : Bool × Bool) : Bool := p.1 && p.2

/-- Read both test results and leave their conjunction in one transition. -/
def machine : FinTM2 where
  K := Bool
  k₀ := false
  k₁ := true
  Γ := fun _ => Bool
  Λ := Unit
  main := ()
  σ := Bool
  initialState := false
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := fun _ =>
    .pop false (fun _ b => b.getD false)
      (.pop false (fun a b => a && b.getD false)
        (.push true id (.load (fun _ => false) .halt)))

theorem step (a b : Bool) :
    machine.step (initList machine [a, b]) = some (haltList machine [a && b]) := by
  have ext {x y : machine.Cfg} (hl : x.l = y.l) (hv : x.var = y.var)
      (hs : x.stk = y.stk) : x = y := by
    cases x; cases y; congr
  apply congrArg some
  apply ext
  · rfl
  · rfl
  · funext k
    cases k <;> rfl

noncomputable def compute :
    TM2ComputableInPolyTime encodeResults encodeBool conjunction where
  tm := machine
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := 1
  outputsFun p := by
    refine ⟨⟨1, ?_⟩, by simp⟩
    change machine.step (initList machine [p.1, p.2]) =
      some (haltList machine [p.1 && p.2])
    exact step p.1 p.2

/-- A retained-input caller that returns the two test bits supplies the only
additional machine needed to take conjunction. -/
noncomputable def ofGather {X A : Type} {encode : X → List A} {P a : X → Bool}
    (gather : TM2ComputableInPolyTime encode encodeResults (fun x => (P x, a x))) :
    TM2ComputableInPolyTime encode encodeBool (fun x => P x && a x) :=
  MachineComposition.compose gather compute

section TwoCalls

open MachinePorts GraphIsomorphismResearch.MachineSimulation StateTransition Turing.MachineStacks

variable (M N : FinTM2) (A : Type)

abbrev Index := M.K ⊕ (N.K ⊕ Fin 3)

def Alphabet : Index M N → Type
  | .inl k => M.Γ k
  | .inr (.inl k) => N.Γ k
  | .inr (.inr k) => if k.val = 0 then A else Bool

abbrev Label (C : Type) := M.Λ ⊕ (N.Λ ⊕ (Bool ⊕ C))
abbrev Reg := (M.σ × N.σ) × Option Bool

def banks (xs : ∀ k, List (M.Γ k)) (ys : ∀ k, List (N.Γ k))
    (raw : List A) (scratch out : List Bool) : ∀ k, List (Alphabet M N A k)
  | .inl k => xs k
  | .inr (.inl k) => ys k
  | .inr (.inr k) => if h : k.val = 0 then by simpa [Alphabet, h] using raw
    else by simpa [Alphabet, h] using (if k.val = 1 then scratch else out)

private def leftPorts : Ports M.Γ (Alphabet M N A) where
  index := Function.Embedding.inl
  symbol := fun _ => Equiv.refl _

private def rightPorts : Ports N.Γ (Alphabet M N A) where
  index := Function.Embedding.inl.trans Function.Embedding.inr
  symbol := fun _ => Equiv.refl _

variable {C : Type}

abbrev Code := C → Stmt (Alphabet M N A) (Label M N C) (Reg M N)

private def leftLabel : M.Λ ↪ Label M N C := Function.Embedding.inl

private def rightLabel : N.Λ ↪ Label M N C :=
  Function.Embedding.inl.trans Function.Embedding.inr

def joint (afterRight : Bool) : Label M N C := .inr (.inr (.inl afterRight))

def reg (m : M.σ) (n : N.σ) : Reg M N := ((m, n), none)

noncomputable def leftContext (bank : ∀ k, List (Alphabet M N A k)) :
    Context M.Γ (Alphabet M N A) M.Λ (Label M N C) M.σ (Reg M N) :=
  (leftPorts M N A).context bank (leftLabel M N) (some (joint M N false))
    (fun m => reg M N m N.initialState) (fun v => v.1.1)
    (fun _ m => reg M N m N.initialState) (fun _ => rfl) (fun _ _ => rfl)

noncomputable def rightContext (bank : ∀ k, List (Alphabet M N A k)) :
    Context N.Γ (Alphabet M N A) N.Λ (Label M N C) N.σ (Reg M N) :=
  (rightPorts M N A).context bank (rightLabel M N) (some (joint M N true))
    (fun n => reg M N M.initialState n) (fun v => v.1.2)
    (fun _ n => reg M N M.initialState n) (fun _ => rfl) (fun _ _ => rfl)

noncomputable def program (mOut : M.Γ M.k₁ → Bool) (nOut : N.Γ N.k₁ → Bool)
    (copyCode : Code M N A (C := C)) :
    Label M N C → Stmt (Alphabet M N A) (Label M N C) (Reg M N)
  | .inl m => (leftContext M N A (fun _ => [])).compile (M.m m)
  | .inr (.inl n) => (rightContext M N A (fun _ => [])).compile (N.m n)
  | .inr (.inr (.inl false)) =>
      .load (fun _ => reg M N M.initialState N.initialState)
        (.goto (fun _ => .inr (.inl N.main)))
  | .inr (.inr (.inl true)) =>
      .pop (.inl M.k₁) (fun v a => (v.1, a.map mOut))
        (.pop (.inr (.inl N.k₁)) (fun v b => (v.1, some (v.2.getD false && (b.map nOut).getD false)))
          (.push (.inr (.inr 2)) (fun v => v.2.getD false)
            (.load (fun _ => reg M N M.initialState N.initialState) .halt)))
  | .inr (.inr (.inr c)) => copyCode c

private theorem left_install (xs : ∀ k, List (M.Γ k)) (ys : ∀ k, List (N.Γ k))
    (raw : List A) (scratch out : List Bool) :
    (leftPorts M N A).install xs (banks M N A (fun _ => []) ys raw scratch out) =
      banks M N A xs ys raw scratch out := by
  apply (leftPorts M N A).install_eq
  · intro k
    change (xs k).map id = xs k
    exact List.map_id _
  · intro j hj
    cases j with
    | inl k => exact (hj ⟨k, rfl⟩).elim
    | inr j => cases j <;> rfl

private theorem right_install (xs : ∀ k, List (M.Γ k)) (ys : ∀ k, List (N.Γ k))
    (raw : List A) (scratch out : List Bool) :
    (rightPorts M N A).install ys (banks M N A xs (fun _ => []) raw scratch out) =
      banks M N A xs ys raw scratch out := by
  apply (rightPorts M N A).install_eq
  · intro k
    change (ys k).map id = ys k
    exact List.map_id _
  · intro j hj
    cases j with
    | inl k => rfl
    | inr j =>
      cases j with
      | inl k => exact (hj ⟨k, rfl⟩).elim
      | inr k => rfl

def atBank (label : Option (Label M N C)) (bank : ∀ k, List (Alphabet M N A k)) :
    Cfg (Alphabet M N A) (Label M N C) (Reg M N) where
  l := label
  var := reg M N M.initialState N.initialState
  stk := bank

private theorem cfg_ext {x y : Cfg (Alphabet M N A) (Label M N C) (Reg M N)}
    (hl : x.l = y.l) (hv : x.var = y.var) (hs : x.stk = y.stk) : x = y := by
  cases x; cases y; congr

noncomputable def calls (mOut : M.Γ M.k₁ ≃ Bool) (nOut : N.Γ N.k₁ ≃ Bool)
    (copyCode : Code M N A (C := C))
    {xs : List (M.Γ M.k₀)} {ys : List (N.Γ N.k₀)} {a b : Bool} {t u : ℕ}
    (hx : TM2OutputsInTime M xs (some [mOut.symm a]) t)
    (hy : TM2OutputsInTime N ys (some [nOut.symm b]) u) :
    EvalsToInTime (TM2.step (program M N A mOut nOut copyCode))
      (atBank M N A (some (.inl M.main)) (banks M N A (initList M xs).stk (initList N ys).stk [] [] []))
      (some (atBank M N A none (banks M N A (fun _ => []) (fun _ => []) [] [] [a && b])))
      (1 + (u + (1 + t))) := by
  let Prog := program M N A mOut nOut copyCode
  let savedL := banks M N A (fun _ => []) (initList N ys).stk [] [] []
  let savedR := banks M N A (haltList M [mOut.symm a]).stk (fun _ => []) [] [] []
  let L := leftContext M N A (C := C) savedL
  let R := rightContext M N A (C := C) savedR
  have runL := L.simulate_eval (M' := Prog) (M := M.m)
    (fun l => (leftPorts M N A).compile_saved _ _ _ _ _ _ _ _ _ (M.m l)) hx
  have runR := R.simulate_eval (M' := Prog) (M := N.m)
    (fun l => (rightPorts M N A).compile_saved _ _ _ _ _ _ _ _ _ (N.m l)) hy
  let afterM := banks M N A (haltList M [mOut.symm a]).stk (initList N ys).stk [] [] []
  let afterN := banks M N A (haltList M [mOut.symm a]).stk (haltList N [nOut.symm b]).stk [] [] []
  have eL₁ : L.cfg (initList M xs) =
      atBank M N A (some (.inl M.main)) (banks M N A (initList M xs).stk (initList N ys).stk [] [] []) :=
    cfg_ext M N A rfl rfl (left_install M N A _ _ _ _ _)
  have eL₂ : L.cfg (haltList M [mOut.symm a]) = atBank M N A (some (joint M N false)) afterM :=
    cfg_ext M N A rfl rfl (left_install M N A _ _ _ _ _)
  have eR₁ : R.cfg (initList N ys) = atBank M N A (some (.inr (.inl N.main))) afterM :=
    cfg_ext M N A rfl rfl (right_install M N A _ _ _ _ _)
  have eR₂ : R.cfg (haltList N [nOut.symm b]) = atBank M N A (some (joint M N true)) afterN :=
    cfg_ext M N A rfl rfl (right_install M N A _ _ _ _ _)
  rw [eL₁,eL₂] at runL
  rw [eR₁,eR₂] at runR
  have mid : TM2.step Prog (atBank M N A (some (joint M N false)) afterM) =
      some (atBank M N A (some (.inr (.inl N.main))) afterM) := rfl
  have finish : TM2.step Prog (atBank M N A (some (joint M N true)) afterN) =
      some (atBank M N A none (banks M N A (fun _ => []) (fun _ => []) [] [] [a && b])) := by
    simp only [Prog, atBank, joint, TM2.step, program, TM2.stepAux]
    apply congrArg some
    apply cfg_ext M N A
    · rfl
    · rfl
    · funext k
      unfold afterN
      rw [haltList_stacks, haltList_stacks]
      cases k with
      | inl k =>
        by_cases h : k = M.k₁
        · subst k
          (simp [banks]; rfl)
        · (simp [banks, h]; rfl)
      | inr j =>
        cases j with
        | inl k =>
          by_cases h : k = N.k₁
          · subst k
            (simp [banks]; rfl)
          · (simp [banks, h]; rfl)
        | inr k =>
          fin_cases k <;> simp [banks]
          change [mOut (mOut.symm a) && nOut (nOut.symm b)] = [a && b]
          rw [mOut.apply_symm_apply, nOut.apply_symm_apply]
  exact EvalsToInTime.trans _ _ _ _ _ _
    (EvalsToInTime.trans _ _ _ _ _ _
      (EvalsToInTime.trans _ _ _ _ _ _ runL ⟨⟨1, mid⟩, le_rfl⟩) runR)
    ⟨⟨1, finish⟩, le_rfl⟩

noncomputable def combined [Fintype A] [Fintype C] (start : C)
    (mOut : M.Γ M.k₁ ≃ Bool) (nOut : N.Γ N.k₁ ≃ Bool)
    (copyCode : Code M N A (C := C)) : FinTM2 where
  K := Index M N
  kFin := by
    letI := M.kFin
    letI := N.kFin
    infer_instance
  k₀ := .inr (.inr 0)
  k₁ := .inr (.inr 2)
  Γ := Alphabet M N A
  Λ := Label M N C
  main := .inr (.inr (.inr start))
  ΛFin := by
    letI := M.ΛFin
    letI := N.ΛFin
    infer_instance
  σ := Reg M N
  initialState := reg M N M.initialState N.initialState
  σFin := by
    letI := M.σFin
    letI := N.σFin
    infer_instance
  Γk₀Fin := inferInstanceAs (Fintype A)
  m := program M N A mOut nOut copyCode

private theorem combined_init [Fintype A] [Fintype C] (start : C)
    (mOut : M.Γ M.k₁ ≃ Bool) (nOut : N.Γ N.k₁ ≃ Bool)
    (copyCode : Code M N A (C := C)) (xs : List A) :
    initList (combined M N A start mOut nOut copyCode) xs =
    atBank M N A (some (.inr (.inr (.inr start))))
      (banks M N A (fun _ => []) (fun _ => []) xs [] []) := by
  apply cfg_ext M N A
  · rfl
  · rfl
  · rw (config := {transparency := .default}) [initList_stacks]
    funext k
    rcases k with k | k
    · (simp [combined, atBank, banks, only]; rfl)
    rcases k with k | k
    · (simp [combined, atBank, banks, only]; rfl)
    fin_cases k <;> (simp [combined, atBank, banks, only]; rfl)

private theorem combined_halt [Fintype A] [Fintype C] (start : C)
    (mOut : M.Γ M.k₁ ≃ Bool) (nOut : N.Γ N.k₁ ≃ Bool)
    (copyCode : Code M N A (C := C)) (ys : List Bool) :
    haltList (combined M N A start mOut nOut copyCode) ys =
    atBank M N A none (banks M N A (fun _ => []) (fun _ => []) [] [] ys) := by
  apply cfg_ext M N A
  · rfl
  · rfl
  · rw (config := {transparency := .default}) [haltList_stacks]
    funext k
    rcases k with k | k
    · (simp [combined, atBank, banks, only]; rfl)
    rcases k with k | k
    · (simp [combined, atBank, banks, only]; rfl)
    fin_cases k <;> (simp [combined, atBank, banks, only]; rfl)

end TwoCalls

open StateTransition

/-- The precise entry contract for a copy loop feeding two independently
compiled tests. The tests themselves need no assumptions about their ports. -/
noncomputable def withCopy {X A C : Type} [Fintype A] [Fintype C]
    {encode : X → List A} {P a : X → Bool}
    (m : TM2ComputableInPolyTime encode encodeBool P)
    (n : TM2ComputableInPolyTime encode encodeBool a) (start : C)
    (copyCode : Code m.tm n.tm A (C := C)) (copyTime : Polynomial ℕ)
    (copy : ∀ xs : List A,
      EvalsToInTime (TM2.step (program m.tm n.tm A m.outputAlphabet n.outputAlphabet copyCode))
        (atBank m.tm n.tm A (some (.inr (.inr (.inr start))))
          (banks m.tm n.tm A (fun _ => []) (fun _ => []) xs [] []))
        (some (atBank m.tm n.tm A (some (.inl m.tm.main))
          (banks m.tm n.tm A
            (initList m.tm (xs.map m.inputAlphabet.symm)).stk
            (initList n.tm (xs.map n.inputAlphabet.symm)).stk [] [] [])))
        (copyTime.eval xs.length)) :
    TM2ComputableInPolyTime encode encodeBool (fun x => P x && a x) where
  tm := combined m.tm n.tm A start m.outputAlphabet n.outputAlphabet copyCode
  inputAlphabet := Equiv.refl A
  outputAlphabet := Equiv.refl Bool
  time := (1 + (n.time + (1 + m.time))) + copyTime
  outputsFun x := by
    have hfirst := m.outputsFun x
    have hsecond := n.outputsFun x
    have joined := calls m.tm n.tm A m.outputAlphabet n.outputAlphabet copyCode hfirst hsecond
    have h := EvalsToInTime.trans _ _ _ _ _ _ (copy (encode x)) joined
    rw (config := {transparency := .default})
      [← combined_init m.tm n.tm A start m.outputAlphabet n.outputAlphabet copyCode,
       ← combined_halt m.tm n.tm A start m.outputAlphabet n.outputAlphabet copyCode] at h
    change TM2OutputsInTime (combined m.tm n.tm A start m.outputAlphabet n.outputAlphabet copyCode)
      ((encode x).map id) (some [(P x && a x)]) _
    rw (config := {transparency := .default}) [List.map_id]
    simp only [TM2OutputsInTime, Polynomial.eval_add, Polynomial.eval_one]
    exact h


end GraphIsoResearch.MachineBoolAnd
