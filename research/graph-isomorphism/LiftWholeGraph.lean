import LiftGraphCount
import LiftTableGen
import LiftFinishMatrix

namespace GraphIsoResearch.LiftWholeGraph

open Turing Turing.TM2 MachinePorts GraphIsomorphismResearch.MachineSimulation
open OMA.S_wpc_graph_isomorphism_in_p
open LiftVertexMachine (VertexType)
open LiftCellMachine (Instruction)
noncomputable section

inductive Key
  | source | digits | header | count | unaryTemp | layout | vLeft | vTemp | table | schedule | high | output
  deriving DecidableEq

instance : Fintype Key where
  elems := {.source, .digits, .header, .count, .unaryTemp, .layout, .vLeft, .vTemp,
    .table, .schedule, .high, .output}
  complete := by intro k; cases k <;> simp

def alph : Key → Type
  | .count | .unaryTemp => Unit
  | .layout | .vLeft | .vTemp => VertexType
  | .table => Option Instruction
  | .schedule => Instruction
  | _ => Bool

abbrev A := LiftGraphCount.machine
abbrev B := LiftVertexMachine.machine
abbrev C := LiftTableGen.machine
abbrev D := LiftFinishMatrix.machine

def portA : Ports A.Γ alph where
  index := ⟨fun k => match k with
    | .inl i => (![Key.source,.digits,.header] : Fin 3 → Key) i
    | .inr false => .count
    | .inr true => .unaryTemp, by change Function.Injective (α := (Fin 3 ⊕ Bool)) _; unfold Function.Injective; decide⟩
  symbol k := by
    change Fin 3 ⊕ Bool at k
    rcases k with i|b
    · exact Fin.cases (Equiv.refl _) (Fin.cases (Equiv.refl _) (Fin.cases (Equiv.refl _) (fun i => Fin.elim0 i))) i
    · cases b <;> exact Equiv.refl _

def portB : Ports B.Γ alph where
  index := ⟨(![Key.count,.unaryTemp,.layout] : Fin 3 → Key), by change Function.Injective (α := (Fin 3)) _; unfold Function.Injective; decide⟩
  symbol k := by exact Fin.cases (Equiv.refl _) (Fin.cases (Equiv.refl _) (Fin.cases (Equiv.refl _) (fun i => Fin.elim0 i))) k

def portC : Ports C.Γ alph where
  index := ⟨(![Key.layout,.vLeft,.vTemp,.table] : Fin 4 → Key), by change Function.Injective (α := (Fin 4)) _; unfold Function.Injective; decide⟩
  symbol k := by exact Fin.cases (Equiv.refl _) (Fin.cases (Equiv.refl _) (Fin.cases (Equiv.refl _) (Fin.cases (Equiv.refl _) (fun i => Fin.elim0 i)))) k

def portD : Ports D.Γ alph where
  index := ⟨fun k => match k with
    | none => .output
    | some none => .table
    | some (some (false,false)) => .schedule
    | some (some (false,true)) => .source
    | some (some (true,false)) => .header
    | some (some (true,true)) => .high, by change Function.Injective (α := (Option (Option (Bool × Bool)))) _; unfold Function.Injective; decide⟩
  symbol k := by
    change Option (Option (Bool × Bool)) at k
    rcases k with _|(_|⟨a,b⟩)
    · exact Equiv.refl _
    · exact Equiv.refl _
    · cases a <;> cases b <;> exact Equiv.refl _

abbrev Labels := A.Λ ⊕ B.Λ ⊕ C.Λ ⊕ D.Λ
abbrev Reg := A.σ × B.σ × C.σ × D.σ
abbrev Stores := ∀ k, List (alph k)
def empty : Stores := fun _ => []

abbrev lA : A.Λ ↪ Labels := Function.Embedding.inl
abbrev lB : B.Λ ↪ Labels := Function.Embedding.inl.trans Function.Embedding.inr
abbrev lC : C.Λ ↪ Labels := (Function.Embedding.inl.trans Function.Embedding.inr).trans Function.Embedding.inr
abbrev lD : D.Λ ↪ Labels := (Function.Embedding.inr.trans Function.Embedding.inr).trans Function.Embedding.inr

def rA (x : A.σ) : Reg := (x,B.initialState,C.initialState,D.initialState)
def rB (x : B.σ) : Reg := (A.initialState,x,C.initialState,D.initialState)
def rC (x : C.σ) : Reg := (A.initialState,B.initialState,x,D.initialState)
def rD (x : D.σ) : Reg := (A.initialState,B.initialState,C.initialState,x)

noncomputable def ca (s : Stores) := portA.context s lA (some (lB B.main)) rA
  Prod.fst (fun _ => rA) (fun _ => rfl) (fun _ _ => rfl)
noncomputable def cb (s : Stores) := portB.context s lB (some (lC C.main)) rB
  (fun r => r.2.1) (fun _ => rB) (fun _ => rfl) (fun _ _ => rfl)
noncomputable def cc (s : Stores) := portC.context s lC (some (lD D.main)) rC
  (fun r => r.2.2.1) (fun _ => rC) (fun _ => rfl) (fun _ _ => rfl)
noncomputable def cd (s : Stores) := portD.context s lD none rD
  (fun r => r.2.2.2) (fun _ => rD) (fun _ => rfl) (fun _ _ => rfl)

noncomputable def machine : FinTM2 where
  K := Key
  k₀ := .source
  k₁ := .output
  Γ := alph
  Λ := Labels
  main := lA A.main
  σ := Reg
  initialState := rA A.initialState
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  ΛFin := by
    letI := A.ΛFin; letI := B.ΛFin; letI := C.ΛFin; letI := D.ΛFin
    infer_instance
  σFin := by
    letI := A.σFin; letI := B.σFin; letI := C.σFin; letI := D.σFin
    infer_instance
  m := Sum.elim (fun l => (ca empty).compile (A.m l)) (Sum.elim
    (fun l => (cb empty).compile (B.m l)) (Sum.elim
    (fun l => (cc empty).compile (C.m l)) (fun l => (cd empty).compile (D.m l))))

noncomputable def baseSaved (g : FiniteGraph) : Stores
  | .source => adjBits g
  | .header => LiftGraphCount.headerOutput g
  | _ => []

noncomputable def layoutBank (g : FiniteGraph) (word : List VertexType) : Stores
  | .layout => word
  | k => baseSaved g k

noncomputable def tableBank (g : FiniteGraph) (tape : List (Option Instruction)) : Stores
  | .table => tape
  | k => baseSaved g k

end
end GraphIsoResearch.LiftWholeGraph
