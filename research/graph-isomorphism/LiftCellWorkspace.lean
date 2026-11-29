import LiftCellSchedule
import MachineSimulation

namespace GraphIsoResearch.LiftCellWorkspace

open GraphIsomorphismResearch.MachineSimulation
open Turing.TM2 LiftCellMachine LiftCellSchedule

/-- Local stacks are included as the left summand. Right-summand stacks hold
live row counters, input framing state, and the accumulated output. -/
def Alphabet {K E : Type} (A : K → Type) (B : E → Type) : K ⊕ E → Type
  | .inl k => A k
  | .inr e => B e

def pack {K E : Type} {A : K → Type} {B : E → Type}
    (localStacks : ∀ k, List (A k)) (saved : ∀ e, List (B e)) :
    ∀ k, List (Alphabet A B k)
  | .inl k => localStacks k
  | .inr e => saved e

/-- Compile a subroutine with a live return label. Its instructions never
touch the saved stacks. -/
def frame {K E L R S : Type} [DecidableEq K] [DecidableEq E] {A : K → Type}
    (B : E → Type) (saved : ∀ e, List (B e)) (ret : R) :
    Context A (Alphabet A B) L (L ⊕ R) S S where
  stack := Function.Embedding.inl
  symbol := fun _ => Equiv.refl _
  label := Function.Embedding.inl
  reg := id
  read := id
  write := fun _ s => s
  read_reg := fun _ => rfl
  write_reg := fun _ _ => rfl
  embedStacks := fun localStacks => pack localStacks saved
  lookup := by
    intro s k
    change s k = (s k).map id
    rw (config := {transparency := .default}) [List.map_id]
  update := by
    intro s k xs
    change pack (Function.update s k xs) saved = Function.update (pack s saved) (Sum.inl k) (xs.map id)
    rw (config := {transparency := .default}) [List.map_id]
    funext j
    cases j with
    | inl k' =>
      by_cases h : k' = k
      · subst k'; simp [Function.update, pack]; rfl
      · simp [Function.update, pack, h]; rfl
    | inr e => simp [Function.update, pack]; rfl
  finish := some (.inr ret)

/-- Caller data do not occur in the executable instructions. -/
theorem compile_independent {K E L R S : Type} [DecidableEq K] [DecidableEq E]
    {A : K → Type} {B : E → Type} (s t : ∀ e, List (B e)) (r : R) (q : Stmt A L S) :
    (frame B s r).compile q = (frame B t r).compile q := by
  induction q <;> simp_all [Context.compile, frame] <;> rfl

/-- Execute the row evaluator inside a larger finite controller. The embedded
halt jumps to the caller's return label with both layer buffers filled, and
the saved stacks retain their original contents for the next phase. -/
theorem call_row {E R : Type} [DecidableEq E] (B : E → Type)
    (saved : ∀ e, List (B e)) (ret : R)
    (caller : machine.Λ ⊕ R → Stmt (Alphabet machine.Γ B) (machine.Λ ⊕ R) machine.σ)
    (code : ∀ l, caller (.inl l) = (frame B (fun _ => []) ret).compile (machine.m l))
    (n u : ℕ) (row rest low high : List Bool)
    (width : 2 ≤ u → u < n+2 → row.length = n) :
    let c : Context machine.Γ (Alphabet machine.Γ B) machine.Λ (machine.Λ ⊕ R)
        machine.σ machine.σ := frame B saved ret
    (flip Option.bind (step caller))^[4*(n+1)+4]
      (some (c.cfg (scanning (schedule u (rowPlan n u))
        (if 2 ≤ u ∧ u < n+2 then row ++ rest else rest) low high))) =
      some (c.cfg (stopped rest
        ((LiftRowMachine.expand false (LiftMarkedRow.markedRow n u row)).reverse ++ low)
        ((LiftRowMachine.expand true (LiftMarkedRow.markedRow n u row)).reverse ++ high))) := by
  dsimp only
  let c : Context machine.Γ (Alphabet machine.Γ B) machine.Λ (machine.Λ ⊕ R)
        machine.σ machine.σ := frame B saved ret
  have hc (l) : caller (c.label l) = c.compile (machine.m l) :=
    (code l).trans (compile_independent _ _ _ _)
  exact iterate_some c.cfg (fun {_ _} h => c.simulate_step hc h) _
    (machine_row n u row rest low high width)

end GraphIsoResearch.LiftCellWorkspace
