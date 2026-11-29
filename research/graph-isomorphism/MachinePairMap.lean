import LiftCellWorkspace
import MachineComposition

/-! A pair driver uses two label copies of a given word transformer. Both
copies operate on the same local stacks. The caller's saved input and output
buffers remain live throughout each call. -/

namespace GraphIsoResearch.MachinePairMap

open Turing Turing.TM2 StateTransition
open GraphIsomorphismResearch.MachineSimulation
open GraphIsoResearch.LiftCellWorkspace (Alphabet pack)

variable {E R : Type} [DecidableEq E]

/-- Double the local labels so the two calls can return to different places. -/
abbrev Label (M : FinTM2) (R : Type) := (Bool × M.Λ) ⊕ R

/-- The second component is available to the caller between calls. -/
abbrev Reg (M : FinTM2) := M.σ × Option Bool

variable (M : FinTM2) (B : E → Type)

private def label (pass : Bool) : M.Λ ↪ Label M R where
  toFun l := .inl (pass, l)
  inj' := fun _ _ h => congrArg Prod.snd (Sum.inl.inj h)

/-- A call uses the left stack bank and leaves each right stack intact. -/
def context (saved : ∀ e, List (B e)) (pass : Bool) (ret : R) :
    Context M.Γ (Alphabet M.Γ B) M.Λ (Label M R) M.σ (Reg M) where
  stack := Function.Embedding.inl
  symbol := fun _ => Equiv.refl _
  label := label M pass
  reg := fun s => (s, none)
  read := Prod.fst
  write := fun _ s => (s, none)
  read_reg := fun _ => rfl
  write_reg := fun _ _ => rfl
  embedStacks := fun s => pack s saved
  lookup := (GraphIsoResearch.LiftCellWorkspace.frame (L := M.Λ) (S := M.σ) B saved ret).lookup
  update := (GraphIsoResearch.LiftCellWorkspace.frame (L := M.Λ) (S := M.σ) B saved ret).update
  finish := some (.inr ret)

theorem compile_independent (s t : ∀ e, List (B e)) (pass : Bool) (ret : R) (q : M.Stmt) :
    (context M B s pass ret).compile q = (context M B t pass ret).compile q := by
  induction q <;> simp_all [Context.compile, context] <;> rfl

/-- The caller supplies code only at its own control labels. Both executable
copies of the callee are independent of the saved stacks. -/
def program (ret : Bool → R) (caller : R → Stmt (Alphabet M.Γ B) (Label M R) (Reg M)) :
    Label M R → Stmt (Alphabet M.Γ B) (Label M R) (Reg M)
  | .inl (pass, l) => (context M B (fun _ => []) pass (ret pass)).compile (M.m l)
  | .inr l => caller l

/-- Enter a call with its input on the standard local input stack. -/
def entering (saved : ∀ e, List (B e)) (pass : Bool) (ret : R) (xs : List (M.Γ M.k₀)) :
    Cfg (Alphabet M.Γ B) (Label M R) (Reg M) :=
  (context M B saved pass ret).cfg (initList M xs)

/-- The callee halts, then control belongs to the caller at the return label. -/
def returned (saved : ∀ e, List (B e)) (pass : Bool) (ret : R) (ys : List (M.Γ M.k₁)) :
    Cfg (Alphabet M.Γ B) (Label M R) (Reg M) :=
  (context M B saved pass ret).cfg (haltList M ys)

@[simp] theorem entering_saved (saved : ∀ e, List (B e)) (pass : Bool) (ret : R)
    (xs : List (M.Γ M.k₀)) (e : E) :
    (entering M B saved pass ret xs).stk (.inr e) = saved e := rfl

@[simp] theorem returned_saved (saved : ∀ e, List (B e)) (pass : Bool) (ret : R)
    (ys : List (M.Γ M.k₁)) (e : E) :
    (returned M B saved pass ret ys).stk (.inr e) = saved e := rfl

/-- A callee run takes the same steps when embedded between live caller phases. -/
def call (ret : Bool → R) (caller : R → Stmt (Alphabet M.Γ B) (Label M R) (Reg M))
    (saved : ∀ e, List (B e)) (pass : Bool) {xs : List (M.Γ M.k₀)} {ys : List (M.Γ M.k₁)}
    {t : ℕ} (run : TM2OutputsInTime M xs (some ys) t) :
    EvalsToInTime (step (program M B ret caller)) (entering M B saved pass (ret pass) xs)
      (some (returned M B saved pass (ret pass) ys)) t :=
  let c := context M B saved pass (ret pass)
  c.simulate_eval (fun l => compile_independent M B _ _ pass (ret pass) (M.m l)) run

/-- Glue the two verified calls through a caller-side rearrangement. The caller
may change its saved stacks between calls, but the calls themselves do not. -/
def call_pair (ret : Bool → R) (caller : R → Stmt (Alphabet M.Γ B) (Label M R) (Reg M))
    (saved₁ saved₂ : ∀ e, List (B e))
    {xs₁ xs₂ : List (M.Γ M.k₀)} {ys₁ ys₂ : List (M.Γ M.k₁)} {t₁ tc t₂ : ℕ}
    (first : TM2OutputsInTime M xs₁ (some ys₁) t₁)
    (rearrange : EvalsToInTime (step (program M B ret caller))
      (returned M B saved₁ false (ret false) ys₁)
      (some (entering M B saved₂ true (ret true) xs₂)) tc)
    (second : TM2OutputsInTime M xs₂ (some ys₂) t₂) :
    EvalsToInTime (step (program M B ret caller)) (entering M B saved₁ false (ret false) xs₁)
      (some (returned M B saved₂ true (ret true) ys₂)) (t₂ + (tc + t₁)) :=
  EvalsToInTime.trans _ _ _ _ _ _
    (EvalsToInTime.trans _ _ _ _ _ _ (call M B ret caller saved₁ false first) rearrange)
    (call M B ret caller saved₂ true second)

end GraphIsoResearch.MachinePairMap
