import Mathlib

/-!
# What's the proof of inconsistency of this almost naive infinite construction schema?

Source: https://mathoverflow.net/questions/492009
Credit: @Aryan-Poonacha

Question: My guess is that ‘Extensionality+ Pure Finite Construction + Infinite Construction’ is inconsistent?
Answer: no. The follow-up asks for a proof of the proposed inconsistency.
Consistency means existence of a nonempty first-order membership structure. The order
conditions are universally closed. Bound variables are separate from formula parameters.
The first two parameter slots in the finite schema denote y and x. For the infinite
schema the unary predicate is parameter-free and the ordering formula can have parameters.
An unused slot can always be made syntactically free by adjoining a reflexive equality.
On 2026-11-29 UTC the source had no answers or comments. The answer and argument
are this submission's own.
-/

namespace OMA.S_mo_492009

inductive MemRel : ℕ → Type
  | mem : MemRel 2

def lang : FirstOrder.Language where
  Functions := fun _ => Empty
  Relations := MemRel

def membershipStructure {M : Type} (E : M → M → Prop) : lang.Structure M where
  funMap := fun {_} f => nomatch f
  RelMap := fun {_} r => by
    cases r with
    | mem => exact fun t => E (t 0) (t 1)

def atLevel {M : Type} (E : M → M → Prop) : ℕ → M → Prop
  | 0, x => ∀ y, ¬ E y x
  | n + 1, x => ∃ z, atLevel E n z ∧ (∀ y, E y x ↔ ∀ t, E t y → E t z)

def args {M : Type} (a b : M) (v : ℕ → M) : ℕ → M
  | 0 => a
  | 1 => b
  | n + 2 => v n

def ModelsConstruction {M : Type} (E : M → M → Prop) : Prop :=
  letI : lang.Structure M := membershipStructure E
  (∀ x y, (∀ z, E z x ↔ E z y) → x = y) ∧
  (∀ (n : ℕ) (φ : lang.Formula ℕ) (v : ℕ → M),
    ∃ x s, atLevel E n x ∧
      (∀ y, E y s ↔ E y x ∧ φ.Realize (args y x v))) ∧
  (∀ (φ : lang.Formula (Fin 1)) (ψ : lang.Formula ℕ) (v : ℕ → M),
    let P : M → Prop := fun y => φ.Realize (fun _ => y)
    let R : M → M → Prop := fun a b => ψ.Realize (args a b v)
    (∀ a, ¬ R a a) →
    (∀ a b c, R a b → R b c → R a c) →
    (∀ a, P a → ∃ b, P b ∧ R a b) →
    ∃ x, ∀ y, E y x ↔ P y ∧ y ≠ x)

def Inconsistent : Prop :=
  ¬ ∃ (M : Type) (E : M → M → Prop), Nonempty M ∧ ModelsConstruction E

theorem main : ¬ Inconsistent := by
  sorry

end OMA.S_mo_492009
