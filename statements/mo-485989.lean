import Mathlib

/-!
# Steenrod operations on degree two relations in the mod two cohomology of a pro-2 group

Source: https://mathoverflow.net/questions/485989
Credit: @Aryan-Poonacha

The question asks: Are the following conditions on $R$ equivalent?
We use the three numbered conditions, including the edited quotient in condition 3.
The suggested fourth condition on realization by a pro-2 group is left out.
There was no accepted answer on 2026-11-29 UTC. The counterexample to the
implication from 1 to 3 and its proof are this submission's own.

The total square sends each degree-one generator $x$ to $x+x^2 T$ by the
Cartan formula. Its coefficients give the squares, which generate the Steenrod algebra.
To express spanning in the quotient, we add its kernel back inside $R$.
-/

namespace OMA.S_mo_485989

open scoped Pointwise

abbrev P (n : ℕ) := MvPolynomial (Fin n) (ZMod 2)

noncomputable def linearForms (n : ℕ) : Submodule (ZMod 2) (P n) :=
  Submodule.span (ZMod 2) (Set.range MvPolynomial.X)

noncomputable def total {n : ℕ} : P n →+* Polynomial (P n) :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp MvPolynomial.C)
    (fun i => Polynomial.C (MvPolynomial.X i) + Polynomial.C (MvPolynomial.X i ^ 2) * Polynomial.X)

def closed {n : ℕ} (R : Submodule (ZMod 2) (P n)) (k : ℕ) : Prop :=
  ∀ p ∈ Ideal.span (R : Set (P n)), (total p).coeff k ∈ Ideal.span (R : Set (P n))

def generated {n : ℕ} (R : Submodule (ZMod 2) (P n)) : Prop :=
  let V : Set (P n) := linearForms n
  let W : Set (P n) := {w | w ∈ V ∧ w ^ 2 ∈ R}
  R = (R ⊓ Submodule.span (ZMod 2) (W * W)) ⊔ Submodule.span (ZMod 2) ((R : Set _) ∩ (V * V))

theorem main :
    ¬ (∀ (n : ℕ) (R : Submodule (ZMod 2) (P n)),
      R ≤ Submodule.span (ZMod 2) ((linearForms n : Set (P n)) * (linearForms n : Set (P n))) →
      ((closed R 1 ↔ ∀ k : ℕ, closed R k) ∧ (closed R 1 ↔ generated R))) := by
  sorry

end OMA.S_mo_485989
