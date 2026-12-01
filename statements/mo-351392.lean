import Mathlib.NumberTheory.LocalField.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Orbit representatives for the action of the maximal compact subgroup
Source: https://mathoverflow.net/questions/351392

For every non-Archimedean local field \(F\) with ring of integers \(O\), this
gives one representative of each \(GL_2(O)\)-conjugacy orbit in \(GL_2(F)\).
A representative is either scalar or of the form
\(b \left(a I_2 + \begin{pmatrix}0&-d\\1&t\end{pmatrix}\right)\), where \(b\)
is fixed once for each nonzero valuation, \(a\) is fixed once for each
additive coset in \(F/O\), and \(t,d\) range over \(O\). In both families
the determinant must be nonzero. For the scales one may take the
integer powers of a uniformizer.

The conjugacy relation uses the intertwining equation \(AP=PB\) with
\(P\) invertible over \(O\). This is \(A=PBP^{-1}\) over \(F\).
-/

namespace OMA.S_mo_351392

open ValuativeRel

universe u

variable {F : Type u} [Field F] [ValuativeRel F]

noncomputable abbrev Integers (F : Type u) [Field F] [ValuativeRel F] :=
  (valuation F).valuationSubring

noncomputable abbrev ScalarCoset (F : Type u) [Field F] [ValuativeRel F] :=
  F ⧸ (Integers F).toSubring.toAddSubgroup

noncomputable def scale (γ : (ValueGroupWithZero F)ˣ) : F :=
  Classical.choose (valuation_surjective (γ : ValueGroupWithZero F))

def companion {R : Type*} [Ring R] (t d : R) : Matrix (Fin 2) (Fin 2) R :=
  !![0, -d; 1, t]

noncomputable def normalForm (γ : (ValueGroupWithZero F)ˣ) (q : ScalarCoset F)
    (t d : Integers F) : Matrix (Fin 2) (Fin 2) F :=
  scale γ • (q.out • 1 + companion (t : F) (d : F))

def IsRepresentative (B : Matrix (Fin 2) (Fin 2) F) : Prop :=
  (∃ a : F, B = a • 1) ∨
    ∃ (γ : (ValueGroupWithZero F)ˣ) (q : ScalarCoset F) (t d : Integers F),
      B = normalForm γ q t d

def IntegralConjugate (A B : Matrix (Fin 2) (Fin 2) F) : Prop :=
  ∃ P : Matrix.GeneralLinearGroup (Fin 2) (Integers F),
    let P_F := (P : Matrix (Fin 2) (Fin 2) (Integers F)).map (Integers F).toSubring.subtype
    A * P_F = P_F * B

theorem main :
    ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
      [IsNonarchimedeanLocalField F] (A : Matrix (Fin 2) (Fin 2) F),
      A.det ≠ 0 →
      ∃! B : Matrix (Fin 2) (Fin 2) F,
        B.det ≠ 0 ∧ IsRepresentative B ∧ IntegralConjugate A B :=
  by sorry

end OMA.S_mo_351392
