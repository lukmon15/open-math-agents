import ExteriorInflation
import SparseExteriorPadding
import Mathlib.Algebra.BigOperators.Fin

namespace GraphIsoResearch.ExtremalNumbering

open ExteriorInflation SparseExteriorPadding

/-- Number the option tag first, then the existing ordered domain. -/
def optionNumbering {V : Type*} {m : ℕ} (e : Fin m ≃ V) :
    Fin (m+1) ≃ Option V :=
  (finSuccEquiv m).trans e.optionCongr

abbrev ExteriorVertex (n t : ℕ) :=
  Option (Option (Option (Option (Fin n)))) ⊕ (Fin t × Bool)

/-- Four option tags followed by matching endpoints in pair order. -/
def baseNumbering (n t : ℕ) : Fin (n+4+2*t) ≃ ExteriorVertex n t :=
  (finCongr (by omega)).trans <|
    finSumFinEquiv.symm.trans <|
      Equiv.sumCongr
        (optionNumbering (optionNumbering (optionNumbering (optionNumbering (Equiv.refl (Fin n))))))
        (finProdFinEquiv.symm.trans ((Equiv.refl (Fin t)).prodCongr finTwoEquiv))

section Generic

variable {V : Type*} [Fintype V] {m : ℕ}
variable (R : SimpleGraph V) [DecidableRel R.Adj] (base : Fin m ≃ V)

/-- The union of the degree-indexed copy block and the exterior block. -/
def numberedOrder : ℕ := (∑ i : Fin m, (R.degree (base i) - 1)) + m

/-- Number all copies in base order, then all exterior vertices in base order. -/
def number : Fin (numberedOrder R base) ≃ Copies R ⊕ V :=
  finSumFinEquiv.symm.trans <|
    Equiv.sumCongr
      (finSigmaFinEquiv.symm.trans (Equiv.sigmaCongrLeft (β := fun v => Fin (R.degree v - 1)) base)) base

/-- An outside vertex is indexed after all copies. -/
theorem number_symm_outside (i : Fin m) :
    ((number R base).symm (.inr (base i))).val =
      (∑ j : Fin m, (R.degree (base j) - 1)) + i.val := by
  change (finSumFinEquiv (.inr (base.symm (base i)))).val = _
  rw [base.symm_apply_apply]
  rfl

/-- A copy is indexed by the sum of earlier block widths plus its local index. -/
theorem number_symm_copy (i : Fin m) (j : Fin (R.degree (base i) - 1)) :
    ((number R base).symm (.inl ⟨base i, j⟩)).val =
      (∑ k : Fin i, (R.degree (base (Fin.castLE i.isLt.le k)) - 1)) + j.val := by
  let sigma := Equiv.sigmaCongrLeft (β := fun v => Fin (R.degree v - 1)) base
  change (finSumFinEquiv (.inl (finSigmaFinEquiv (sigma.symm ⟨base i, j⟩))) :
    Fin (numberedOrder R base)).val = _
  have h : sigma ⟨i,j⟩ = ⟨base i,j⟩ := rfl
  rw [← h, Equiv.symm_apply_apply, finSumFinEquiv_apply_left]
  exact finSigmaFinEquiv_apply _

theorem numberedOrder_eq_card :
    numberedOrder R base = Fintype.card (Copies R ⊕ V) := by
  simpa only [Fintype.card_fin] using Fintype.card_congr (number R base)

/-- The same numbering on the vertex count supplied by the graph cardinality. -/
def numberByCard : Fin (Fintype.card (Copies R ⊕ V)) ≃ Copies R ⊕ V :=
  (finCongr (numberedOrder_eq_card R base).symm).trans (number R base)

end Generic

section FourCones

variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (t : ℕ)

/-- The sparse exterior used by the graph inflation reduction. -/
abbrev exterior : SimpleGraph (ExteriorVertex n t) := padded (GraphCone.cone G) t

/-- Canonical numbering of the inflation's two blocks on ordinary `Fin`. -/
def fourConeNumbering :
    Fin (Fintype.card (Copies (exterior G t) ⊕ ExteriorVertex n t)) ≃
      Copies (exterior G t) ⊕ ExteriorVertex n t :=
  numberByCard (exterior G t) (baseNumbering n t)

end FourCones

end GraphIsoResearch.ExtremalNumbering
