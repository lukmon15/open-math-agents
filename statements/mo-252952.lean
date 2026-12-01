import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Counting 2-factorizations

Source: https://mathoverflow.net/questions/252952

A 2-factorization colors the edges with $k$ colors so that each vertex has degree two
in each color, modulo permutations of the colors. We give a coefficient formula for the
number of factorizations of every finite $2k$-regular simple graph.

For the statistics, fix a finite vertex set and give each simple (2k)-regular graph on it
equal weight. The second formula gives the sum of the $r$-th powers of the factorization
counts for every (r), including $r=0$, which gives the size of the ensemble. Thus the
formulas give all moments whenever the ensemble is nonempty.

The polynomial has one variable per vertex for its total degree and one per vertex, copy,
and color for its degree in that color in that copy. Each present edge adds one to the
degrees of both endpoints. The optional term $1$ represents an absent edge.
-/

namespace OMA.S_mo_252952

open scoped BigOperators

variable {V : Type}

noncomputable def degreeContribution (p : Prop) : ℕ :=
  @ite ℕ p (Classical.propDecidable p) 1 0

noncomputable def incidentCount (E : Finset (Sym2 V)) (p : E → Prop) (v : V) : ℕ :=
  ∑ e : E, degreeContribution (v ∈ e.val ∧ p e)

def Regular (E : Finset (Sym2 V)) (k : ℕ) : Prop :=
  ∀ v : V, incidentCount E (fun _ => True) v = 2 * k

abbrev Coloring (E : Finset (Sym2 V)) (k : ℕ) :=
  {c : E → Fin k // ∀ v i, incidentCount E (fun e => c e = i) v = 2}

noncomputable instance (E : Finset (Sym2 V)) (k : ℕ) :
    MulAction (Equiv.Perm (Fin k)) (Coloring E k) where
  smul σ c := ⟨fun e => σ (c.val e), by
    intro v i
    change incidentCount E (fun e => σ (c.val e) = i) v = 2
    have h : (fun e : E => σ (c.val e) = i) = (fun e : E => c.val e = σ.symm i) := by
      funext e
      exact propext σ.eq_symm_apply.symm
    rw [h]
    exact c.property v (σ.symm i)⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

noncomputable def factorizationCount (E : Finset (Sym2 V)) (k : ℕ) : ℕ :=
  Nat.card (MulAction.orbitRel.Quotient (Equiv.Perm (Fin k)) (Coloring E k))

/-- With vertices present, a factorization can be labeled in $k!$ ways.
On the empty vertex set there is only one coloring. -/
noncomputable def labelings (V : Type) (k : ℕ) : ℕ :=
  @ite ℕ (Nonempty V) (Classical.propDecidable _) k.factorial 1

abbrev DegreeIndex (V : Type) (k r : ℕ) := V × (Unit ⊕ (Fin r × Fin k))

noncomputable def edgeExponent [Fintype V] (k r : ℕ) (e : Sym2 V) (c : Fin r → Fin k) :
    DegreeIndex V k r →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun (v, i) =>
    degreeContribution (v ∈ e ∧ (match i with
      | .inl _ => True
      | .inr (a, b) => c a = b))

noncomputable def quota [Fintype V] (k r : ℕ) : DegreeIndex V k r →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun (_, i) =>
    match i with
    | .inl _ => 2 * k
    | .inr _ => 2

noncomputable def edgePolynomial [Fintype V] (k r : ℕ) (e : Sym2 V) :
    MvPolynomial (DegreeIndex V k r) ℕ :=
  ∑ c : Fin r → Fin k, MvPolynomial.monomial (edgeExponent k r e c) 1

open scoped Classical in
noncomputable def regularEdgeSets (V : Type) [Fintype V] (k : ℕ) :
    Finset (Finset (Sym2 V)) :=
  (⊤ : SimpleGraph V).edgeFinset.powerset.filter fun E => Regular E k

open scoped Classical in
theorem main : ∀ (V : Type) [Fintype V] (k : ℕ),
    (∀ G : SimpleGraph V, (∀ v, G.degree v = 2 * k) →
      factorizationCount G.edgeFinset k =
        MvPolynomial.coeff (quota (V := V) k 1) (∏ e ∈ G.edgeFinset, edgePolynomial k 1 e) /
          labelings V k) ∧
    ∀ r : ℕ,
      (∑ E ∈ regularEdgeSets V k, factorizationCount E k ^ r) =
        MvPolynomial.coeff (quota (V := V) k r)
          (∏ e ∈ (⊤ : SimpleGraph V).edgeFinset, (edgePolynomial k r e + 1)) / labelings V k ^ r := by sorry

end OMA.S_mo_252952
