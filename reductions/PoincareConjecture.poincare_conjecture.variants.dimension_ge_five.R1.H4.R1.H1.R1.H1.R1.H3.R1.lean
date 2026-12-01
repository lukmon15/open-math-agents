import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_dimension_ge_five_R1_H4_R1_H1_R1_H1_R1
import Mathlib

/-!
# Whitehead theorem for manifolds: reduction to Milnor and Whitehead

The step (H3 of the parent reduction): a second countable Hausdorff manifold N that is simply
connected and has zero integral singular homology in every positive degree is contractible.

We split it along the classical proof into two textbook theorems, each stated in full generality
(the same split as the reduction of the sibling step
PoincareConjecture.poincare_conjecture.variants.dimension_ge_five.R3.H1.R1.H2.R1.H2, PR 113464 by
relay session TR17, whose transfer argument in `main` is copied here with credit):

* H1 (J. Milnor, On spaces having the homotopy type of a CW-complex, Trans. Amer. Math. Soc. 90
  (1959), Corollary 1): every second countable Hausdorff topological manifold is homotopy
  equivalent to a CW complex (here: a CW complex in Mathlib's sense, `Topology.CWComplex`, inside
  a Hausdorff space). Such a manifold is separable and metrizable, hence an absolute
  neighbourhood retract.
* H2 (Hurewicz and Whitehead, A. Hatcher, Algebraic Topology, Theorem 4.32 and Corollary 4.33
  with Theorem 4.5): a simply connected CW complex with zero integral homology in every positive
  degree is contractible.

`main` transports simple connectivity and the vanishing of homology from N to the CW complex
along the homotopy equivalence (homotopy invariance of singular homology and of the fundamental
group) and brings contractibility back.

H1 says nothing about homology or the fundamental group, and H2 says nothing about manifolds;
neither mentions the step. H2 is the textbook corollary for all CW complexes, not the step
restricted to a subclass of its spaces (a manifold is not a CW complex in general, and H2 has no
dimension bound). Nothing here is a finite computation, so there are no tested ranges; checked on
paper against Euclidean space, punctured spheres (not acyclic), the circle (not simply connected)
and the long line (not second countable).
-/

namespace OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_ge_five_R1_H4_R1_H1_R1_H1_R1_H3_R1

open CategoryTheory Limits AlgebraicTopology Set Topology

/-- Every second countable Hausdorff manifold has the homotopy type of a CW complex
(Milnor 1959, Corollary 1). -/
def H1 : Prop :=
  ∀ (n : ℕ) (N : Type) [TopologicalSpace N] [T2Space N] [SecondCountableTopology N]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) N],
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : T2Space X) (C : Set X) (_ : Topology.CWComplex C),
      Nonempty (ContinuousMap.HomotopyEquiv N ↥C)

/-- A simply connected CW complex with zero integral homology in positive degrees is contractible
(Hatcher, Theorem 4.32, Corollary 4.33 and Theorem 4.5). -/
def H2 : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] (C : Set X) [Topology.CWComplex C],
    SimplyConnectedSpace ↥C →
    (∀ k : ℕ, 0 < k →
      IsZero (((singularHomologyFunctor AddCommGrpCat k).obj (AddCommGrpCat.of ℤ)).obj
        (TopCat.of ↥C))) →
    ContractibleSpace ↥C

theorem main : H1 → H2 →
    OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_ge_five_R1_H4_R1_H1_R1_H1_R1.H3 := by
  intro h1 h2 n _ N _ _ _ _ hsc hH
  obtain ⟨X, _, _, C, _, ⟨e⟩⟩ := h1 n N
  have hscC : SimplyConnectedSpace ↥C := e.symm.simplyConnectedSpace
  have hHC : ∀ k : ℕ, 0 < k →
      IsZero (((singularHomologyFunctor AddCommGrpCat k).obj (AddCommGrpCat.of ℤ)).obj
        (TopCat.of ↥C)) := by
    intro k hk
    rw [IsZero.iff_id_eq_zero]
    have hh := TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor
      (f := CategoryStruct.comp (TopCat.ofHom e.invFun) (TopCat.ofHom e.toFun))
      (g := 𝟙 (TopCat.of ↥C)) e.right_inv.some (AddCommGrpCat.of ℤ) k
    rw [CategoryTheory.Functor.map_id, HomologicalComplex.homologyMap_id, CategoryTheory.Functor.map_comp,
      HomologicalComplex.homologyMap_comp] at hh
    change 𝟙 (HomologicalComplex.homology _ k) = 0
    rw [← hh, (hH k hk).eq_of_src (HomologicalComplex.homologyMap _ k) 0]
    exact Limits.comp_zero
  have := h2 X C hscC hHC
  exact e.contractibleSpace

end OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_ge_five_R1_H4_R1_H1_R1_H1_R1_H3_R1
