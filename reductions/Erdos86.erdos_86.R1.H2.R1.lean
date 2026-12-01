import OMAReductions.R_Erdos86_erdos_86_R1
import Mathlib

/-! The two maximal graphs need a sufficiently large disjoint edge packing in their intersection. -/

open Finset SimpleGraph
open scoped Classical

namespace OMA.R_Erdos86_erdos_86_R1_H2_R1

/-- Make a vertex-injective parametrization of a disjoint oriented edge packing. -/
def H1 : Prop := ∀ (V : Type) (M : Finset (V × V)),
  (∀ e ∈ M, e.1 ≠ e.2) →
  (∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint ({e.1,e.2} : Set V) ({f.1,f.2} : Set V)) →
  ∃ u v : Fin M.card → V,
    Function.Injective (fun p : Bool × Fin M.card => if p.1 then u p.2 else v p.2) ∧
    ∀ j, (u j,v j) ∈ M

/-- Express the required matching directly as a packing of common edges. -/
def H2 : Prop := ∀ δ : ℝ, 0 < δ → ∃ m : ℕ,
  ∀ L R : SimpleGraph (Fin m → Bool), L ≤ hypercube m → R ≤ hypercube m →
    ¬cycleGraph 4 ⊑ L → ¬cycleGraph 4 ⊑ R →
    (∀ J : SimpleGraph (Fin m → Bool), L ≤ J → J ≤ hypercube m → ¬cycleGraph 4 ⊑ J → J = L) →
    (∀ J : SimpleGraph (Fin m → Bool), R ≤ J → J ≤ hypercube m → ¬cycleGraph 4 ⊑ J → J = R) →
    ∃ M : Finset ((Fin m → Bool) × (Fin m → Bool)),
      (∀ e ∈ M, L.Adj e.1 e.2 ∧ R.Adj e.1 e.2) ∧
      (∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint ({e.1,e.2} : Set (Fin m → Bool)) ({f.1,f.2} : Set (Fin m → Bool))) ∧
      (L.edgeSet.ncard : ℝ) + R.edgeSet.ncard + 2^m ≤
        (1/2+δ) * ((m:ℝ)+1) * 2^m + M.card

theorem main : H1 → H2 → OMA.R_Erdos86_erdos_86_R1.H2 := by
  intro enum hh δ hδ
  obtain ⟨m,hh⟩ := hh δ hδ
  refine ⟨m, ?_⟩
  intro L R hL hR hfL hfR hmL hmR
  obtain ⟨M, he, hd, hcard⟩ := hh L R hL hR hfL hfR hmL hmR
  obtain ⟨u,v,hi,hm⟩ := enum _ M (fun e h => (he e h).1.ne) hd
  exact ⟨M.card,u,v,hi,fun j => he _ (hm j),hcard⟩

end OMA.R_Erdos86_erdos_86_R1_H2_R1
