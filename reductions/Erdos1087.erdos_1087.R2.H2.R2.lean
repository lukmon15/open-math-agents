import OMAReductions.R_Erdos1087_erdos_1087_R2
import Mathlib

/-! Count ordered point–bisector incidences in place of unordered degenerate triangles. -/

open Finset Erdos1087
open scoped EuclideanGeometry Classical

namespace OMA.R_Erdos1087_erdos_1087_R2_H2_R2

/-- A degenerate triangle in a metric space has a vertex equidistant from the other two. -/
def H1 : Prop := ∀ (X : Type) [MetricSpace X] (S : Finset X), S.card = 3 →
  distinctDistances S < S.card.choose 2 →
  ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ dist a b = dist a c

/-- Count each ordered pair of base points and each other point on its bisector. -/
def H2 : Prop := ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ P : Finset ℝ²,
  (((P ×ˢ (P ×ˢ P)).filter (fun t => t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 ∧
    dist t.1 t.2.1 = dist t.1 t.2.2)).card : ℝ) ≤ C * (P.card : ℝ) ^ (2 + ε)

theorem main : H1 → H2 → OMA.R_Erdos1087_erdos_1087_R2.H2 := by
  intro ht hh ε he
  obtain ⟨C, hC, hh⟩ := hh ε he
  refine ⟨C, hC, fun P => ?_⟩
  let T := (P ×ˢ (P ×ˢ P)).filter (fun t => t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 ∧
    dist t.1 t.2.1 = dist t.1 t.2.2)
  let F : ℝ² × ℝ² × ℝ² → Finset ℝ² := fun t => {t.1,t.2.1,t.2.2}
  have hsub : (P.powersetCard 3).filter HasRepeatedDistance ⊆ T.image F := by
    intro S hS
    obtain ⟨hmem, hdeg⟩ := mem_filter.mp hS
    obtain ⟨hSP, hSc⟩ := mem_powersetCard.mp hmem
    obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc, hd⟩ := ht _ S hSc hdeg
    refine mem_image.mpr ⟨(a,b,c), ?_, ?_⟩
    · exact mem_filter.mpr ⟨mem_product.mpr ⟨hSP ha, mem_product.mpr ⟨hSP hb, hSP hc⟩⟩,
        hab, hac, hbc, hd⟩
    · apply eq_of_subset_of_card_le
      · simp [F, ha, hb, hc, insert_subset_iff]
      · rw [hSc]
        exact (card_eq_three.mpr ⟨a,b,c,hab,hac,hbc,rfl⟩).ge
  have hc : ((P.powersetCard 3).filter HasRepeatedDistance).card ≤ T.card :=
    (card_le_card hsub).trans (card_image_le)
  exact (show (((P.powersetCard 3).filter HasRepeatedDistance).card : ℝ) ≤ T.card by exact_mod_cast hc).trans (hh P)

end OMA.R_Erdos1087_erdos_1087_R2_H2_R2
