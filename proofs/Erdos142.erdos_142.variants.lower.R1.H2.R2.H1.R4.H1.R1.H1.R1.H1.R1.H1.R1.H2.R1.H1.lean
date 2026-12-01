import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R4_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
import Mathlib

/- Published progression mathematics by OpenAI. Registry port and source extraction
by Thomas Fredrickson with Codex. Registry reduction R3 by @mucoucah. -/

section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem weighted_product_count_of_centered {I X : Type*} [DecidableEq I] [Fintype X]
    (S : Finset I) (F : I → X → ℂ) (W : X → ℂ) {error : ℝ} (herror : 0 ≤ error)
    (hcentered : ∀ U ⊆ S, U.Nonempty →
      ‖𝔼 x, W x * (∏ i ∈ U, (F i x - 1))‖ ≤ error) :
    ‖(𝔼 x, W x * (∏ i ∈ S, F i x)) - (𝔼 x, W x)‖ ≤ (2 : ℝ) ^ S.card * error := by
  have hp (x : X) : (∏ i ∈ S, F i x) =
      ∑ U ∈ S.powerset, ∏ i ∈ U, (F i x - 1) := by
    simpa only [sub_add_cancel] using (Finset.prod_add_one (f := fun i => F i x - 1) S)
  have he : (𝔼 x, W x * (∏ i ∈ S, F i x)) - (𝔼 x, W x) =
      ∑ U ∈ S.powerset.erase ∅, 𝔼 x, W x * (∏ i ∈ U, (F i x - 1)) := by
    simp only [hp, Finset.mul_sum, Finset.expect_sum_comm]
    rw [← Finset.sum_erase_add _ _ (show ∅ ∈ S.powerset by simp)]
    simp
  rw [he]
  calc
    _ ≤ ∑ U ∈ S.powerset.erase ∅, ‖𝔼 x, W x * (∏ i ∈ U, (F i x - 1))‖ := norm_sum_le _ _
    _ ≤ ∑ _U ∈ S.powerset.erase ∅, error := by
      apply Finset.sum_le_sum
      intro U hU
      exact hcentered U (Finset.mem_powerset.mp (Finset.mem_of_mem_erase hU))
        (Finset.nonempty_iff_ne_empty.mpr (Finset.ne_of_mem_erase hU))
    _ = ((S.powerset.erase ∅).card : ℝ) * error := by simp
    _ ≤ (S.powerset.card : ℝ) * error := mul_le_mul_of_nonneg_right
      (by exact_mod_cast Finset.card_le_card (Finset.erase_subset ∅ S.powerset)) herror
    _ = _ := by simp

end Erdos3

end

end OAI
end

section
/-! OpenAI’s published weighted counting proof, specialized to the registry by Thomas Fredrickson with Codex. -/
namespace Erdos142Fourier
open OAI.Erdos3
open scoped BigOperators

theorem centeredSubset : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R4_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  classical
  intro k N _ μ χ ε hε hgap
  let F := fun (j : Fin k) (z : ZMod N × ZMod N) => (μ (z.1+(j.val:ZMod N)*z.2).val : ℂ)
  let δ := ε/(2:ℝ)^k
  have hd : (2:ℝ)^k * δ = ε := by dsimp [δ]; field_simp
  by_contra hnone
  have h := weighted_product_count_of_centered (Finset.univ : Finset (Fin k)) F
    (fun z => χ z) (show 0 ≤ δ by dsimp [δ]; positivity) (by
      intro U _ hU
      exact le_of_not_gt (fun h => hnone ⟨U,hU,h⟩))
  apply (not_le_of_gt hgap)
  simpa only [F,Finset.card_univ,Fintype.card_fin,hd,mul_sub,mul_one,Finset.expect_sub_distrib] using h
end Erdos142Fourier
end

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R4_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := Erdos142Fourier.centeredSubset
