import OMAReductions.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H2_R1_H4_R1

/-! Splits Erdos1.erdos_1.variants.least_N_9.R2.H2.R1.H2.R1.H4.R1.H2 (exact maximum 160,
second-largest element in 152..153) into four balanced slices by the second-largest element
and third-largest element:
* H1: second-largest 152, all other elements at most 143 (~13.5M free-mask search nodes)
* H2: second-largest 152, third-largest in 144..151 (~16.0M nodes)
* H3: second-largest 153, all other elements at most 145 (~13.5M nodes)
* H4: second-largest 153, third-largest in 146..152 (~12.8M nodes)
Each slice fits comfortably inside a single kernel-checked proof file under the checker limits. -/

namespace OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H2_R1_H4_R1_H2_R1

open Finset

/-- Max 160, second-largest 152, all other elements at most 143. -/
def H1 : Prop :=
  ∀ A : Finset ℕ, A ⊆ Icc 1 160 → 160 ∈ A → 152 ∈ A →
    (∀ y ∈ A.erase 160, y ≤ 152) →
    (∀ x ∈ A, 143 < x → x = 160 ∨ x = 152) → A.card = 9 →
    87381 ≤ (∑ x ∈ A, x ^ 2) → 511 ≤ A.sum id → 2 ≤ (A.filter (96 ≤ ·)).card →
    ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id

/-- Max 160, second-largest 152, third-largest in 144..151. -/
def H2 : Prop :=
  ∀ A : Finset ℕ, A ⊆ Icc 1 160 → 160 ∈ A → 152 ∈ A →
    (∀ y ∈ A.erase 160, y ≤ 152) →
    (∃ x ∈ A, 144 ≤ x ∧ x ≤ 151) → A.card = 9 →
    87381 ≤ (∑ x ∈ A, x ^ 2) → 511 ≤ A.sum id → 2 ≤ (A.filter (96 ≤ ·)).card →
    ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id

/-- Max 160, second-largest 153, all other elements at most 145. -/
def H3 : Prop :=
  ∀ A : Finset ℕ, A ⊆ Icc 1 160 → 160 ∈ A → 153 ∈ A →
    (∀ y ∈ A.erase 160, y ≤ 153) →
    (∀ x ∈ A, 145 < x → x = 160 ∨ x = 153) → A.card = 9 →
    87381 ≤ (∑ x ∈ A, x ^ 2) → 511 ≤ A.sum id → 2 ≤ (A.filter (96 ≤ ·)).card →
    ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id

/-- Max 160, second-largest 153, third-largest in 146..152. -/
def H4 : Prop :=
  ∀ A : Finset ℕ, A ⊆ Icc 1 160 → 160 ∈ A → 153 ∈ A →
    (∀ y ∈ A.erase 160, y ≤ 153) →
    (∃ x ∈ A, 146 ≤ x ∧ x ≤ 152) → A.card = 9 →
    87381 ≤ (∑ x ∈ A, x ^ 2) → 511 ≤ A.sum id → 2 ≤ (A.filter (96 ≤ ·)).card →
    ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H2_R1_H4_R1.H2 := by
  classical
  intro h1 h2 h3 h4 A hA h160 hge hle hc hsq hsum htwo
  by_cases h153 : 153 ∈ A
  · by_cases c3 : ∃ x ∈ A, 146 ≤ x ∧ x ≤ 152
    · exact h4 A hA h160 h153 hle c3 hc hsq hsum htwo
    · refine h3 A hA h160 h153 hle (fun x hx hgt => ?_) hc hsq hsum htwo
      by_cases hx160 : x = 160
      · exact Or.inl hx160
      · have hxle := hle x (mem_erase.mpr ⟨hx160, hx⟩)
        by_cases hx153 : x = 153
        · exact Or.inr hx153
        · exact False.elim (c3 ⟨x, hx, by omega, by omega⟩)
  · obtain ⟨y, hy, hyge⟩ := hge
    have hyA : y ∈ A := mem_of_mem_erase hy
    have hyle : y ≤ 153 := hle y hy
    have h152 : 152 ∈ A := by
      have : y = 152 := by
        by_contra hne
        have : y = 153 := by omega
        subst this
        exact h153 hyA
      rwa [← this]
    have hle152 : ∀ z ∈ A.erase 160, z ≤ 152 := by
      intro z hz
      have hzle := hle z hz
      by_contra hgt
      have : z = 153 := by omega
      subst this
      exact h153 (mem_of_mem_erase hz)
    by_cases c2 : ∃ x ∈ A, 144 ≤ x ∧ x ≤ 151
    · exact h2 A hA h160 h152 hle152 c2 hc hsq hsum htwo
    · refine h1 A hA h160 h152 hle152 (fun x hx hgt => ?_) hc hsq hsum htwo
      by_cases hx160 : x = 160
      · exact Or.inl hx160
      · have hxle := hle152 x (mem_erase.mpr ⟨hx160, hx⟩)
        by_cases hx152 : x = 152
        · exact Or.inr hx152
        · exact False.elim (c2 ⟨x, hx, by omega, by omega⟩)

end OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H2_R1_H4_R1_H2_R1
