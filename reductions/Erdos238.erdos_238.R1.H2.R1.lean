import OMAReductions.R_Erdos238_erdos_238_R1
import Mathlib

/-! Replace continuous logarithmic windows with capped dyadic windows. -/

open Filter Finset
open scoped Classical

namespace OMA.R_Erdos238_erdos_238_R1_H2_R1

/-- Capped integer dyadic windows contain each fixed log-squared scale eventually. -/
def H1 : Prop := ∀ A : ℝ, 0 < A → ∃ a : ℕ, 0 < a ∧ ∀ᶠ x : ℝ in atTop,
  ⌊A * (Real.log x)^2⌋₊ ≤ min (⌊x⌋₊ / 4) (a * (Nat.log 2 (⌊x⌋₊ + 1) + 1)^2)

/-- The largeness assertion is restricted to integer inputs and dyadic window scales. -/
def H2 : Prop := ∀ a c : ℕ, 0 < a → 0 < c → ∃ d : ℕ, 0 < d ∧ ∀ᶠ N : ℕ in atTop,
  let T := min (N / 4) (a * (Nat.log 2 (N + 1) + 1)^2)
  let U := Ico (N / 2) (N - T)
  U.card ≤ d * (U.filter (fun u =>
    ∀ p ∈ Icc u (u + T), ∀ q ∈ Icc u (u + T),
      p.Prime → q.Prime → p < q → c < q - p)).card

theorem main : H1 → H2 → OMA.R_Erdos238_erdos_238_R1.H2 := by
  intro hw hs A hA c hc
  obtain ⟨a, ha, hw⟩ := hw A hA
  obtain ⟨d, hd, hs⟩ := hs a c ha hc
  have hn : Tendsto (fun x : ℝ => ⌊x⌋₊) atTop atTop := by
    refine tendsto_atTop.2 (fun n => ?_)
    filter_upwards [eventually_ge_atTop (n : ℝ)] with x hx
    exact (Nat.le_floor_iff ((Nat.cast_nonneg n).trans hx)).mpr hx
  let δ : ℝ := 1 / (4 * (d : ℝ))
  refine ⟨δ, by dsimp [δ]; positivity, ?_⟩
  filter_upwards [hw, hn.eventually hs, hn.eventually (eventually_ge_atTop (8 : ℕ))] with x hwin hsmall h8
  let N := ⌊x⌋₊
  let T := ⌊A * (Real.log x)^2⌋₊
  let S := min (N / 4) (a * (Nat.log 2 (N + 1) + 1)^2)
  let U := Ico (N / 2) (N - T)
  let V := Ico (N / 2) (N - S)
  let good (W u : ℕ) := ∀ p ∈ Icc u (u + W), ∀ q ∈ Icc u (u + W),
    p.Prime → q.Prime → p < q → c < q - p
  change δ * (U.card : ℝ) ≤ ((U.filter (good T)).card : ℝ)
  change V.card ≤ d * (V.filter (good S)).card at hsmall
  have hST : T ≤ S := hwin
  have hS : S ≤ N / 4 := min_le_left _ _
  have hVU : V.filter (good S) ⊆ U.filter (good T) := by
    intro u hu
    obtain ⟨hu, hg⟩ := mem_filter.mp hu
    obtain ⟨h1, h2⟩ := mem_Ico.mp hu
    refine mem_filter.mpr ⟨mem_Ico.mpr ⟨h1, h2.trans_le (Nat.sub_le_sub_left hST _)⟩, ?_⟩
    intro p hp q hq
    have aux : Icc u (u + T) ⊆ Icc u (u + S) := by
      intro z hz
      exact mem_Icc.mpr ⟨(mem_Icc.mp hz).1, (mem_Icc.mp hz).2.trans (Nat.add_le_add_left hST _)⟩
    exact hg p (aux hp) q (aux hq)
  have hcard : U.card ≤ 4 * V.card := by
    dsimp [U, V]
    rw [Nat.card_Ico, Nat.card_Ico]
    omega
  have hcard' : (U.card : ℝ) ≤ 4 * (V.card : ℝ) := by exact_mod_cast hcard
  have hs' : (V.card : ℝ) ≤ (d : ℝ) * ((V.filter (good S)).card : ℝ) := by exact_mod_cast hsmall
  have hh : ((V.filter (good S)).card : ℝ) ≤ ((U.filter (good T)).card : ℝ) := by
    exact_mod_cast card_le_card hVU
  have hd4 : 0 < (4 : ℝ) * d := by positivity
  dsimp [δ]
  rw [one_div, inv_mul_eq_div]
  apply (div_le_iff₀ hd4).mpr
  calc
    (U.card : ℝ) ≤ 4 * (V.card : ℝ) := hcard'
    _ ≤ 4 * ((d : ℝ) * ((V.filter (good S)).card : ℝ)) := by gcongr
    _ = ((V.filter (good S)).card : ℝ) * (4 * (d : ℝ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hh hd4.le

end OMA.R_Erdos238_erdos_238_R1_H2_R1
