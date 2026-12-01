import OMAReductions.R_Green91_green_91_variants_all_friendly_R1

/-!
# Positive probability and vertex-edit expansion

The lower-bound argument in Minzer, Sah and Sawhney, *On Perfectly Friendly
Bisections of Random Graphs*, Sections 2 and 3, first finds a bisection with a
positive square-root margin with probability bounded away from zero. The
vertex-edit expansion theorem then supplies a nearby graph with such a
bisection with probability tending to one.

Reference: https://arxiv.org/abs/2305.03543
Credit: @patelrinaldo
-/

namespace OMA.R_Green91_green_91_variants_all_friendly_R1_H1_R2

open Green91 Finset Filter MeasureTheory Topology
open scoped Classical

private theorem margin_loss {n : ℕ} (G G' : SimpleGraph (Fin n))
    (s : Finset (Fin n)) (v : Fin n) :
    friendliness G' s v - friendliness G s v ≤
      ((univ.filter fun w ↦ ¬ (G.Adj v w ↔ G'.Adj v w)).card : ℤ) := by
  unfold friendliness
  simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro w _
  by_cases hg : G.Adj v w <;> by_cases hg' : G'.Adj v w <;>
    by_cases hs : (w ∈ s ↔ v ∈ s) <;> simp [hg, hg', hs]

-- The constant-probability output of the first and second moment estimates.
def H1 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ δ : ENNReal, 0 < δ ∧ ∀ᶠ m : ℕ in atTop,
    δ ≤ prob (2 * m) (fun G ↦ ∃ s : Finset (Fin (2 * m)),
      s.card = m ∧ ∀ v, c * Real.sqrt m ≤ (friendliness G s v : ℝ))

-- Theorem 2.2, specialized to the permutation-invariant event of having
-- an equipartition with a prescribed margin. The radius here is any fixed
-- positive multiple of sqrt(m), which eventually dominates the radius in
-- Theorem 2.2 at any fixed error tolerance.
def H2 : Prop :=
  ∀ (margin : ℕ → ℝ) (a : ℝ), 0 < a →
    (∃ δ : ENNReal, 0 < δ ∧ ∀ᶠ m : ℕ in atTop,
      δ ≤ prob (2 * m) (fun G ↦ ∃ s : Finset (Fin (2 * m)),
        s.card = m ∧ ∀ v, margin m ≤ (friendliness G s v : ℝ))) →
    Tendsto (fun m : ℕ ↦ prob (2 * m) fun G ↦
      ∃ G' : SimpleGraph (Fin (2 * m)),
        (∃ s : Finset (Fin (2 * m)),
          s.card = m ∧ ∀ v, margin m ≤ (friendliness G' s v : ℝ)) ∧
        ∀ v, ((univ.filter fun w ↦ ¬ (G.Adj v w ↔ G'.Adj v w)).card : ℝ)
          ≤ a * Real.sqrt m) atTop (𝓝 1)

theorem main : H1 → H2 → OMA.R_Green91_green_91_variants_all_friendly_R1.H1 := by
  rintro ⟨c, hc, δ, hδ, hpositive⟩ hexpand
  let near (m : ℕ) (G : SimpleGraph (Fin (2 * m))) :=
    ∃ G' : SimpleGraph (Fin (2 * m)),
      (∃ s : Finset (Fin (2 * m)),
        s.card = m ∧ ∀ v, c * Real.sqrt m ≤ (friendliness G' s v : ℝ)) ∧
      ∀ v, ((univ.filter fun w ↦ ¬ (G.Adj v w ↔ G'.Adj v w)).card : ℝ)
        ≤ (c / 2) * Real.sqrt m
  let good (m : ℕ) (G : SimpleGraph (Fin (2 * m))) :=
    ∃ s : Finset (Fin (2 * m)), s.card = m ∧ ∀ v, 2 ≤ friendliness G s v
  have hlower : Tendsto (fun m ↦ prob (2 * m) (near m)) atTop (𝓝 1) :=
    hexpand (fun m ↦ c * Real.sqrt m) (c / 2) (by positivity) ⟨δ, hδ, hpositive⟩
  have hsqrt : Tendsto (fun m : ℕ ↦ Real.sqrt (m : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hlarge : ∀ᶠ m : ℕ in atTop, 2 ≤ (c / 2) * Real.sqrt m := by
    filter_upwards [(tendsto_atTop.1 hsqrt) (2 / (c / 2))] with m hm
    rw [div_le_iff₀ (by positivity : 0 < c / 2)] at hm
    calc
      (2 : ℝ) ≤ Real.sqrt m * (c / 2) := hm
      _ = (c / 2) * Real.sqrt m := mul_comm _ _
  have hevent : ∀ᶠ m : ℕ in atTop, prob (2 * m) (near m) ≤ prob (2 * m) (good m) := by
    filter_upwards [hlarge] with m hm
    apply measure_mono
    rintro G ⟨G', ⟨s, hs, hmargin⟩, hchanges⟩
    refine ⟨s, hs, fun v ↦ ?_⟩
    have hloss := margin_loss G G' s v
    have hreal :
        (friendliness G' s v : ℝ) - (friendliness G s v : ℝ) ≤
          ((univ.filter fun w ↦ ¬ (G.Adj v w ↔ G'.Adj v w)).card : ℝ) := by
      exact_mod_cast hloss
    have hgood : (2 : ℝ) ≤ (friendliness G s v : ℝ) := by
      linarith [hmargin v, hchanges v]
    exact_mod_cast hgood
  have hupper : ∀ᶠ m : ℕ in atTop, prob (2 * m) (good m) ≤ 1 :=
    Eventually.of_forall fun _ ↦ prob_le_one
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower tendsto_const_nhds hevent hupper

end OMA.R_Green91_green_91_variants_all_friendly_R1_H1_R2
