import SpectralComplement
import SpectralDoubleEmbedding
import SpectralNullity

namespace GraphIsoResearch.SpectralObstruction

open GraphIsomorphismResearch.SpectralGadget
open GraphIsomorphismResearch.SpectralComplement
open GraphIsoResearch.SpectralDoubleEmbedding
open GraphIsoResearch.SpectralJoin

variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

abbrev Output (n : ℕ) := (Fin n ⊕ Vertex (n + 2)) ⊕ Vertex (8 * n + 18)

private theorem neg_one_dimension (K : Type*) [Field K] [CharZero K] :
    n + 2 ≤ Module.finrank K (LinearMap.ker
      (((doubleJoin G (n + 2) (8 * n + 18)).adjMatrix K).mulVecLin -
        (-1 : K) • LinearMap.id)) := by
  let v (k : Fin (n + 2)) : Output n → ℚ := negativeMode k
  let pivot (k : Fin (n + 2)) : Output n := .inl (.inr (.inl (k, 2)))
  have hp (k j) : v j (pivot k) = if k = j then 1 else 0 := by
    by_cases h : k = j
    · subst j
      simp [v, pivot, negativeMode, mode]
      rfl
    · simp [v, pivot, negativeMode, mode, h]
  let B := doubleJoin G (n + 2) (8 * n + 18)
  have hv (k) : (B.adjMatrix ℚ).mulVecLin (v k) = (-1 : ℚ) • v k := by
    have h := LinearMap.mem_ker.mp (negativeMode_mem_ker (t := 8 * n + 18) G k)
    change (B.adjMatrix ℚ).mulVecLin (v k) + v k = 0 at h
    simpa using eq_neg_of_add_eq_zero_left h
  have h := SpectralNullity.eigenspace_by_modes B v pivot (-1) hp hv K
  have hc : ((-1 : ℚ) : K) = -1 := by rw [Rat.cast_neg, Rat.cast_one]
  rw [hc] at h
  exact h

/-- On an isomorphism-preserving encoding of *every* graph, a perturbation of
rank at most the original vertex count leaves two distinct repeated eigenvalues. -/
theorem two_repeated_eigenvalues (K : Type*) [Field K] [CharZero K]
    (P : (Output n → K) →ₗ[K] (Output n → K)) (hr : Module.finrank K (LinearMap.range P) ≤ n) :
    let A := ((doubleJoin G (n + 2) (8 * n + 18)).adjMatrix K).mulVecLin
    2 ≤ Module.finrank K (LinearMap.ker (A + P)) ∧
    2 ≤ Module.finrank K (LinearMap.ker ((A + P) - (-1 : K) • LinearMap.id)) := by
  dsimp only
  let A := ((doubleJoin G (n + 2) (8 * n + 18)).adjMatrix K).mulVecLin
  change 2 ≤ Module.finrank K (LinearMap.ker (A + P)) ∧
    2 ≤ Module.finrank K (LinearMap.ker ((A + P) - (-1 : K) • LinearMap.id))
  have hzero : 8 * n + 18 ≤ Module.finrank K (LinearMap.ker A) :=
    SpectralNullity.joined_nullity_charZero (join G (gadget (n + 2)))ᶜ K (8 * n + 18)
  have hneg := neg_one_dimension G K
  change n + 2 ≤ Module.finrank K (LinearMap.ker (A - (-1 : K) • LinearMap.id)) at hneg
  let r := Module.finrank K (LinearMap.range P)
  change r ≤ n at hr
  have hz : Module.finrank K (LinearMap.ker A) ≤
      Module.finrank K (LinearMap.ker (A + P)) + r :=
    SpectralRank.nullity_le_perturbed_add_rank A P
  have hn : Module.finrank K (LinearMap.ker (A - (-1 : K) • LinearMap.id)) - r ≤
      Module.finrank K (LinearMap.ker ((A + P) - (-1 : K) • LinearMap.id)) :=
    SpectralRank.eigenspace_perturbed_nullity_ge A P (-1)
  constructor <;> omega

omit [DecidableRel G.Adj] in
theorem doubleJoin_iso_iff {m : ℕ} (H : SimpleGraph (Fin m)) :
    Nonempty (doubleJoin G (n + 2) (8 * n + 18) ≃g doubleJoin H (m + 2) (8 * m + 18)) ↔
    Nonempty (G ≃g H) :=
  doubleEmbed_iso_iff G H

end GraphIsoResearch.SpectralObstruction
