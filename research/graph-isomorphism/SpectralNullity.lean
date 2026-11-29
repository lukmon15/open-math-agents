import SpectralGadget
import SpectralRank
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.LinearAlgebra.Matrix.ToLin

namespace GraphIsoResearch.SpectralNullity

open GraphIsomorphismResearch.SpectralGadget
open GraphIsoResearch.SpectralJoin

variable {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The ordinary rational adjacency operator of the augmented graph. -/
abbrev operator (t : ℕ) := ((join G (gadget t)).adjMatrix ℚ).mulVecLin

/-- Independent kernel vectors give a lower bound on the dimension of the
kernel itself, without choosing a basis of the full adjacency matrix. -/
private theorem size_le_nullity {K W : Type*} [Field K] [AddCommGroup W] [Module K W]
    [FiniteDimensional K W] {t : ℕ} {v : Fin t → W} (A : W →ₗ[K] W)
    (hv : LinearIndependent K v) (hk : ∀ i, v i ∈ LinearMap.ker A) :
    t ≤ Module.finrank K (LinearMap.ker A) := by
  let w : Fin t → LinearMap.ker A := fun i => ⟨v i, hk i⟩
  have h : LinearIndependent K w := LinearIndependent.of_comp (LinearMap.ker A).subtype hv
  simpa using h.fintype_card_le_finrank

theorem joined_nullity (t : ℕ) : t ≤ Module.finrank ℚ (LinearMap.ker (operator G t)) :=
  size_le_nullity (operator G t) (joinMode_linearIndependent V) (joinMode_mem_ker G)

/-- Rational eigenvectors with distinct coordinates witnessing independence
give the same eigenspace bound after extending scalars. -/
theorem eigenspace_by_modes {t : ℕ} (v : Fin t → V → ℚ) (pivot : Fin t → V) (a : ℚ)
    (hp : ∀ k j, v j (pivot k) = if k = j then 1 else 0)
    (hv : ∀ k, (G.adjMatrix ℚ).mulVecLin (v k) = a • v k)
    (K : Type*) [Field K] [CharZero K] :
    t ≤ Module.finrank K (LinearMap.ker ((G.adjMatrix K).mulVecLin - (a : K) • LinearMap.id)) := by
  let w (k : Fin t) (x : V) : K := (v k x : K)
  apply size_le_nullity (v := w)
  · rw [Fintype.linearIndependent_iff]
    intro c h k
    have hx := congrFun h (pivot k)
    have he (j : Fin t) : w j (pivot k) = if k = j then 1 else 0 := by
      simp [w, hp, apply_ite Rat.cast]
    simpa [Finset.sum_apply, he] using hx
  · intro k
    apply LinearMap.mem_ker.mpr
    rw [LinearMap.sub_apply, sub_eq_zero]
    funext u
    rw [Matrix.mulVecLin_apply, SimpleGraph.adjMatrix_mulVec_apply]
    have h := congrFun (hv k) u
    rw [Matrix.mulVecLin_apply, SimpleGraph.adjMatrix_mulVec_apply] at h
    change (∑ i ∈ _, v k i) = a * v k u at h
    change (∑ i ∈ _, (v k i : K)) = (a : K) * (v k u : K)
    exact_mod_cast h

/-- The rational zero modes extend coordinatewise to every field of
characteristic zero, in particular the real and complex numbers. -/
theorem joined_nullity_charZero (K : Type*) [Field K] [CharZero K] (t : ℕ) :
    t ≤ Module.finrank K (LinearMap.ker ((join G (gadget t)).adjMatrix K).mulVecLin) := by
  let v (k : Fin t) : V ⊕ Vertex t → ℚ := Sum.elim (fun _ => 0) (mode k)
  let pivot (k : Fin t) : V ⊕ Vertex t := .inr (.inl (k, 2))
  have hp (k j) : v j (pivot k) = if k = j then 1 else 0 := by
    by_cases h : k = j
    · subst j
      simp [v, pivot, mode]
      rfl
    · simp [v, pivot, mode, h]
  have hv (k) : ((join G (gadget t)).adjMatrix ℚ).mulVecLin (v k) = (0 : ℚ) • v k := by
    simpa only [zero_smul] using LinearMap.mem_ker.mp (joinMode_mem_ker G k)
  have h := eigenspace_by_modes (join G (gadget t)) v pivot 0 hp hv K
  have hc : ((0 : ℚ) : K) = 0 := Rat.cast_zero
  rw [hc, zero_smul, sub_zero] at h
  exact h

theorem rank_needed {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (K : Type*) [Field K] [CharZero K]
    (P : (Fin n ⊕ Vertex (n + 2) → K) →ₗ[K] (Fin n ⊕ Vertex (n + 2) → K))
    (simpleZero : Module.finrank K (LinearMap.ker
      (((join H (gadget (n + 2))).adjMatrix K).mulVecLin + P)) ≤ 1) :
    n + 1 ≤ Module.finrank K (LinearMap.range P) := by
  have h := SpectralRank.nullity_le_perturbed_add_rank
    ((join H (gadget (n + 2))).adjMatrix K).mulVecLin P
  have hk := joined_nullity_charZero H K (n + 2)
  omega

end GraphIsoResearch.SpectralNullity
