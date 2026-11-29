import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic

/-! A finite-rank perturbation can reduce an eigenspace by at most its rank. -/
namespace GraphIsoResearch.SpectralRank

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- The kernel of `A + P` retains all vectors in `ker A ∩ ker P`.
    In particular its dimension is at least the nullity of `A` minus the rank of `P`. -/
theorem nullity_le_perturbed_add_rank (A P : V →ₗ[K] V) :
    Module.finrank K (LinearMap.ker A) ≤
      Module.finrank K (LinearMap.ker (A + P)) + Module.finrank K (LinearMap.range P) := by
  have hle : LinearMap.ker A ⊓ LinearMap.ker P ≤ LinearMap.ker (A + P) := by
    intro x hx
    simp only [LinearMap.mem_ker, LinearMap.add_apply] at *
    rw [hx.1, hx.2, add_zero]
  have hdim := Submodule.finrank_mono hle
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.ker A) (LinearMap.ker P)
  have htop : Module.finrank K (↥(LinearMap.ker A ⊔ LinearMap.ker P)) ≤ Module.finrank K V :=
    Submodule.finrank_le _
  have hrank := P.finrank_range_add_finrank_ker
  omega

theorem perturbed_nullity_ge (A P : V →ₗ[K] V) :
    Module.finrank K (LinearMap.ker A) - Module.finrank K (LinearMap.range P) ≤
      Module.finrank K (LinearMap.ker (A + P)) := by
  have h := nullity_le_perturbed_add_rank A P
  omega

/-- For any scalar `a`, the `a`-eigenspace of the perturbed operator has
    dimension at least that of the original eigenspace minus the perturbation rank. -/
theorem eigenspace_perturbed_nullity_ge (A P : V →ₗ[K] V) (a : K) :
    Module.finrank K (LinearMap.ker (A - a • LinearMap.id)) -
      Module.finrank K (LinearMap.range P) ≤
        Module.finrank K (LinearMap.ker ((A + P) - a • LinearMap.id)) := by
  have h := perturbed_nullity_ge (A - a • LinearMap.id) P
  have heq : (A - a • LinearMap.id) + P = (A + P) - a • LinearMap.id := by abel
  rw [heq] at h
  exact h

end GraphIsoResearch.SpectralRank
