import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Tactic

namespace GraphIsoResearch.SpectralMoments

/-- Distinct frequencies are identified by their first n moments. -/
theorem moments_eq_iff {n : ℕ} {eig a b : Fin n → ℝ} (distinct : Function.Injective eig) :
    (∀ k : Fin n, (∑ i, a i * eig i ^ (k : ℕ)) = ∑ i, b i * eig i ^ (k : ℕ)) ↔ a = b := by
  constructor
  · intro h
    have z : (fun i => a i - b i) = 0 := by
      apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero distinct
      intro k
      simp_rw [sub_mul, Finset.sum_sub_distrib]
      exact sub_eq_zero.mpr (h k)
    funext i
    have zi := congrFun z i
    exact sub_eq_zero.mp zi
  · rintro rfl k
    rfl

open Matrix

/-- The coefficients of the rank-one spectral projectors are products of the
    corresponding orthonormal eigenvector coordinates. -/
theorem power_entry {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (k : ℕ) (x y : Fin n) :
    (A ^ k) x y = ∑ i, (hA.eigenvectorUnitary x i * hA.eigenvectorUnitary y i) *
      hA.eigenvalues i ^ k := by
  have hp : A ^ k = (Unitary.conjStarAlgAut ℝ _ hA.eigenvectorUnitary)
      (Matrix.diagonal (fun i => hA.eigenvalues i) ^ k) := by
    rw [map_pow]
    simpa using congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M ^ k) hA.spectral_theorem
  rw [hp]
  rw [Matrix.diagonal_pow, Unitary.conjStarAlgAut_apply, Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.star_apply, star_trivial, Pi.pow_apply]
  apply Finset.sum_congr rfl
  intro i hi
  ring

/-- Equality of all first n walk moments between two ordered vertex pairs is
    equivalent to equality of their rank-one spectral projector entries. -/
theorem power_entries_eq_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (simple : Function.Injective hA.eigenvalues)
    (x y u v : Fin n) :
    (∀ k : Fin n, (A ^ (k : ℕ)) x y = (A ^ (k : ℕ)) u v) ↔
    (∀ i : Fin n, hA.eigenvectorUnitary x i * hA.eigenvectorUnitary y i =
      hA.eigenvectorUnitary u i * hA.eigenvectorUnitary v i) := by
  simp only [power_entry hA, moments_eq_iff simple, funext_iff]

end GraphIsoResearch.SpectralMoments
