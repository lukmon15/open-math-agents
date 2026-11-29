import WalkMoments
import Mathlib.Tactic

namespace GraphIsoResearch.SpectralCells
open GraphIsoResearch.WalkMoments GraphIsoResearch.RootWalkSearch
open GraphIsoResearch.SpectralMoments

variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

theorem diagonal_profile_eq_iff (simple : Function.Injective (hermitian G).eigenvalues)
    (u v : Fin n) : profile G u u = profile G v v ↔
      ∀ i, (hermitian G).eigenvectorUnitary u i * (hermitian G).eigenvectorUnitary u i =
        (hermitian G).eigenvectorUnitary v i * (hermitian G).eigenvectorUnitary v i := by
  rw [← power_entries_eq_iff (hermitian G) simple]
  constructor
  · intro eq k
    rw [← column_eq_power, ← column_eq_power]
    have h := congrArg (fun xs : List ℕ => xs[k.val]?) eq
    simpa [profile, k.isLt] using h
  · intro eq
    unfold profile
    apply List.map_congr_left
    intro k hk
    have h := eq ⟨k, List.mem_range.mp hk⟩
    rw [← column_eq_power, ← column_eq_power] at h
    exact_mod_cast h

/-- Inside an equal-diagonal spectral cell, a root in that cell separates all
its vertices, including eigenspaces on which the root coordinate vanishes. -/
theorem anchored_separates_cell (simple : Function.Injective (hermitian G).eigenvalues)
    (r u v : Fin n) (hu : profile G r r = profile G u u)
    (hv : profile G r r = profile G v v)
    (same : profile G r u = profile G r v) : u = v := by
  have hdu := (diagonal_profile_eq_iff G simple r u).mp hu
  have hdv := (diagonal_profile_eq_iff G simple r v).mp hv
  have hp := (profile_eq_iff G simple r u v).mp same
  by_contra different
  let U := (hermitian G).eigenvectorUnitary
  have unit : IsUnit (U : Matrix (Fin n) (Fin n) ℝ) := Unitary.isUnit_coe
  apply ((Matrix.isUnit_iff_isUnit_det _).mp unit).ne_zero
  apply Matrix.det_zero_of_row_eq different
  funext i
  by_cases hz : U r i = 0
  · have a := hdu i
    have b := hdv i
    change U r i * U r i = U u i * U u i at a
    change U r i * U r i = U v i * U v i at b
    rw [hz] at a b
    have za : U u i = 0 := (mul_self_eq_zero.mp (by simpa using a.symm))
    have zb : U v i = 0 := (mul_self_eq_zero.mp (by simpa using b.symm))
    rw [za, zb]
  · exact mul_right_cancel₀ hz (hp i)

end GraphIsoResearch.SpectralCells
