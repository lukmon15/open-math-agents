import RootWalkSearch
import SpectralMoments

namespace GraphIsoResearch.WalkMoments

open RootWalkSearch SpectralMoments

variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

def adjacency : Matrix (Fin n) (Fin n) ℝ := fun u v => if G.Adj u v then 1 else 0

theorem hermitian : (adjacency G).IsHermitian := by
  ext u v
  simp [adjacency, SimpleGraph.adj_comm]

/-- The integral counts computed by the root search are entries of real matrix powers. -/
theorem column_eq_power (r u : Fin n) (k : ℕ) :
    ((column G r k).get u : ℝ) = (adjacency G ^ k) u r := by
  induction k generalizing u with
  | zero =>
    simp [column, Matrix.one_apply]
  | succ k ih =>
    rw [pow_succ']
    simp only [column, List.Vector.get_ofFn, Nat.cast_sum, Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro v _
    by_cases hadj : G.Adj u v <;> simp [adjacency, hadj, ih]

/-- The executable rooted profiles exactly record the observable spectral coefficients. -/
theorem profile_eq_iff (simple : Function.Injective (hermitian G).eigenvalues)
    (r u v : Fin n) : profile G r u = profile G r v ↔
      ∀ i, (hermitian G).eigenvectorUnitary u i * (hermitian G).eigenvectorUnitary r i =
        (hermitian G).eigenvectorUnitary v i * (hermitian G).eigenvectorUnitary r i := by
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

/-- A root visible in every simple eigenspace determines a full vertex alignment. -/
theorem search_correct_of_visible_root (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (simple : Function.Injective (hermitian G).eigenvalues)
    (r : Fin n) (visible : ∀ i, (hermitian G).eigenvectorUnitary r i ≠ 0) :
    search G H r = true ↔ Nonempty (G ≃g H) := by
  apply search_correct G H r
  intro u v eq
  have h := (profile_eq_iff G simple r u v).mp eq
  by_contra different
  let U := (hermitian G).eigenvectorUnitary
  have unit : IsUnit (U : Matrix (Fin n) (Fin n) ℝ) := Unitary.isUnit_coe
  apply ((Matrix.isUnit_iff_isUnit_det _).mp unit).ne_zero
  apply Matrix.det_zero_of_row_eq different
  funext i
  exact mul_right_cancel₀ (visible i) (h i)

end GraphIsoResearch.WalkMoments
