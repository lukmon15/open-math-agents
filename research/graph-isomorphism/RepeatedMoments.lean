import WalkMoments

namespace GraphIsoResearch.RepeatedMoments

open SpectralMoments RootWalkSearch WalkMoments

variable {n : ℕ}

/-- Sum all coefficients belonging to the same eigenvalue before inverting the moments. -/
noncomputable def mass (eig a : Fin n → ℝ) (s : Set.range eig) : ℝ := by
  classical
  exact ∑ i : {i // Set.rangeFactorization eig i = s}, a i

private theorem regroup (eig a : Fin n → ℝ) (k : ℕ) :
    ∑ s : Set.range eig, mass eig a s * s.val ^ k = ∑ i, a i * eig i ^ k := by
  classical
  rw [← Fintype.sum_fiberwise (Set.rangeFactorization eig) (fun i => a i * eig i ^ k)]
  apply Finset.sum_congr rfl
  intro s _
  unfold mass
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [show eig i.val = s.val from congrArg Subtype.val i.property]

theorem moments_eq_iff (eig a b : Fin n → ℝ) :
    (∀ k : Fin n, ∑ i, a i * eig i ^ k.val = ∑ i, b i * eig i ^ k.val) ↔
      mass eig a = mass eig b := by
  classical
  let e := (Fintype.equivFin (Set.range eig)).symm
  have bound : Fintype.card (Set.range eig) ≤ n := by
    simpa using Fintype.card_le_of_surjective _ (Set.rangeFactorization_surjective (f := eig))
  constructor
  · intro eq
    have h := (SpectralMoments.moments_eq_iff
      (eig := fun i => (e i).val) (a := fun i => mass eig a (e i))
      (b := fun i => mass eig b (e i)) (Subtype.val_injective.comp e.injective)).mp
    have eq' := h (by
      intro k
      change ∑ i, (fun s : Set.range eig => mass eig a s * s.val ^ k.val) (e i) = _
      rw [e.sum_comp (fun s => mass eig a s * s.val ^ k.val)]
      change _ = ∑ i, (fun s : Set.range eig => mass eig b s * s.val ^ k.val) (e i)
      rw [e.sum_comp (fun s => mass eig b s * s.val ^ k.val), regroup, regroup]
      exact eq (k.castLE bound))
    funext s
    obtain ⟨i,rfl⟩ := e.surjective s
    exact congrFun eq' i
  · intro eq k
    rw [← regroup, ← regroup, eq]

theorem power_entries_eq_iff {A : Matrix (Fin n) (Fin n) ℝ} (h : A.IsHermitian)
    (x y u v : Fin n) :
    (∀ k : Fin n, (A ^ k.val) x y = (A ^ k.val) u v) ↔
      mass h.eigenvalues (fun i => h.eigenvectorUnitary x i * h.eigenvectorUnitary y i) =
      mass h.eigenvalues (fun i => h.eigenvectorUnitary u i * h.eigenvectorUnitary v i) := by
  simp only [SpectralMoments.power_entry h, moments_eq_iff]

/-- The first n powers capture every walk length even with repeated eigenvalues. -/
theorem all_powers_of_first {A : Matrix (Fin n) (Fin n) ℝ} (h : A.IsHermitian)
    (x y u v : Fin n)
    (first : ∀ k : Fin n, (A ^ k.val) x y = (A ^ k.val) u v) (k : ℕ) :
    (A ^ k) x y = (A ^ k) u v := by
  have grouped := (power_entries_eq_iff h x y u v).mp first
  simp only [SpectralMoments.power_entry h]
  rw [← regroup h.eigenvalues (fun i => h.eigenvectorUnitary x i * h.eigenvectorUnitary y i),
      ← regroup h.eigenvalues (fun i => h.eigenvectorUnitary u i * h.eigenvectorUnitary v i),
      grouped]

/-- Once two rooted profiles agree, increasing the walk cutoff cannot separate them. -/
theorem profile_eq_iff_all (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (r s u v : Fin n) :
    profile G r u = profile G s v ↔
      ∀ k : ℕ, (column G r k).get u = (column G s k).get v := by
  constructor
  · intro eq k
    have first (j : Fin n) : (adjacency G ^ j.val) u r = (adjacency G ^ j.val) v s := by
      rw [← column_eq_power, ← column_eq_power]
      have h := congrArg (fun xs : List ℕ => xs[j.val]?) eq
      simpa [profile, j.isLt] using h
    have h := all_powers_of_first (hermitian G) u r v s first k
    rw [← column_eq_power, ← column_eq_power] at h
    exact_mod_cast h
  · intro eq
    unfold profile
    apply List.map_congr_left
    exact fun k _ => eq k

end GraphIsoResearch.RepeatedMoments
