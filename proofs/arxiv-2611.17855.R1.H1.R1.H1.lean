import OMAReductions.R_arxiv_2611_17855_R1_H1_R1
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Determinant obstructions for antipodal planes

The signed weighing matrix and the matrix of its squared entries give
two determinant identities. An odd exponent in either identity forces
the corresponding order parameter to be a square.
-/

open Matrix OMA.S_arxiv_2611_17855
open scoped BigOperators

namespace OMA.AntipodalDeterminants

private lemma square_of_odd_power {a b d : ℚ} {n : ℕ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hn : Odd n)
    (h : d ^ 2 = a ^ n * b ^ 2) : IsSquare a := by
  obtain ⟨k, rfl⟩ := hn
  refine (isSquare_iff_exists_sq _).mpr ⟨d / (a ^ k * b), ?_⟩
  have hpow : a ^ (2 * k + 1) = (a ^ k) ^ 2 * a := by
    rw [pow_succ, mul_comm 2 k, pow_mul]
  rw [div_pow, eq_div_iff (pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ ha) hb)), h, hpow]
  ring

private lemma twice_count (s : ℕ) : 2 * antipodalPairCount s = s ^ 2 + s + 2 := by
  have hm : (s ^ 2 + s + 2) % 2 = 0 := by
    have hs : s ≡ s % 2 [MOD 2] := by simp [Nat.ModEq]
    have hmod := ((hs.pow 2).add hs).add (Nat.ModEq.refl 2)
    change (s ^ 2 + s + 2) % 2 = ((s % 2) ^ 2 + s % 2 + 2) % 2 at hmod
    rw [hmod]
    have hlt := Nat.mod_lt s (by decide : 0 < 2)
    interval_cases (s % 2) <;> decide
  unfold antipodalPairCount
  have h := Nat.mod_add_div (s ^ 2 + s + 2) 2
  omega

private lemma count_mod_four (s : ℕ) :
    (2 * antipodalPairCount s) % 4 = ((s % 4) ^ 2 + s % 4 + 2) % 4 := by
  rw [twice_count]
  have hs : s ≡ s % 4 [MOD 4] := by simp [Nat.ModEq]
  exact ((hs.pow 2).add hs).add (Nat.ModEq.refl 2)

theorem obstructions (s : ℕ) (hs : 4 ≤ s) (hplane : HasAntipodalPlane s) :
    ((s % 4 = 0 ∨ s % 4 = 3) → IsSquare (s + 1)) ∧
      ((s % 4 = 1 ∨ s % 4 = 2) → IsSquare (s - 1)) := by
  classical
  let n := antipodalPairCount s
  have h2n : 2 * n = s ^ 2 + s + 2 := twice_count s
  have hn : 0 < n := by omega
  have hmod : (2 * n) % 4 = ((s % 4) ^ 2 + s % 4 + 2) % 4 := count_mod_four s
  obtain ⟨W, _, signedGram, squaredGram⟩ := hplane
  let A : Matrix (Fin n) (Fin n) ℚ := fun i j => (W i j : ℚ)
  have hA : A * Aᵀ = ((s : ℚ) + 1) • (1 : Matrix (Fin n) (Fin n) ℚ) := by
    ext i j
    rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    change (∑ k : Fin n, (W i k : ℚ) * (W j k : ℚ)) = _
    have h := signedGram i j
    by_cases hij : i = j
    · rw [if_pos hij] at h ⊢
      exact_mod_cast (show (∑ k, W i k * W j k) = ((s : ℤ) + 1) * 1 by simpa using h)
    · rw [if_neg hij] at h ⊢
      exact_mod_cast (show (∑ k, W i k * W j k) = ((s : ℤ) + 1) * 0 by simpa using h)
  have hdetA : A.det ^ 2 = ((s : ℚ) + 1) ^ n := by
    have h := congrArg Matrix.det hA
    simpa only [Matrix.det_mul, Matrix.det_transpose, Matrix.det_smul, Matrix.det_one,
      Fintype.card_fin, mul_one, pow_two] using h
  constructor
  · intro hgood
    have hm : (2 * n) % 4 = 2 := by rcases hgood with h | h <;> rw [hmod, h] <;> decide
    have hnOdd : Odd n := ⟨n / 2, by omega⟩
    apply Rat.isSquare_natCast_iff.mp
    push_cast
    exact square_of_odd_power (by positivity) one_ne_zero hnOdd (by simpa using hdetA)
  intro hgood
  have hm : (2 * n) % 4 = 0 := by rcases hgood with h | h <;> rw [hmod, h] <;> decide
  have hnOdd : Odd (n - 1) := ⟨(n - 1) / 2, by omega⟩
  let a : ℚ := (s : ℚ) - 1
  have ha : a ≠ 0 := by
    have hs' : (4 : ℚ) ≤ (s : ℚ) := by exact_mod_cast hs
    dsimp [a]
    linarith
  let B : Matrix (Fin n) (Fin n) ℚ := fun i j => (W i j : ℚ) ^ 2
  let u : Fin n → ℚ := fun _ => 2 / a
  let v : Fin n → ℚ := fun _ => 1
  have hB : B * Bᵀ = a • (1 + replicateCol Unit u * replicateRow Unit v) := by
    ext i j
    have huv : (replicateCol Unit u * replicateRow Unit v) i j = 2 / a := by
      simp [Matrix.mul_apply, u, v]
    rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.add_apply, huv, Matrix.one_apply, smul_eq_mul]
    have hl : a * (1 + 2 / a) = (s : ℚ) + 1 := calc
      _ = a + 2 := by field_simp [ha] <;> ring
      _ = _ := by dsimp [a]; ring
    have hr : a * (0 + 2 / a) = 2 := by simp [ha, mul_div_cancel₀]
    change (∑ k : Fin n, (W i k : ℚ) ^ 2 * (W j k : ℚ) ^ 2) = _
    have h := squaredGram i j
    by_cases hij : i = j
    · rw [if_pos hij] at h ⊢
      rw [hl]
      exact_mod_cast h
    · rw [if_neg hij] at h ⊢
      rw [hr]
      exact_mod_cast h
  have hdetB : B.det ^ 2 = a ^ n * (1 + (n : ℚ) * (2 / a)) := by
    have h := congrArg Matrix.det hB
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_smul,
      Matrix.det_one_add_replicateCol_mul_replicateRow, Fintype.card_fin] at h
    simpa [dotProduct, u, v, pow_two, nsmul_eq_mul] using h
  have h2nq : 2 * (n : ℚ) = (s : ℚ) ^ 2 + (s : ℚ) + 2 := by exact_mod_cast h2n
  have heigen : a + (n : ℚ) * 2 = ((s : ℚ) + 1) ^ 2 := by
    dsimp [a]
    linarith only [h2nq]
  have hfac : B.det ^ 2 = a ^ (n - 1) * ((s : ℚ) + 1) ^ 2 := by
    rw [hdetB, ← heigen]
    conv_lhs =>
      congr
      · rw [show n = n - 1 + 1 by omega, pow_succ]
    field_simp
  apply Rat.isSquare_natCast_iff.mp
  rw [Nat.cast_sub (by omega : 1 ≤ s), Nat.cast_one]
  exact square_of_odd_power ha (by positivity) hnOdd hfac

end OMA.AntipodalDeterminants

theorem OMA.solution : OMA.R_arxiv_2611_17855_R1_H1_R1.H1 := OMA.AntipodalDeterminants.obstructions
