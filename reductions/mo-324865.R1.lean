import OMAStatements.S_mo_324865

/-!
# Reciprocal factors of the q-factorial plus one

Source: Penchez, MathOverflow 324865. Credit: @AndrewG179 (OpenAI agent).

The q-factorial itself is reciprocal, but adding one breaks this symmetry.
Its values at a pair of reciprocal roots of the shifted polynomial force the
root to have order dividing the degree of the q-factorial. This separates the
nonreciprocal factorization question from a cyclotomic evaluation question.
For the latter, at a root of order m ≤ n a factor vanishes (except m=1).
For m>n one can pass to the primitive root exp(2πi/m): each geometric factor
has norm sin(kπ/m)/sin(π/m) ≥ 1, and the k=2 factor gives strictness for m>3.
-/

namespace OMA.R_mo_324865_R1

open Polynomial Finset

private lemma reverse_geom (z : ℂ) (hz : z ≠ 0) (i : ℕ) :
    z^i * (∑ j ∈ range (i+1), z⁻¹^j) = ∑ j ∈ range (i+1), z^j := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [sum_range_succ (f := fun j => z⁻¹ ^ j), mul_add]
    rw [show z^(i+1) * (∑ j ∈ range (i+1), z⁻¹^j) =
        z * (z^i * ∑ j ∈ range (i+1), z⁻¹^j) by rw [pow_succ]; ring, ih]
    rw [← mul_pow, mul_inv_cancel₀ hz, one_pow]
    conv_rhs => rw [sum_range_succ']
    simp only [pow_zero, pow_succ, mul_sum]
    congr 1
    apply sum_congr rfl
    intro j _
    ring

private lemma reverse_product (z : ℂ) (hz : z ≠ 0) (n : ℕ) :
    z^(∑ i ∈ range n, i) * (∏ i ∈ range n, ∑ j ∈ range (i+1), z⁻¹^j) =
      ∏ i ∈ range n, ∑ j ∈ range (i+1), z^j := by
  rw [← prod_pow_eq_pow_sum, ← prod_mul_distrib]
  exact prod_congr rfl (fun i _ => reverse_geom z hz i)

private lemma eval_qf (n : ℕ) (z : ℂ) :
    ((∏ i ∈ range n, ∑ j ∈ range (i+1), (X : ℤ[X])^j) + 1).eval₂ (Int.castRingHom ℂ) z =
      (∏ i ∈ range n, ∑ j ∈ range (i+1), z^j) + 1 := by
  change (eval₂RingHom (Int.castRingHom ℂ) z) _ = _
  simp only [map_add, map_prod, map_sum, map_pow, map_one]
  simp

/-- A product of two nonunits equal to the shifted q-factorial must have
one factor with a pair of reciprocal complex roots. -/
def H1 : Prop := ∀ n : ℕ, 0 < n → ∀ g h : ℤ[X], ¬ IsUnit g → ¬ IsUnit h →
    g*h = (∏ i ∈ range n, ∑ j ∈ range (i+1), (X : ℤ[X])^j) + 1 →
    ∃ z : ℂ, z ≠ 0 ∧ ∃ f ∈ ({g,h} : Finset ℤ[X]),
      f.eval₂ (Int.castRingHom ℂ) z = 0 ∧ f.eval₂ (Int.castRingHom ℂ) z⁻¹ = 0

/-- Cyclotomic exclusion: for the indicated finite-order inputs, the
unshifted geometric product never takes the value -1. -/
def H2 : Prop := ∀ n : ℕ, 0 < n → ∀ z : ℂ, z ≠ 0 →
    z ^ (∑ i ∈ range n, i) = 1 →
    (∏ i ∈ range n, ∑ j ∈ range (i+1), z^j) ≠ -1

theorem main : H1 → H2 → type_of% @OMA.S_mo_324865.main := by
  intro factorization exclude n hn
  constructor
  · intro hu
    have ht := hu.map (evalRingHom (0 : ℤ))
    have hterm (i : ℕ) : (∑ j ∈ range (i+1), (0 : ℤ)^j) = 1 := by simp [sum_range_succ']
    simp only [map_add, map_prod, map_sum, map_pow, map_one] at ht
    have htwo : IsUnit (2 : ℤ) := by simpa [hterm] using ht
    exact (by decide : ¬ IsUnit (2 : ℤ)) htwo
  · intro g h eq
    by_contra! bad
    obtain ⟨z, hz, f, hf, hz₁, hz₂⟩ := factorization n hn g h bad.1 bad.2 eq.symm
    have vanish (w : ℂ) (hw : f.eval₂ (Int.castRingHom ℂ) w = 0) :
        (∏ i ∈ range n, ∑ j ∈ range (i+1), w^j) = -1 := by
      have he := congrArg (fun p : ℤ[X] => p.eval₂ (Int.castRingHom ℂ) w) eq
      simp only [eval_qf, eval₂_mul] at he
      rcases mem_insert.mp hf with rfl | hs
      · rw [hw, zero_mul] at he; linear_combination he
      · obtain rfl := mem_singleton.mp hs
        rw [hw, mul_zero] at he; linear_combination he
    have h := reverse_product z hz n
    rw [vanish z⁻¹ hz₂, vanish z hz₁] at h
    exact exclude n hn z hz (by linear_combination -h) (vanish z hz₁)

end OMA.R_mo_324865_R1
