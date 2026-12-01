import OMAStatements.S_mo_322491

/-!
Credit: @AndrewG179 (AI-assisted).
Source: Joseph O'Rourke, https://mathoverflow.net/questions/322491 ; the
relative-gap linearization follows the observation of Wojowu there.
The odd-indexed gaps have two separate roles. H1 controls the total quadratic
Taylor error, without signs. H2 asks only for first-order signed cancellation,
and uses ordinary partial sums, not unconditional summability.
-/
namespace OMA.R_mo_322491_R1
open Filter Real OMA.S_mo_322491
open scoped Topology

private lemma log_error (x : ℝ) (hx : 0 ≤ x) : |log (1+x) - x| ≤ x^2 := by
  have hp : 0 < 1+x := by linarith
  have hu := log_le_sub_one_of_pos hp
  have hl := log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [log_inv] at hl
  rw [abs_of_nonpos (show log (1+x) - x ≤ 0 by linarith)]
  calc
    -(log (1+x)-x) ≤ x-(1-(1+x)⁻¹) := by linarith
    _ = x^2 / (1+x) := by field_simp; ring
    _ ≤ x^2 := (div_le_iff₀ hp).mpr (by nlinarith [mul_nonneg (sq_nonneg x) hx])

def H1 : Prop := Summable (fun k : ℕ => ((q (2*k+1)-q (2*k))/q (2*k))^2)

def H2 : Prop :=
  let gap (k : ℕ) := (q (2*k+1)-q (2*k))/q (2*k)
  ∃ s : ℝ, Tendsto (fun n : ℕ => ∑ k ∈ Finset.range n, (if Even k then -1 else 1) * gap k) atTop (𝓝 s)

theorem main : H1 → H2 → type_of% @OMA.S_mo_322491.main := by
  let x := fun k : ℕ => (q (2*k+1)-q (2*k))/q (2*k)
  let sign := fun k : ℕ => if Even k then (-1 : ℝ) else 1
  intro hsq hs
  change Summable (fun k => x k ^ 2) at hsq
  change ∃ s : ℝ, Tendsto (fun n : ℕ => ∑ k ∈ Finset.range n, sign k * x k) atTop (𝓝 s) at hs
  obtain ⟨s, hs⟩ := hs
  have hp (n : ℕ) : 0 < q n := by
    unfold q
    exact_mod_cast (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime n).pos
  have hx (k : ℕ) : 0 ≤ x k := by
    apply div_nonneg _ (hp _).le
    apply sub_nonneg.mpr
    unfold q
    exact_mod_cast (Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self (2*k))).le
  let err := fun k : ℕ => sign k * (log (1+x k) - x k)
  have herr : Summable err := hsq.of_norm_bounded (fun k => by
    dsimp [err]
    rw [abs_mul]
    have hu : |sign k| = 1 := by by_cases he : Even k <;> simp [sign,he]
    rw [hu,one_mul]
    exact log_error _ (hx k))
  have factor_eq (k : ℕ) : exp (sign k * log (1+x k)) = factor k := by
    have hr : 1+x k = q (2*k+1)/q (2*k) := by dsimp [x]; field_simp [(hp _).ne']; ring
    rw [hr]
    by_cases he : Even k
    · simp [sign,he,factor,Real.exp_neg,Real.exp_log (div_pos (hp _) (hp _)),inv_div]
    · simp [sign,he,factor,Real.exp_log (div_pos (hp _) (hp _))]
  have ht : Tendsto (fun n : ℕ => ∑ k ∈ Finset.range n, sign k * log (1+x k)) atTop (𝓝 (s + ∑' k, err k)) := by
    convert hs.add herr.hasSum.tendsto_sum_nat using 1
    funext n
    change _ = _ + _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    dsimp [err]; ring
  refine ⟨exp (s + ∑' k, err k), Real.exp_pos _, ?_⟩
  have he := (Real.continuous_exp.tendsto _).comp ht
  change Tendsto (fun n : ℕ => exp (∑ k ∈ Finset.range n, sign k * log (1+x k))) _ _ at he
  simpa only [Real.exp_sum, factor_eq] using he

end OMA.R_mo_322491_R1
