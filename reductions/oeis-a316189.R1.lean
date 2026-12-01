import OMAStatements.S_oeis_a316189

/-! The decimal conjecture of Michel Lagneau (OEIS A316189) reduces to two finite rational inequalities. The lower one can use individual prime certificates. For the upper one, sieving with any sound compositeness witnesses gives an overestimate. Beyond the truncation only the residue class 4 modulo 10 contributes, and its entire tail is dominated by a telescoping series. -/
namespace OMA.R_oeis_a316189_R1
open OMA.S_oeis_a316189

private theorem nonneg (m : ℕ) : 0 ≤ term m := by unfold term; split_ifs <;> positivity

private theorem conv : Summable term := by
  have h := (Real.summable_one_div_nat_pow.2 (by decide : 1 < 2)).mul_left (2 : ℝ)
  refine Summable.of_nonneg_of_le nonneg (fun n => ?_) h
  by_cases hn : n = 0
  · subst n; norm_num [term]
  · have hn' : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    unfold term
    split_ifs
    · have ha : 1 / ((n : ℝ)^2 + 1) ≤ 1 / (n : ℝ)^2 := one_div_le_one_div_of_le (by positivity) (by linarith)
      have hb : 1 / (((n : ℝ) + 2)^2 + 1) ≤ 1 / (n : ℝ)^2 := one_div_le_one_div_of_le (by positivity) (by nlinarith)
      linarith
    · positivity

private theorem partial_exact (N : ℕ) :
    Rat.cast (K := ℝ) (∑ m ∈ (Finset.range N).filter (fun m => (m^2+1).Prime ∧ ((m+2)^2+1).Prime), (1/((m:ℚ)^2+1)+1/(((m:ℚ)+2)^2+1))) = ∑ m ∈ Finset.range N, term m := by
  rw [Finset.sum_filter]
  push_cast
  apply Finset.sum_congr rfl
  intro m hm
  unfold term
  split_ifs <;> simp

private theorem single_step (k : ℕ) : term (10*k+4+300000000) ≤
    (1/50:ℝ)*(1/(29999999+(k:ℝ))-1/(30000000+(k:ℝ))) := by
  set A : ℝ := 30000000 + (k:ℝ)
  have ha : 1 < A := by dsimp [A]; linarith [Nat.cast_nonneg (α:=ℝ) k]
  have hz : 29999999+(k:ℝ) = A-1 := by dsimp [A]; ring
  rw [hz]; unfold term; split_ifs
  · push_cast
    have eq : 10*(k:ℝ)+4+300000000 = 10*A+4 := by dsimp [A]; ring
    rw [eq]
    have pos : 0 < (10*A)^2 := by positivity
    have h1 := one_div_le_one_div_of_le pos (show (10*A)^2 ≤ (10*A+4)^2+1 by nlinarith)
    have h2 := one_div_le_one_div_of_le pos (show (10*A)^2 ≤ (10*A+4+2)^2+1 by nlinarith)
    refine (add_le_add h1 h2).trans ?_
    have hA : 0 < A := by linarith
    have hB : 0 < A-1 := by linarith
    field_simp <;> nlinarith [sq_nonneg A]
  · have hA : 0 < A-1 := by linarith
    have h := one_div_le_one_div_of_le hA (show A-1 ≤ A by linarith)
    linarith

namespace A316189Support

private lemma no2 {n : ℕ} (hn : 2 < n) (k : ℕ) (hk : n = 10*k+2) : ¬ (n^2+1).Prime := by
  apply Nat.not_prime_of_dvd_of_lt (h2 := (by decide : 2 ≤ 5))
  · refine ⟨20*k^2+8*k+1, ?_⟩
    rw [hk]
    ring
  · nlinarith

private lemma no8 {n : ℕ} (hn : 2 < n) (k : ℕ) (hk : n = 10*k+8) : ¬ (n^2+1).Prime := by
  apply Nat.not_prime_of_dvd_of_lt (h2 := (by decide : 2 ≤ 5))
  · refine ⟨20*k^2+32*k+13, ?_⟩
    rw [hk]
    ring
  · nlinarith

theorem necessary {n : ℕ} (hn : 2<n) (hp : (n^2+1).Prime) (hq : ((n+2)^2+1).Prime) : n%10=4 := by
  by_contra h
  have he : n % 2 = 0 := by
    by_contra hodd
    have hr : n = 2*(n/2)+1 := by omega
    have hd : 2 ∣ n^2+1 := by
      refine ⟨2*(n/2)^2+2*(n/2)+1, ?_⟩
      conv_lhs => rw [hr]
      ring
    exact (Nat.not_prime_of_dvd_of_lt hd (by decide) (by nlinarith)) hp
  have hc : n=10*(n/10) ∨ n=10*(n/10)+2 ∨ n=10*(n/10)+6 ∨ n=10*(n/10)+8 := by omega
  rcases hc with h0|h2|h6|h8
  · exact no2 (by omega) (n/10) (show n+2=10*(n/10)+2 by omega) hq
  · exact no2 hn (n/10) h2 hp
  · exact no8 (by omega) (n/10) (show n+2=10*(n/10)+8 by omega) hq
  · exact no8 hn (n/10) h8 hp

end A316189Support

private theorem qeq {n : ℕ} (hn : 2<n) (h : n%10≠4) : term n=0 := by
  unfold term
  rw [if_neg (fun hc => h (A316189Support.necessary hn hc.1 hc.2))]


private theorem tail_bound : (∑' j : ℕ, term (j+300000000)) ≤ (1/50:ℝ)/29999999 := by
  have block (k : ℕ) : (∑ i ∈ Finset.range 10, term (10*k+i+300000000)) = term (10*k+4+300000000) := by
    apply Finset.sum_eq_single 4
    · intro i hi hi4
      simp only [Finset.mem_range] at hi
      apply qeq <;> omega
    · norm_num
  have partials (k : ℕ) : (∑ j ∈ Finset.range (10*k), term (j+300000000)) ≤
      (1/50:ℝ)*(1/29999999 - 1/(29999999+(k:ℝ))) := by
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [Nat.mul_succ, Finset.sum_range_add, block]
      push_cast
      rw [show (29999999:ℝ)+((k:ℝ)+1) = 30000000+k by ring]
      linarith [single_step k]
  have hs : Summable (fun j => term (j+300000000)) := (summable_nat_add_iff _).mpr conv
  apply le_of_tendsto' hs.hasSum.tendsto_sum_nat
  intro k
  have mono : (∑ j ∈ Finset.range k, term (j+300000000)) ≤ ∑ j ∈ Finset.range (10*k), term (j+300000000) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) (by intros; apply nonneg)
  refine (mono.trans (partials k)).trans ?_
  have hh : (0:ℝ) ≤ 1/(29999999+(k:ℝ)) := by positivity
  linarith

def H1 : Prop := (357745147/1000000000 : ℚ) ≤ ∑ m ∈ (Finset.range 21826615).filter (fun m => (m^2+1).Prime ∧ ((m+2)^2+1).Prime), (1/((m:ℚ)^2+1)+1/(((m:ℚ)+2)^2+1))

def H2 : Prop := (∑ m ∈ (Finset.range 300000000).filter (fun m => (m^2+1).Prime ∧ ((m+2)^2+1).Prime), (1/((m:ℚ)^2+1)+1/(((m:ℚ)+2)^2+1))) ≤ 35774514733/100000000000

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a316189.main := by
  intro h1 h2
  unfold H1 at h1; unfold H2 at h2
  have lo := (Rat.cast_le (K:=ℝ)).mpr h1
  have hi := (Rat.cast_le (K:=ℝ)).mpr h2
  rw [partial_exact] at lo hi
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at lo hi
  refine ⟨conv, lo.trans (conv.sum_le_tsum _ (fun i _ => nonneg i)), ?_⟩
  have splitS := conv.sum_add_tsum_nat_add 300000000
  linarith [tail_bound]

end OMA.R_oeis_a316189_R1
