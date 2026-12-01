import OMAReductions.R_Erdos124_erdos124_ne_zero_R1

-- Step Erdos124.erdos124.ne_zero.R1.H1
-- Credit: @xor2k

open Filter
open scoped Pointwise

private lemma finset_sum_mem_pointwise {D : Finset ℕ} {S : ℕ → Set ℕ} {g : ℕ → ℕ}
    (hg : ∀ d ∈ D, g d ∈ S d) :
    ∑ d ∈ D, g d ∈ ∑ d ∈ D, S d := by
  classical
  induction D using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact Set.add_mem_add (hg a (Finset.mem_insert_self a s))
      (ih (fun d hd => hg d (Finset.mem_insert_of_mem hd)))

theorem OMA.solution : OMA.R_Erdos124_erdos124_ne_zero_R1.H1 := by
  intro h k hk D hD3 hsum hgcd
  have hk1 : 1 ≤ k := Nat.succ_le_of_lt (Nat.pos_of_ne_zero hk)
  have hDcard : 2 ≤ D.card := by
    by_contra hlt
    have hle1 : D.card ≤ 1 := by omega
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
    · rw [Finset.card_eq_zero.mp h0, Finset.sum_empty] at hsum
      norm_num at hsum
    · obtain ⟨d, rfl⟩ := Finset.card_eq_one.mp h1
      rw [Finset.sum_singleton] at hsum
      have hd3 : (3 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hD3 d (Finset.mem_singleton_self d)
      have hpos : (0 : ℚ) < (d : ℚ) - 1 := by linarith
      have hinv : ((d : ℚ) - 1)⁻¹ ≤ 1 / 2 := by
        rw [inv_le_comm₀ hpos (by norm_num : (0 : ℚ) < 1 / 2)]
        linarith
      linarith
  have hcleared : (∏ d ∈ D, (d - 1)) ≤ (∑ d ∈ D, ∏ e ∈ D.erase d, (e - 1)) := by
    have hPpos : (0 : ℚ) < ∏ d ∈ D, ((d - 1 : ℕ) : ℚ) :=
      Finset.prod_pos fun d hd => by
        have := hD3 d hd
        exact_mod_cast (by omega : 0 < d - 1)
    have hmul : (∏ d ∈ D, ((d - 1 : ℕ) : ℚ)) * 1 ≤
        (∏ d ∈ D, ((d - 1 : ℕ) : ℚ)) * ∑ d ∈ D, ((d : ℚ) - 1)⁻¹ :=
      mul_le_mul_of_nonneg_left hsum (le_of_lt hPpos)
    rw [mul_one, Finset.mul_sum] at hmul
    have hterm : ∀ d ∈ D, (∏ e ∈ D, ((e - 1 : ℕ) : ℚ)) * ((d : ℚ) - 1)⁻¹ =
        ∏ e ∈ D.erase d, ((e - 1 : ℕ) : ℚ) := by
      intro d hd
      have hd3 : 3 ≤ d := hD3 d hd
      have hdcast : ((d - 1 : ℕ) : ℚ) = (d : ℚ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
      have hdne : (d : ℚ) - 1 ≠ 0 := by
        rw [← hdcast]
        exact_mod_cast (by omega : d - 1 ≠ 0)
      rw [← Finset.prod_erase_mul D _ hd, hdcast, mul_assoc, mul_inv_cancel₀ hdne, mul_one]
    rw [Finset.sum_congr rfl hterm] at hmul
    exact_mod_cast hmul
  obtain ⟨N, hN⟩ := h k hk1 D hDcard hD3 hcleared hgcd
  filter_upwards [eventually_ge_atTop N] with n hn
  obtain ⟨f, hf⟩ := hN n hn
  rw [← hf]
  refine finset_sum_mem_pointwise fun d hd => ?_
  refine ⟨(f d).image (fun j => k + j), ?_, ?_⟩
  · intro i hi
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
    omega
  · rw [Finset.sum_image (fun a _ b _ hab => by omega), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pow_add]
