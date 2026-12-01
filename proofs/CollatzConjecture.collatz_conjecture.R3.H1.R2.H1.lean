import OMAReductions.R_CollatzConjecture_collatz_conjecture_R3_H1_R2

/-! Terras's stopping-time theorem. In a block of length 2^k the weights 2^s sum to
3 ^ k, where s counts odd inputs in k accelerated steps. A seed that stays above its
starting value requires many odd inputs. The resulting exponential bound on each
sufficiently late block gives natural density zero. -/

open Finset Function
namespace TerrasDensity

def step (n : ℕ) := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

def oddCount : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, n => n % 2 + oddCount k (step n)

private theorem pair_sum (f : ℕ → ℕ) (n : ℕ) :
    ∑ i ∈ range (2 * n), f i = ∑ i ∈ range n, (f (2 * i) + f (2 * i + 1)) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.mul_succ, sum_range_succ, sum_range_succ, ih, sum_range_succ]; omega

private theorem lift_step (a x : ℕ) : step (a + 2 * x) =
    step a + (if a % 2 = 0 then 1 else 3) * x := by
  unfold step
  by_cases h : a % 2 = 0 <;> simp [Nat.add_mod, h] <;> omega

private theorem child_sum (k a d : ℕ) (hd : Odd d)
    (ih : ∀ b e : ℕ, Odd e → ∑ i ∈ range (2 ^ k), 2 ^ oddCount k (b + e * i) = 3 ^ k) :
    ∑ i ∈ range (2 ^ k), 2 ^ oddCount (k + 1) (a + 2 * (d * i)) = 2 ^ (a % 2) * 3 ^ k := by
  let e := if a % 2 = 0 then d else 3 * d
  have he : Odd e := by
    unfold e
    split
    · exact hd
    · exact (by decide : Odd 3).mul hd
  have eqn (i : ℕ) : 2 ^ oddCount (k + 1) (a + 2 * (d * i)) = 2 ^ (a % 2) * 2 ^ oddCount k (step a + e * i) := by
    simp only [oddCount, lift_step, Nat.add_mul_mod_self_left, pow_add]
    by_cases h : a % 2 = 0 <;> simp [e, h, Nat.mul_assoc]
  simp_rw [eqn]
  rw [← mul_sum, ih _ _ he]

/-- Splitting the progression into its even and odd positions gives two odd-step
progressions. Their weights acquire factors 1 and 2, respectively, in some order. -/
private theorem parity_weight_sum (k b d : ℕ) (hd : Odd d) :
    ∑ i ∈ range (2 ^ k), 2 ^ oddCount k (b + d * i) = 3 ^ k := by
  induction k generalizing b d with
  | zero => simp [oddCount]
  | succ k ih =>
    rw [pow_succ', pair_sum, sum_add_distrib]
    have even_seed (i : ℕ) : b + d * (2 * i) = b + 2 * (d * i) := by ring
    have odd_seed (i : ℕ) : b + d * (2 * i + 1) = (b + d) + 2 * (d * i) := by ring
    simp_rw [even_seed, odd_seed]
    rw [child_sum k b d hd ih, child_sum k (b + d) d hd ih, pow_succ]
    obtain ⟨t, ht⟩ := hd
    rcases Nat.mod_two_eq_zero_or_one b with h | h
    · rw [h, show (b + d) % 2 = 1 by omega]; ring
    · rw [h, show (b + d) % 2 = 0 by omega]; ring


open CollatzConjecture

-- The two iterate lemmas are from @Twalways's original proof.
private lemma T_is_collatz_iter (n : ℕ) : ∃ s : ℕ, collatzStep^[s] n = step n := by
  unfold step
  by_cases h : n % 2 = 0
  · refine ⟨1, ?_⟩
    have he : Even n := Nat.even_iff.mpr h
    simp [collatzStep, he, h]
  · refine ⟨2, ?_⟩
    have ho : ¬ Even n := by rw [Nat.even_iff]; exact h
    have hs1 : collatzStep n = 3 * n + 1 := by simp [collatzStep, ho]
    have he1 : Even (3 * n + 1) := Nat.even_iff.mpr (by omega)
    have hs2 : collatzStep (3 * n + 1) = (3 * n + 1) / 2 := by simp [collatzStep, he1]
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply, hs1, hs2, if_neg h]

private lemma T_iter_is_collatz_iter (k : ℕ) : ∀ n : ℕ, ∃ s : ℕ, collatzStep^[s] n = step^[k] n := by
  induction k with
  | zero => intro n; exact ⟨0, rfl⟩
  | succ k ih =>
    intro n
    obtain ⟨s1, hs1⟩ := T_is_collatz_iter n
    obtain ⟨s2, hs2⟩ := ih (step n)
    refine ⟨s2 + s1, ?_⟩
    rw [Function.iterate_add_apply, hs1, hs2, Function.iterate_succ_apply]

private theorem oddCount_le (k n : ℕ) : oddCount k n ≤ k := by
  induction k generalizing n with
  | zero => simp [oddCount]
  | succ k ih => simp only [oddCount]; have := ih (step n); omega

private theorem height (k n : ℕ) :
    2 ^ k * (step^[k] n + 1) ≤ 3 ^ oddCount k n * n + 3 ^ k := by
  induction k generalizing n with
  | zero => simp [oddCount]
  | succ k ih =>
    have hs : 2 * step n ≤ 3 ^ (n % 2) * n + 1 := by
      rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [step, h] <;> omega
    have hpower := Nat.pow_le_pow_right (by decide : 0 < 3) (oddCount_le k (step n))
    rw [iterate_succ_apply, oddCount, pow_add (3 : ℕ), pow_succ (2 : ℕ) k, pow_succ (3 : ℕ) k]
    have hscaled := Nat.mul_le_mul_left 2 (ih (step n))
    have hfactor := Nat.mul_le_mul_left (3 ^ oddCount k (step n)) hs
    nlinarith only [hscaled, hfactor, hpower]

open Classical

private def exceptional (n : ℕ) := 2 ≤ n ∧ ∀ i : ℕ, n ≤ collatzStep^[i] n

private noncomputable def count (b len : ℕ) : ℕ :=
  ((range len).filter fun i => exceptional (b + i)).card

/-- Bound the exceptional starts in one block of length 2^(8*m). -/
private theorem exceptional_block (m b : ℕ) (hb : 3 ^ (8 * m) ≤ b) :
    count b (2 ^ (8 * m)) * 32 ^ m ≤ 6561 ^ m := by
  classical
  let E := (range (2 ^ (8 * m))).filter (fun i => exceptional (b + i))
  -- For a seed that never descends, the height bound forces at least 5m odd inputs.
  have weight (i : ℕ) (hi : i ∈ E) : 32 ^ m ≤ 2 ^ oddCount (8 * m) (b + i) := by
    let n := b + i
    let k := 8 * m
    obtain ⟨j, hj⟩ := T_iter_is_collatz_iter k n
    have hn : n ≤ step^[k] n := hj ▸ ((mem_filter.mp hi).2.2 j)
    have hc : 2 ^ k ≤ 3 ^ oddCount k n := by
      by_contra! h
      have h₁ := Nat.mul_le_mul_right n (Nat.succ_le_of_lt h)
      have h₂ := Nat.mul_le_mul_left (2 ^ k) (Nat.succ_le_succ hn)
      have h₃ := height k n
      have h₄ : 3 ^ k ≤ n := hb.trans (Nat.le_add_right _ _)
      have h₅ : 0 < 2 ^ k := by positivity
      nlinarith only [h₁, h₂, h₃, h₄, h₅]
    have hcount : 5 * m ≤ oddCount k n := by
      by_contra! h
      have hsmall := Nat.pow_lt_pow_right (by decide : 1 < 3) h
      have hgap := Nat.pow_le_pow_left (by decide : 3 ^ 5 ≤ 2 ^ 8) m
      rw [← pow_mul, ← pow_mul] at hgap
      exact (not_lt_of_ge hc) (hsmall.trans_le hgap)
    calc
      32 ^ m = 2 ^ (5 * m) := by rw [pow_mul]; norm_num
      _ ≤ _ := Nat.pow_le_pow_right (by decide) hcount
  change E.card * 32 ^ m ≤ _
  calc
    E.card * 32 ^ m = ∑ _i ∈ E, 32 ^ m := by simp
    _ ≤ ∑ i ∈ E, 2 ^ oddCount (8 * m) (b + i) := sum_le_sum weight
    _ ≤ ∑ i ∈ range (2 ^ (8 * m)), 2 ^ oddCount (8 * m) (b + i) :=
      sum_le_sum_of_subset (filter_subset _ _)
    _ = 3 ^ (8 * m) := by simpa only [one_mul] using parity_weight_sum (8 * m) b 1 (by decide)
    _ = 6561 ^ m := by rw [pow_mul]; norm_num

private theorem count_add (b x y : ℕ) : count b (x + y) = count b x + count (b + x) y := by
  simp only [count, card_filter, sum_range_add, Nat.add_assoc]

/-- Pick a block length with exceptional proportion at most 1/(2d). -/
private theorem choose_exponent (d : ℕ) : ∃ m : ℕ, 2 * d * 6561 ^ m ≤ 8192 ^ m := by
  refine ⟨4 * (2 * d), ?_⟩
  rw [pow_mul 6561 4, pow_mul 8192 4]
  calc
    _ ≤ 2 ^ (2 * d) * (6561 ^ 4) ^ (2 * d) :=
      Nat.mul_le_mul_right _ (Nat.lt_two_pow_self (n := 2 * d)).le
    _ = (2 * 6561 ^ 4) ^ (2 * d) := (mul_pow _ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_left (by decide : 2 * 6561 ^ 4 ≤ 8192 ^ 4) _

theorem density (d : ℕ) : ∃ N : ℕ, ∀ X ≥ N, d * count 0 X < X := by
  obtain ⟨m, hm⟩ := choose_exponent d
  let B := 2 ^ (8 * m)
  let C := 3 ^ (8 * m)
  have block (b : ℕ) (hb : C ≤ b) : 2 * d * count b B ≤ B := by
    have h : count b B * 32 ^ m ≤ 6561 ^ m := by
      exact exceptional_block m b hb
    have hB : B * 32 ^ m = 8192 ^ m := by
      unfold B
      rw [pow_mul, ← mul_pow]
      rfl
    apply (Nat.mul_le_mul_right_iff (show 0 < 32 ^ m by positivity)).mp
    calc
      2 * d * count b B * 32 ^ m = 2 * d * (count b B * 32 ^ m) := Nat.mul_assoc _ _ _
      _ ≤ 2 * d * 6561 ^ m := Nat.mul_le_mul_left _ h
      _ ≤ 8192 ^ m := hm
      _ = _ := hB.symm
  -- Count full blocks after C, allowing one extra block to cover the last partial one.
  have many (j : ℕ) : 2 * d * count C (j * B) ≤ j * B := by
    induction j with
    | zero => simp [count]
    | succ j ih =>
      rw [Nat.succ_mul j B, count_add, Nat.mul_add]
      exact Nat.add_le_add ih (block _ (Nat.le_add_right _ _))
  refine ⟨2 * d * C + B + 1, fun X hX => ?_⟩
  let j := X/B + 1
  have hpos : 0 < B := by dsimp [B]; positivity
  have hdiv := Nat.mod_add_div X B
  have hrem := Nat.mod_lt X hpos
  have hupper : X ≤ j * B ∧ j * B ≤ X + B := by
    dsimp [j]
    rw [Nat.succ_mul, Nat.mul_comm (X/B)]
    omega
  have hmono : count 0 X ≤ count 0 (C + j * B) := by
    apply card_le_card
    exact filter_subset_filter _ (range_mono (hupper.1.trans (Nat.le_add_left _ _)))
  have hC : count 0 C ≤ C := (card_filter_le _ _).trans_eq (card_range _)
  rw [count_add, Nat.zero_add] at hmono
  have htotal := Nat.mul_le_mul_left (2 * d) (hmono.trans (Nat.add_le_add_right hC _))
  rw [Nat.mul_add] at htotal
  have hmany := many j
  nlinarith only [hX, htotal, hmany, hupper.2]

end TerrasDensity

theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R2.H1 := by
  classical
  intro d _
  obtain ⟨N, hN⟩ := TerrasDensity.density d
  refine ⟨N, fun X hX => ?_⟩
  convert hN X hX using 3
  unfold TerrasDensity.count
  congr 1
  ext n
  rw [Finset.mem_filter, Finset.mem_filter]
  simp only [TerrasDensity.exceptional, Nat.zero_add]
