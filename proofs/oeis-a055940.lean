import OMAStatements.S_oeis_a055940

-- Problem: A055940: Counterbalanced numbers: Composite numbers k such that phi(k)/(sigma(k)-k) is an integer.
-- Upstream: formal-conjectures statements/oeis-a055940.lean:0 (declaration OMA.S_oeis_a055940.main)
-- Credit: @perturbedmuffin (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
--
-- Part (A) follows Banks and Luca, When the sum of aliquots divides the totient, Proc. Edinburgh Math. Soc. 50
-- (2007) 563-569, with f = 0. Counterbalanced n = p m (p > y prime, p not dividing m) have s(pm) dividing
-- (2 sigma(m) - m) phi(m), with at most K^2 + 2K distinct prime factors; the exceptional sets (smooth n, large square
-- divisors, many prime factors, p - 1 with many prime factors) are counted with Chebyshev's bound.

open Finset

namespace A055940


lemma sigma_prime {p : ℕ} (hp : p.Prime) : ArithmeticFunction.sigma 1 p = p + 1 := by
  have h := ArithmeticFunction.sigma_one_apply_prime_pow (i := 1) hp
  rw [pow_one] at h
  rw [h]
  simp [Finset.sum_range_succ, add_comm]

lemma coprime_of_not_dvd {p m : ℕ} (hp : p.Prime) (hpm : ¬ p ∣ m) : Nat.Coprime p m :=
  (Nat.Prime.coprime_iff_not_dvd hp).2 hpm

lemma sigma_mul_prime {p m : ℕ} (hp : p.Prime) (hpm : ¬ p ∣ m) :
    ArithmeticFunction.sigma 1 (p * m) = (p + 1) * ArithmeticFunction.sigma 1 m := by
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (coprime_of_not_dvd hp hpm),
    sigma_prime hp]

lemma totient_mul_prime {p m : ℕ} (hp : p.Prime) (hpm : ¬ p ∣ m) :
    Nat.totient (p * m) = (p - 1) * Nat.totient m := by
  rw [Nat.totient_mul (coprime_of_not_dvd hp hpm), Nat.totient_prime hp]

lemma le_sigma (m : ℕ) (hm : 1 ≤ m) : m ≤ ArithmeticFunction.sigma 1 m := by
  rw [ArithmeticFunction.sigma_one_apply]
  exact Finset.single_le_sum (f := fun d => d) (fun _ _ => Nat.zero_le _)
    (Nat.mem_divisors_self m (by omega))

lemma lt_sigma (m : ℕ) (hm : 2 ≤ m) : m < ArithmeticFunction.sigma 1 m := by
  rw [ArithmeticFunction.sigma_one_apply]
  have h1 : 1 ∈ m.divisors := Nat.one_mem_divisors.2 (by omega)
  have hm' : m ∈ m.divisors := Nat.mem_divisors_self m (by omega)
  have hne : (1 : ℕ) ≠ m := by omega
  have := Finset.sum_le_sum_of_subset_of_nonneg (f := fun d => d)
    (show ({1, m} : Finset ℕ) ⊆ m.divisors by
      intro d hd; rcases Finset.mem_insert.1 hd with h | h
      · rw [h]; exact h1
      · rw [Finset.mem_singleton.1 h]; exact hm')
    (fun _ _ _ => Nat.zero_le _)
  rw [Finset.sum_pair hne] at this
  omega

/-- Part (B). -/
theorem partB (m : ℕ) (hm : 1 ≤ m) (hp : (5 * m + 1).Prime) (hq : (20 * m + 13).Prime) :
    OMA.S_oeis_a055940.IsTerm ((5 * m + 1) * (20 * m + 13)) := by
  have hpq : ¬ (5 * m + 1) ∣ (20 * m + 13) := by
    intro h
    rcases (Nat.dvd_prime hq).1 h with h1 | h1 <;> omega
  refine ⟨?_, ?_, ?_⟩
  · nlinarith
  · exact Nat.not_prime_mul (by omega) (by omega)
  · rw [sigma_mul_prime hp hpq, sigma_prime hq, totient_mul_prime hp hpq, Nat.totient_prime hq]
    have e1 : (5 * m + 1 + 1) * (20 * m + 13 + 1) - (5 * m + 1) * (20 * m + 13) = 25 * m + 15 := by
      apply Nat.sub_eq_of_eq_add; ring
    have e2 : 5 * m + 1 - 1 = 5 * m := by omega
    have e3 : 20 * m + 13 - 1 = 20 * m + 12 := by omega
    rw [e1, e2, e3]
    exact ⟨4 * m, by ring⟩

/-- Part (C). -/
theorem partC (h : Set.Infinite {m : ℕ | (5 * m + 1).Prime ∧ (20 * m + 13).Prime}) :
    Set.Infinite {k : ℕ | OMA.S_oeis_a055940.IsTerm k} := by
  have hmono : StrictMono (fun m : ℕ => (5 * m + 1) * (20 * m + 13)) := by
    intro x y hxy
    show (5 * x + 1) * (20 * x + 13) < (5 * y + 1) * (20 * y + 13)
    nlinarith
  refine Set.Infinite.mono ?_ (h.image hmono.injective.injOn)
  rintro _ ⟨m, ⟨hp, hq⟩, rfl⟩
  have hm : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · subst h0; norm_num at hp
    · exact h0
  exact partB m hm hp hq

/-- The aliquot sum of `p * m`. -/
lemma aliquot_mul_prime {p m : ℕ} (hp : p.Prime) (hpm : ¬ p ∣ m) (hm : 1 ≤ m) :
    ArithmeticFunction.sigma 1 (p * m) - p * m =
      p * (ArithmeticFunction.sigma 1 m - m) + ArithmeticFunction.sigma 1 m := by
  rw [sigma_mul_prime hp hpm]
  have := le_sigma m hm
  have h2 : (p + 1) * ArithmeticFunction.sigma 1 m =
      p * (ArithmeticFunction.sigma 1 m - m) + ArithmeticFunction.sigma 1 m + p * m := by
    rw [Nat.mul_sub]
    have : p * m ≤ p * ArithmeticFunction.sigma 1 m := Nat.mul_le_mul_left p this
    rw [add_mul, one_mul]
    omega
  omega

/-- The key divisibility of Banks and Luca. -/
lemma aliquot_dvd {p m : ℕ} (hp : p.Prime) (hpm : ¬ p ∣ m) (hm : 1 ≤ m)
    (hdiv : ArithmeticFunction.sigma 1 (p * m) - p * m ∣ Nat.totient (p * m)) :
    ArithmeticFunction.sigma 1 (p * m) - p * m ∣
      (2 * ArithmeticFunction.sigma 1 m - m) * Nat.totient m := by
  rw [totient_mul_prime hp hpm] at hdiv
  obtain ⟨d₁, d₂, h1, h2, heq⟩ := exists_dvd_and_dvd_of_dvd_mul hdiv
  rw [heq]
  refine Nat.mul_dvd_mul ?_ h2
  have hs := aliquot_mul_prime hp hpm hm
  have hd1 : d₁ ∣ ArithmeticFunction.sigma 1 (p * m) - p * m := heq ▸ Dvd.intro d₂ rfl
  rw [hs] at hd1
  have hle := le_sigma m hm
  have hp1 : 1 ≤ p := hp.one_lt.le
  -- p * (σ - m) + σ = (p - 1) * (σ - m) + (2σ - m)
  have hsplit : p * (ArithmeticFunction.sigma 1 m - m) + ArithmeticFunction.sigma 1 m =
      (p - 1) * (ArithmeticFunction.sigma 1 m - m) + (2 * ArithmeticFunction.sigma 1 m - m) := by
    obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    rw [add_mul, one_mul]
    omega
  rw [hsplit] at hd1
  exact (Nat.dvd_add_right (Dvd.dvd.mul_right h1 _)).1 hd1




lemma pow_succ_ge (σ a : ℝ) (hσ : 0 ≤ σ) (ha : 0 ≤ a) (k : ℕ) :
    σ ^ (k + 1) + (k + 1) * a * σ ^ k ≤ (σ + a) ^ (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : σ ^ (k + 1) ≤ (σ + a) ^ (k + 1) := pow_le_pow_left₀ hσ (by linarith) _
    have h2 : 0 ≤ σ ^ k := pow_nonneg hσ k
    calc σ ^ (k + 1 + 1) + ((k + 1 : ℕ) + 1 : ℝ) * a * σ ^ (k + 1)
        = σ * (σ ^ (k + 1) + (k + 1) * a * σ ^ k) + a * σ ^ (k + 1) := by push_cast; ring
      _ ≤ σ * (σ + a) ^ (k + 1) + a * (σ + a) ^ (k + 1) := by gcongr
      _ = (σ + a) ^ (k + 1 + 1) := by ring

/-- Elementary symmetric sums are bounded by the power of the first power sum. -/
lemma esymm_le (a : ℕ → ℝ) (s : Finset ℕ) (ha : ∀ i ∈ s, 0 ≤ a i) (k : ℕ) :
    ∑ T ∈ s.powersetCard k, ∏ i ∈ T, a i ≤ (∑ i ∈ s, a i) ^ k / k.factorial := by
  induction s using Finset.induction_on generalizing k with
  | empty =>
    cases k with
    | zero => simp
    | succ k => rw [powersetCard_eq_empty.2 (by simp)]; simp
  | insert q s hq ih =>
    have ha' : ∀ i ∈ s, 0 ≤ a i := fun i hi => ha i (mem_insert_of_mem hi)
    have haq : 0 ≤ a q := ha q (mem_insert_self q s)
    have hσ : 0 ≤ ∑ i ∈ s, a i := sum_nonneg ha'
    cases k with
    | zero => simp
    | succ k =>
      have hdisj : Disjoint (s.powersetCard (k + 1)) ((s.powersetCard k).image (insert q)) := by
        rw [Finset.disjoint_left]
        intro T h1 h2
        rw [mem_image] at h2
        obtain ⟨T', -, rfl⟩ := h2
        exact hq ((mem_powersetCard.1 h1).1 (mem_insert_self q T'))
      have hinj : Set.InjOn (insert q) (s.powersetCard k : Set (Finset ℕ)) := by
        intro T₁ h₁ T₂ h₂ h
        have n1 : q ∉ T₁ := fun hh => hq ((mem_powersetCard.1 h₁).1 hh)
        have n2 : q ∉ T₂ := fun hh => hq ((mem_powersetCard.1 h₂).1 hh)
        rw [← erase_insert n1, ← erase_insert n2]
        exact congrArg (fun U => U.erase q) h
      rw [powersetCard_succ_insert hq, sum_union hdisj, sum_image hinj, sum_insert hq]
      have e : ∀ T ∈ s.powersetCard k, ∏ i ∈ insert q T, a i = a q * ∏ i ∈ T, a i := by
        intro T hT
        have : q ∉ T := fun h => hq ((mem_powersetCard.1 hT).1 h)
        rw [prod_insert this]
      rw [sum_congr rfl e, ← mul_sum]
      have i1 := ih ha' (k + 1)
      have i2 := ih ha' k
      have hb := pow_succ_ge (∑ i ∈ s, a i) (a q) hσ haq k
      have hf : ((k + 1).factorial : ℝ) = (k + 1) * k.factorial := by
        push_cast [Nat.factorial_succ]; ring
      have hkpos : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
      calc ∑ T ∈ s.powersetCard (k + 1), ∏ i ∈ T, a i + a q * ∑ T ∈ s.powersetCard k, ∏ i ∈ T, a i
          ≤ (∑ i ∈ s, a i) ^ (k + 1) / (k + 1).factorial +
              a q * ((∑ i ∈ s, a i) ^ k / k.factorial) :=
            add_le_add i1 (mul_le_mul_of_nonneg_left i2 haq)
        _ = ((∑ i ∈ s, a i) ^ (k + 1) + (k + 1) * a q * (∑ i ∈ s, a i) ^ k) /
              (k + 1).factorial := by
            rw [hf]; field_simp
        _ ≤ ((∑ i ∈ s, a i) + a q) ^ (k + 1) / (k + 1).factorial := by gcongr
        _ = (a q + ∑ i ∈ s, a i) ^ (k + 1) / (k + 1).factorial := by rw [add_comm]

/-- `S X` : the sum of the reciprocals of the primes up to `X`. -/
noncomputable def S (X : ℕ) : ℝ := ∑ p ∈ (Iic X).filter Nat.Prime, (1 : ℝ) / p

lemma S_nonneg (X : ℕ) : 0 ≤ S X := sum_nonneg (fun _ _ => by positivity)

lemma omega_cover (X k : ℕ) :
    (Ioc 0 X).filter (fun n => k ≤ n.primeFactors.card) ⊆
      (((Iic X).filter Nat.Prime).powersetCard k).biUnion
        (fun T => (Ioc 0 X).filter (fun n => (∏ p ∈ T, p) ∣ n)) := by
  intro n hn
  rw [mem_filter, mem_Ioc] at hn
  obtain ⟨T, hT, hTc⟩ := exists_subset_card_eq hn.2
  rw [mem_biUnion]
  refine ⟨T, ?_, ?_⟩
  · rw [mem_powersetCard]
    refine ⟨fun p hp => ?_, hTc⟩
    have hp' := hT hp
    rw [mem_filter, mem_Iic]
    exact ⟨(Nat.le_of_mem_primeFactors hp').trans hn.1.2, Nat.prime_of_mem_primeFactors hp'⟩
  · rw [mem_filter, mem_Ioc]
    exact ⟨hn.1, (prod_dvd_prod_of_subset T n.primeFactors (fun p => p) hT).trans
      (Nat.prod_primeFactors_dvd n)⟩

lemma prod_pos_of_primes (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime) : 0 < ∏ p ∈ T, p :=
  prod_pos (fun p hp => (hT p hp).pos)

lemma primes_of_mem (X k : ℕ) (T : Finset ℕ) (hT : T ∈ ((Iic X).filter Nat.Prime).powersetCard k) :
    ∀ p ∈ T, p.Prime := fun p hp => (mem_filter.1 ((mem_powersetCard.1 hT).1 hp)).2

lemma cast_div_prod_le (X : ℕ) (T : Finset ℕ) :
    ((X / ∏ p ∈ T, p : ℕ) : ℝ) ≤ X * ∏ p ∈ T, (1 : ℝ) / p := by
  calc ((X / ∏ p ∈ T, p : ℕ) : ℝ) ≤ (X : ℝ) / ((∏ p ∈ T, p : ℕ) : ℝ) := Nat.cast_div_le
    _ = X * ∏ p ∈ T, (1 : ℝ) / p := by
        rw [Nat.cast_prod, div_eq_mul_inv, ← prod_inv_distrib]
        simp [div_eq_mul_inv]

/-- Integers with at least `k` distinct prime factors. -/
lemma card_omega_ge (X k : ℕ) :
    (((Ioc 0 X).filter (fun n => k ≤ n.primeFactors.card)).card : ℝ) ≤
      X * (S X ^ k / k.factorial) := by
  classical
  set P := (Iic X).filter Nat.Prime
  have hc := (card_le_card (omega_cover X k)).trans card_biUnion_le
  calc (((Ioc 0 X).filter (fun n => k ≤ n.primeFactors.card)).card : ℝ)
      ≤ ∑ T ∈ P.powersetCard k, (((Ioc 0 X).filter (fun n => (∏ p ∈ T, p) ∣ n)).card : ℝ) := by
        exact_mod_cast hc
    _ = ∑ T ∈ P.powersetCard k, ((X / ∏ p ∈ T, p : ℕ) : ℝ) := by
        refine sum_congr rfl (fun T _ => ?_)
        rw [Nat.Ioc_filter_dvd_card_eq_div]
    _ ≤ ∑ T ∈ P.powersetCard k, (X : ℝ) * ∏ p ∈ T, (1 : ℝ) / p :=
        sum_le_sum (fun T _ => cast_div_prod_le X T)
    _ = X * ∑ T ∈ P.powersetCard k, ∏ p ∈ T, (1 : ℝ) / p := by rw [mul_sum]
    _ ≤ X * (S X ^ k / k.factorial) := by
        gcongr
        exact esymm_le _ _ (fun i _ => by positivity) k

/-- Harmonic sum up to `X`. -/
noncomputable def H (X : ℕ) : ℝ := ∑ r ∈ Ioc 0 X, (1 : ℝ) / r

lemma H_nonneg (X : ℕ) : 0 ≤ H X := sum_nonneg (fun _ _ => by positivity)

lemma sum_recip_dvd_le (X d : ℕ) (hd : 0 < d) :
    ∑ r ∈ (Ioc 0 X).filter (fun r => d ∣ r), (1 : ℝ) / r ≤ (1 / d) * H X := by
  have hsub : (Ioc 0 X).filter (fun r => d ∣ r) ⊆ (Ioc 0 X).image (fun j => d * j) := by
    intro r hr
    rw [mem_filter, mem_Ioc] at hr
    obtain ⟨⟨h0, hX⟩, ⟨j, rfl⟩⟩ := hr
    rw [mem_image]
    refine ⟨j, mem_Ioc.2 ⟨?_, ?_⟩, rfl⟩
    · rcases Nat.eq_zero_or_pos j with h | h
      · subst h; simp at h0
      · exact h
    · exact le_trans (Nat.le_mul_of_pos_left j hd) hX
  have hinj : Set.InjOn (fun j => d * j) (Ioc 0 X : Set ℕ) := by
    intro a _ b _ h
    exact Nat.eq_of_mul_eq_mul_left hd h
  calc ∑ r ∈ (Ioc 0 X).filter (fun r => d ∣ r), (1 : ℝ) / r
      ≤ ∑ r ∈ (Ioc 0 X).image (fun j => d * j), (1 : ℝ) / r :=
        sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ = ∑ j ∈ Ioc 0 X, (1 : ℝ) / ((d * j : ℕ) : ℝ) := sum_image hinj
    _ = (1 / d) * H X := by
        rw [H, mul_sum]
        refine sum_congr rfl (fun j _ => ?_)
        push_cast
        rw [one_div_mul_one_div]

lemma sum_biUnion_le' {ι : Type*} [DecidableEq ι] (s : Finset ι) (t : ι → Finset ℕ) (f : ℕ → ℝ)
    (hf : ∀ x, 0 ≤ f x) : ∑ x ∈ s.biUnion t, f x ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [biUnion_insert, sum_insert hi]
    have h0 : 0 ≤ ∑ x ∈ t i ∩ s.biUnion t, f x := sum_nonneg (fun x _ => hf x)
    have h1 := sum_union_inter (s₁ := t i) (s₂ := s.biUnion t) (f := f)
    linarith

/-- Reciprocal sum over integers with at least `k` distinct prime factors. -/
lemma recip_omega_ge (X k : ℕ) :
    ∑ r ∈ (Ioc 0 X).filter (fun n => k ≤ n.primeFactors.card), (1 : ℝ) / r ≤
      H X * (S X ^ k / k.factorial) := by
  classical
  set P := (Iic X).filter Nat.Prime
  calc ∑ r ∈ (Ioc 0 X).filter (fun n => k ≤ n.primeFactors.card), (1 : ℝ) / r
      ≤ ∑ r ∈ (P.powersetCard k).biUnion
          (fun T => (Ioc 0 X).filter (fun n => (∏ p ∈ T, p) ∣ n)), (1 : ℝ) / r :=
        sum_le_sum_of_subset_of_nonneg (omega_cover X k) (fun _ _ _ => by positivity)
    _ ≤ ∑ T ∈ P.powersetCard k, ∑ r ∈ (Ioc 0 X).filter (fun n => (∏ p ∈ T, p) ∣ n), (1 : ℝ) / r :=
        sum_biUnion_le' _ _ (fun r => (1 : ℝ) / r) (fun _ => by positivity)
    _ ≤ ∑ T ∈ P.powersetCard k, (1 / ((∏ p ∈ T, p : ℕ) : ℝ)) * H X := by
        refine sum_le_sum (fun T hT => ?_)
        exact sum_recip_dvd_le X _ (prod_pos_of_primes T (primes_of_mem X k T hT))
    _ = H X * ∑ T ∈ P.powersetCard k, ∏ p ∈ T, (1 : ℝ) / p := by
        rw [mul_sum]
        refine sum_congr rfl (fun T _ => ?_)
        rw [Nat.cast_prod, mul_comm]
        congr 1
        rw [one_div, ← prod_inv_distrib]
        simp [div_eq_mul_inv]
    _ ≤ H X * (S X ^ k / k.factorial) := by
        gcongr
        · exact H_nonneg X
        · exact esymm_le _ _ (fun i _ => by positivity) k

/-- Telescoping bound for the reciprocal squares. -/
lemma sum_inv_sq_le (M X : ℕ) (hM : 1 ≤ M) :
    ∑ b ∈ Ioc M X, (1 : ℝ) / ((b : ℝ) ^ 2) ≤ 1 / M := by
  have key : ∀ X : ℕ, M ≤ X → ∑ b ∈ Ioc M X, (1 : ℝ) / ((b : ℝ) ^ 2) ≤ 1 / M - 1 / X := by
    intro X hX
    induction X, hX using Nat.le_induction with
    | base => simp
    | succ n hn ih =>
      rw [sum_Ioc_succ_top hn]
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast le_trans hM hn
      have : (1 : ℝ) / ((((n + 1 : ℕ) : ℝ)) ^ 2) ≤ 1 / n - 1 / ((n + 1 : ℕ) : ℝ) := by
        push_cast
        rw [div_sub_div _ _ (by positivity) (by positivity)]
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      linarith
  rcases le_or_gt M X with h | h
  · have := key X h
    have : (0 : ℝ) ≤ 1 / X := by positivity
    linarith
  · rw [Ioc_eq_empty (by omega)]
    simp

open Classical in
/-- Integers divisible by the square of an integer above `B`. -/
lemma card_sq_dvd (X : ℕ) (B : ℝ) (hB : 1 ≤ B) :
    (((Ioc 0 X).filter (fun n => ∃ b : ℕ, B < b ∧ b ^ 2 ∣ n)).card : ℝ) ≤ 2 * X / B := by
  classical
  set M := ⌊B⌋₊
  have hM1 : 1 ≤ M := Nat.le_floor (by exact_mod_cast hB)
  have hMB : (M : ℝ) ≤ B := Nat.floor_le (by linarith)
  have hBM : B < M + 1 := Nat.lt_floor_add_one B
  have hsub : (Ioc 0 X).filter (fun n => ∃ b : ℕ, B < b ∧ b ^ 2 ∣ n) ⊆
      (Ioc M X).biUnion (fun b => (Ioc 0 X).filter (fun n => b ^ 2 ∣ n)) := by
    intro n hn
    rw [mem_filter, mem_Ioc] at hn
    obtain ⟨⟨h0, hX⟩, b, hBb, hbn⟩ := hn
    rw [mem_biUnion]
    have hb1 : M < b := by
      have : (M : ℝ) < b := lt_of_le_of_lt hMB hBb
      exact_mod_cast this
    have hbn' : b ≤ n := by
      have hb0 : 0 < b := by omega
      exact le_trans (Nat.le_self_pow (by norm_num) b) (Nat.le_of_dvd h0 hbn)
    exact ⟨b, mem_Ioc.2 ⟨hb1, le_trans hbn' hX⟩, mem_filter.2 ⟨mem_Ioc.2 ⟨h0, hX⟩, hbn⟩⟩
  have hc := (card_le_card hsub).trans card_biUnion_le
  calc (((Ioc 0 X).filter (fun n => ∃ b : ℕ, B < b ∧ b ^ 2 ∣ n)).card : ℝ)
      ≤ ∑ b ∈ Ioc M X, (((Ioc 0 X).filter (fun n => b ^ 2 ∣ n)).card : ℝ) := by exact_mod_cast hc
    _ = ∑ b ∈ Ioc M X, ((X / b ^ 2 : ℕ) : ℝ) := by
        refine sum_congr rfl (fun b _ => ?_)
        rw [Nat.Ioc_filter_dvd_card_eq_div]
    _ ≤ ∑ b ∈ Ioc M X, (X : ℝ) * (1 / ((b : ℝ) ^ 2)) := by
        refine sum_le_sum (fun b _ => ?_)
        calc ((X / b ^ 2 : ℕ) : ℝ) ≤ (X : ℝ) / ((b ^ 2 : ℕ) : ℝ) := Nat.cast_div_le
          _ = (X : ℝ) * (1 / ((b : ℝ) ^ 2)) := by push_cast; ring
    _ = X * ∑ b ∈ Ioc M X, (1 / ((b : ℝ) ^ 2)) := by rw [mul_sum]
    _ ≤ X * (1 / M) := by
        gcongr
        exact sum_inv_sq_le M X hM1
    _ ≤ 2 * X / B := by
        have hMpos : (0 : ℝ) < M := by exact_mod_cast hM1
        have hBpos : (0 : ℝ) < B := by linarith
        rw [mul_one_div, div_le_div_iff₀ hMpos hBpos]
        have hX0 : (0 : ℝ) ≤ X := Nat.cast_nonneg X
        have : B ≤ 2 * M := by
          have : (1 : ℝ) ≤ M := by exact_mod_cast hM1
          linarith
        nlinarith

lemma geom_le (W J : ℕ) : ∑ j ∈ range (J + 1), W ^ j ≤ (W + 1) ^ J := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [sum_range_succ, pow_succ (W + 1)]
    have : W ^ (J + 1) ≤ W * (W + 1) ^ J := by
      rw [pow_succ, mul_comm]
      exact Nat.mul_le_mul_left W (Nat.pow_le_pow_left (by omega) J)
    nlinarith

lemma card_subsets_le (S : Finset ℕ) (J : ℕ) :
    (S.powerset.filter (fun T => T.card ≤ J)).card ≤ (S.card + 1) ^ J := by
  have h : S.powerset.filter (fun T => T.card ≤ J) ⊆
      (range (J + 1)).biUnion (fun j => S.powersetCard j) := by
    intro T hT
    rw [mem_filter, mem_powerset] at hT
    rw [mem_biUnion]
    exact ⟨T.card, mem_range.2 (by omega), mem_powersetCard.2 ⟨hT.1, rfl⟩⟩
  calc _ ≤ _ := card_le_card h
    _ ≤ ∑ j ∈ range (J + 1), (S.powersetCard j).card := card_biUnion_le
    _ = ∑ j ∈ range (J + 1), S.card.choose j := by simp [card_powersetCard]
    _ ≤ ∑ j ∈ range (J + 1), S.card ^ j := sum_le_sum (fun j _ => Nat.choose_le_pow _ _)
    _ ≤ (S.card + 1) ^ J := geom_le _ _

lemma card_divisors_prod_pow (T : Finset ℕ) (hT : ∀ q ∈ T, q.Prime) (E : ℕ) :
    (∏ q ∈ T, q ^ E).divisors.card = (E + 1) ^ T.card := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert q T hq ih =>
    have hqp : q.Prime := hT q (mem_insert_self _ _)
    have hT' : ∀ r ∈ T, r.Prime := fun r hr => hT r (mem_insert_of_mem hr)
    have hcop : Nat.Coprime (q ^ E) (∏ r ∈ T, r ^ E) := by
      apply Nat.Coprime.pow_left
      rw [Nat.coprime_prod_right_iff]
      intro r hr
      apply Nat.Coprime.pow_right
      exact (Nat.coprime_primes hqp (hT' r hr)).2 (fun h => hq (h ▸ hr))
    rw [prod_insert hq, Nat.Coprime.card_divisors_mul hcop, Nat.divisors_prime_pow hqp, card_map,
      card_range, ih hT', card_insert_of_notMem hq, pow_succ, mul_comm]

lemma factorization_le_log {A q : ℕ} (hA : A ≠ 0) (hq : q.Prime) :
    A.factorization q ≤ Nat.log 2 A := by
  have h1 : q ^ A.factorization q ∣ A := Nat.ordProj_dvd A q
  have h2 : q ^ A.factorization q ≤ A := Nat.le_of_dvd (Nat.pos_of_ne_zero hA) h1
  have h3 : 2 ^ A.factorization q ≤ A := le_trans (Nat.pow_le_pow_left hq.two_le _) h2
  exact Nat.le_log_of_pow_le (by norm_num) h3

/-- Divisors with at most `J` distinct prime factors. -/
lemma card_divisors_omega_le (A J : ℕ) (hA : A ≠ 0) :
    (A.divisors.filter (fun d => d.primeFactors.card ≤ J)).card ≤
      ((A.primeFactors.card + 1) * (Nat.log 2 A + 1)) ^ J := by
  classical
  set E := Nat.log 2 A
  set 𝒯 := A.primeFactors.powerset.filter (fun T => T.card ≤ J)
  have hsub : A.divisors.filter (fun d => d.primeFactors.card ≤ J) ⊆
      𝒯.biUnion (fun T => (∏ q ∈ T, q ^ E).divisors) := by
    intro d hd
    rw [mem_filter, Nat.mem_divisors] at hd
    obtain ⟨⟨hdA, -⟩, hdJ⟩ := hd
    have hd0 : d ≠ 0 := fun h => hA (Nat.eq_zero_of_zero_dvd (h ▸ hdA))
    rw [mem_biUnion]
    refine ⟨d.primeFactors, ?_, ?_⟩
    · rw [mem_filter, mem_powerset]
      exact ⟨Nat.primeFactors_mono hdA hA, hdJ⟩
    · rw [Nat.mem_divisors]
      refine ⟨?_, ?_⟩
      · conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hd0]
        apply prod_dvd_prod_of_dvd
        intro q hq
        apply pow_dvd_pow
        have hqp := Nat.prime_of_mem_primeFactors hq
        have h1 : d.factorization q ≤ A.factorization q :=
          (Nat.factorization_le_iff_dvd hd0 hA).2 hdA q
        exact le_trans h1 (factorization_le_log hA hqp)
      · exact Finset.prod_ne_zero_iff.2
          (fun q hq => pow_ne_zero _ (Nat.prime_of_mem_primeFactors hq).ne_zero)
  calc (A.divisors.filter (fun d => d.primeFactors.card ≤ J)).card
      ≤ (𝒯.biUnion (fun T => (∏ q ∈ T, q ^ E).divisors)).card := card_le_card hsub
    _ ≤ ∑ T ∈ 𝒯, (∏ q ∈ T, q ^ E).divisors.card := card_biUnion_le
    _ = ∑ T ∈ 𝒯, (E + 1) ^ T.card := by
        refine sum_congr rfl (fun T hT => card_divisors_prod_pow T ?_ E)
        intro q hq
        exact Nat.prime_of_mem_primeFactors ((mem_powerset.1 (mem_filter.1 hT).1) hq)
    _ ≤ ∑ T ∈ 𝒯, (E + 1) ^ J :=
        sum_le_sum (fun T hT => Nat.pow_le_pow_right (by omega) (mem_filter.1 hT).2)
    _ = 𝒯.card * (E + 1) ^ J := by rw [sum_const, smul_eq_mul]
    _ ≤ (A.primeFactors.card + 1) ^ J * (E + 1) ^ J :=
        Nat.mul_le_mul_right _ (card_subsets_le _ J)
    _ = ((A.primeFactors.card + 1) * (E + 1)) ^ J := by rw [mul_pow]





lemma H_le (X : ℕ) : H X ≤ 1 + Real.log X := by
  have h := harmonic_le_one_add_log X
  rw [harmonic_eq_sum_Icc] at h
  push_cast at h
  have e : H X = ∑ i ∈ Icc 1 X, ((i : ℝ))⁻¹ := by
    rw [H]
    refine sum_congr ?_ (fun i _ => one_div _)
    ext i; simp only [mem_Ioc, mem_Icc]; omega
  rw [e]; exact h

/-- The primes in the dyadic block `[2^j, 2^(j+1))` number at most `2^(j+2) / j`. -/
lemma dyadic_block (j : ℕ) (hj : 1 ≤ j) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ Nat.log 2 p = j) :
    ∑ p ∈ P, (1 : ℝ) / p ≤ 4 / j := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hsub : P ⊆ Nat.primesLE (2 ^ (j + 1)) := by
    intro p hp
    obtain ⟨hpp, hpj⟩ := hP p hp
    rw [Nat.mem_primesLE]
    refine ⟨?_, hpp⟩
    have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) p
    rw [hpj] at this
    omega
  have hlow : ∀ p ∈ P, (j : ℝ) * Real.log 2 ≤ Real.log p := by
    intro p hp
    obtain ⟨hpp, hpj⟩ := hP p hp
    have h1 : 2 ^ j ≤ p := by
      have := Nat.pow_log_le_self 2 hpp.ne_zero
      rwa [hpj] at this
    have h2 : ((2 : ℝ)) ^ j ≤ p := by exact_mod_cast h1
    calc (j : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ j) := by rw [Real.log_pow]
      _ ≤ Real.log p := Real.log_le_log (by positivity) h2
  have hsum : (P.card : ℝ) * ((j : ℝ) * Real.log 2) ≤ Real.log 4 * (2 : ℝ) ^ (j + 1) := by
    calc (P.card : ℝ) * ((j : ℝ) * Real.log 2) ≤ ∑ p ∈ P, Real.log p := by
          have := card_nsmul_le_sum P (fun p => Real.log p) ((j : ℝ) * Real.log 2) hlow
          rwa [nsmul_eq_mul] at this
      _ ≤ ∑ p ∈ Nat.primesLE (2 ^ (j + 1)), Real.log p :=
          sum_le_sum_of_subset_of_nonneg hsub (fun p hp _ =>
            Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_lt.le))
      _ = Chebyshev.theta ((2 ^ (j + 1) : ℕ) : ℝ) := (Chebyshev.theta_eq_sum_primesLE_log _).symm
      _ ≤ Real.log 4 * ((2 ^ (j + 1) : ℕ) : ℝ) := Chebyshev.theta_le_log4_mul_x (by positivity)
      _ = Real.log 4 * (2 : ℝ) ^ (j + 1) := by push_cast; ring
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
  rw [hlog4] at hsum
  have hjpos : (0 : ℝ) < j := by exact_mod_cast hj
  have hcard : (P.card : ℝ) * j ≤ 4 * (2 : ℝ) ^ j := by
    have : (P.card : ℝ) * j * Real.log 2 ≤ (4 * (2 : ℝ) ^ j) * Real.log 2 := by
      calc (P.card : ℝ) * j * Real.log 2 = (P.card : ℝ) * ((j : ℝ) * Real.log 2) := by ring
        _ ≤ 2 * Real.log 2 * (2 : ℝ) ^ (j + 1) := hsum
        _ = (4 * (2 : ℝ) ^ j) * Real.log 2 := by rw [pow_succ]; ring
    exact le_of_mul_le_mul_right this hlog2
  have hpow : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
  calc ∑ p ∈ P, (1 : ℝ) / p ≤ ∑ p ∈ P, (1 : ℝ) / (2 : ℝ) ^ j := by
        refine sum_le_sum (fun p hp => ?_)
        obtain ⟨hpp, hpj⟩ := hP p hp
        have h1 : 2 ^ j ≤ p := by
          have := Nat.pow_log_le_self 2 hpp.ne_zero
          rwa [hpj] at this
        have h2 : ((2 : ℝ)) ^ j ≤ p := by exact_mod_cast h1
        exact one_div_le_one_div_of_le hpow h2
    _ = (P.card : ℝ) / (2 : ℝ) ^ j := by rw [sum_const, nsmul_eq_mul]; ring
    _ ≤ 4 / j := by
        rw [div_le_div_iff₀ hpow hjpos]
        linarith

/-- Mertens-type upper bound for the reciprocal prime sum. -/
lemma S_le (X : ℕ) : S X ≤ 4 * (1 + Real.log (Nat.log 2 X)) := by
  set L := Nat.log 2 X
  set P := (Iic X).filter Nat.Prime
  have hmaps : ∀ p ∈ P, Nat.log 2 p ∈ Icc 1 L := by
    intro p hp
    rw [mem_filter, mem_Iic] at hp
    rw [mem_Icc]
    exact ⟨Nat.log_pos (by norm_num) hp.2.two_le, Nat.log_mono_right hp.1⟩
  have hsplit := sum_fiberwise_of_maps_to hmaps (fun p => (1 : ℝ) / p)
  rw [S, ← hsplit]
  calc ∑ j ∈ Icc 1 L, ∑ p ∈ P with Nat.log 2 p = j, (1 : ℝ) / p ≤ ∑ j ∈ Icc 1 L, (4 : ℝ) / j := by
        refine sum_le_sum (fun j hj => ?_)
        apply dyadic_block j (mem_Icc.1 hj).1
        intro p hp
        rw [mem_filter] at hp
        exact ⟨(mem_filter.1 hp.1).2, hp.2⟩
    _ = 4 * ∑ j ∈ Icc 1 L, ((j : ℝ))⁻¹ := by
        rw [mul_sum]; refine sum_congr rfl (fun j _ => ?_); rw [div_eq_mul_inv]
    _ ≤ 4 * (1 + Real.log L) := by
        have h := harmonic_le_one_add_log L
        rw [harmonic_eq_sum_Icc] at h
        push_cast at h
        linarith



lemma prime_dvd_totient {r m : ℕ} (hr : r.Prime) (hm : m ≠ 0) (h : r ∣ Nat.totient m) :
    r ∈ m.primeFactors ∨ ∃ q ∈ m.primeFactors, r ∣ q - 1 := by
  rw [Nat.totient_eq_prod_factorization hm, Nat.prod_factorization_eq_prod_primeFactors] at h
  obtain ⟨q, hq, hdiv⟩ := (Prime.dvd_finsetProd_iff hr.prime _).1 h
  rcases (Nat.Prime.dvd_mul hr).1 hdiv with h1 | h1
  · left
    have := (Nat.prime_dvd_prime_iff_eq hr (Nat.prime_of_mem_primeFactors hq)).1
      (hr.dvd_of_dvd_pow h1)
    rw [this]; exact hq
  · right; exact ⟨q, hq, h1⟩

lemma primeFactors_totient_subset (m : ℕ) (hm : m ≠ 0) :
    (Nat.totient m).primeFactors ⊆
      m.primeFactors ∪ m.primeFactors.biUnion (fun q => (q - 1).primeFactors) := by
  intro r hr
  have hrp := Nat.prime_of_mem_primeFactors hr
  have hrd := Nat.dvd_of_mem_primeFactors hr
  rcases prime_dvd_totient hrp hm hrd with h | ⟨q, hq, h⟩
  · exact mem_union_left _ h
  · apply mem_union_right
    rw [mem_biUnion]
    refine ⟨q, hq, ?_⟩
    have hq1 : q - 1 ≠ 0 := by have := (Nat.prime_of_mem_primeFactors hq).two_le; omega
    exact Nat.mem_primeFactors.2 ⟨hrp, h, hq1⟩

lemma omega_aliquot_le {p m K : ℕ} (hp : p.Prime) (hpm : ¬ p ∣ m) (hm : 1 ≤ m)
    (hdiv : ArithmeticFunction.sigma 1 (p * m) - p * m ∣ Nat.totient (p * m))
    (h1 : (p - 1).primeFactors.card ≤ K) (h2 : m.primeFactors.card ≤ K)
    (h3 : ∀ q ∈ m.primeFactors, (q - 1).primeFactors.card ≤ K) :
    (ArithmeticFunction.sigma 1 (p * m) - p * m).primeFactors.card ≤ K * K + 2 * K := by
  rw [totient_mul_prime hp hpm] at hdiv
  have hp1 : p - 1 ≠ 0 := by have := hp.two_le; omega
  have ht : Nat.totient m ≠ 0 := (Nat.totient_pos.2 (by omega)).ne'
  have hprod : (p - 1) * Nat.totient m ≠ 0 := mul_ne_zero hp1 ht
  have hsub1 := Nat.primeFactors_mono hdiv hprod
  rw [Nat.primeFactors_mul hp1 ht] at hsub1
  have hsub2 := primeFactors_totient_subset m (by omega)
  have hbu : (m.primeFactors.biUnion (fun q => (q - 1).primeFactors)).card ≤ K * K := by
    calc (m.primeFactors.biUnion (fun q => (q - 1).primeFactors)).card
        ≤ ∑ q ∈ m.primeFactors, (q - 1).primeFactors.card := card_biUnion_le
      _ ≤ ∑ q ∈ m.primeFactors, K := sum_le_sum h3
      _ = m.primeFactors.card * K := by rw [sum_const, smul_eq_mul]
      _ ≤ K * K := Nat.mul_le_mul_right _ h2
  calc (ArithmeticFunction.sigma 1 (p * m) - p * m).primeFactors.card
      ≤ ((p - 1).primeFactors ∪
          (m.primeFactors ∪ m.primeFactors.biUnion (fun q => (q - 1).primeFactors))).card :=
        card_le_card (hsub1.trans (union_subset_union (subset_refl _) hsub2))
    _ ≤ (p - 1).primeFactors.card +
          (m.primeFactors.card + (m.primeFactors.biUnion (fun q => (q - 1).primeFactors)).card) :=
        (card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _)
    _ ≤ K + (K + K * K) := by omega
    _ = K * K + 2 * K := by ring

lemma sigma_le_sq (m : ℕ) : ArithmeticFunction.sigma 1 m ≤ m * m := by
  rw [ArithmeticFunction.sigma_one_apply]
  calc ∑ d ∈ m.divisors, d ≤ ∑ d ∈ m.divisors, m := sum_le_sum (fun d hd => Nat.divisor_le hd)
    _ = m.divisors.card * m := by rw [sum_const, smul_eq_mul]
    _ ≤ m * m := Nat.mul_le_mul_right _ (Nat.card_divisors_le_self m)

lemma Am_ne_zero (m : ℕ) (hm : 1 ≤ m) :
    (2 * ArithmeticFunction.sigma 1 m - m) * Nat.totient m ≠ 0 := by
  have h1 := le_sigma m hm
  have h2 : 0 < Nat.totient m := Nat.totient_pos.2 (by omega)
  apply mul_ne_zero <;> omega

lemma Am_le (m : ℕ) : (2 * ArithmeticFunction.sigma 1 m - m) * Nat.totient m ≤ 2 * m ^ 3 := by
  have h1 := sigma_le_sq m
  have h2 := Nat.totient_le m
  calc (2 * ArithmeticFunction.sigma 1 m - m) * Nat.totient m ≤ (2 * (m * m)) * m :=
        Nat.mul_le_mul (by omega) h2
    _ = 2 * m ^ 3 := by ring

lemma card_primeFactors_le_log (A : ℕ) (hA : A ≠ 0) : A.primeFactors.card ≤ Nat.log 2 A := by
  apply Nat.le_log_of_pow_le (by norm_num)
  calc 2 ^ A.primeFactors.card ≤ ∏ p ∈ A.primeFactors, p :=
        pow_card_le_prod A.primeFactors (fun p => p) 2
          (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
    _ ≤ A := Nat.le_of_dvd (Nat.pos_of_ne_zero hA) (Nat.prod_primeFactors_dvd A)

open Classical in
/-- The primes `p` completing a fixed cofactor `m` to a typical term. -/
lemma card_Pm_le (X K m : ℕ) (hm : 2 ≤ m) :
    ((Iic X).filter (fun p => p.Prime ∧ ¬ p ∣ m ∧ OMA.S_oeis_a055940.IsTerm (p * m) ∧
        (p - 1).primeFactors.card ≤ K ∧ m.primeFactors.card ≤ K ∧
        ∀ q ∈ m.primeFactors, (q - 1).primeFactors.card ≤ K)).card ≤
      ((Nat.log 2 (2 * m ^ 3) + 1) ^ 2) ^ (K * K + 2 * K) := by
  set A := (2 * ArithmeticFunction.sigma 1 m - m) * Nat.totient m with hAdef
  have hA : A ≠ 0 := Am_ne_zero m (by omega)
  have hσm := lt_sigma m hm
  set F := (Iic X).filter (fun p => p.Prime ∧ ¬ p ∣ m ∧ OMA.S_oeis_a055940.IsTerm (p * m) ∧
        (p - 1).primeFactors.card ≤ K ∧ m.primeFactors.card ≤ K ∧
        ∀ q ∈ m.primeFactors, (q - 1).primeFactors.card ≤ K)
  have hmaps : ∀ p ∈ F, ArithmeticFunction.sigma 1 (p * m) - p * m ∈
      A.divisors.filter (fun d => d.primeFactors.card ≤ K * K + 2 * K) := by
    intro p hp
    rw [mem_filter] at hp
    obtain ⟨-, hpp, hpm, hterm, h1, h2, h3⟩ := hp
    rw [mem_filter, Nat.mem_divisors]
    exact ⟨⟨aliquot_dvd hpp hpm (by omega) hterm.2.2, hA⟩,
      omega_aliquot_le hpp hpm (by omega) hterm.2.2 h1 h2 h3⟩
  have hinj : Set.InjOn (fun p => ArithmeticFunction.sigma 1 (p * m) - p * m) (F : Set ℕ) := by
    intro p₁ h₁ p₂ h₂ h
    have hp₁ := (mem_filter.1 h₁).2
    have hp₂ := (mem_filter.1 h₂).2
    simp only at h
    rw [aliquot_mul_prime hp₁.1 hp₁.2.1 (by omega), aliquot_mul_prime hp₂.1 hp₂.2.1 (by omega)] at h
    have hc : 0 < ArithmeticFunction.sigma 1 m - m := by omega
    have := Nat.add_right_cancel h
    exact Nat.eq_of_mul_eq_mul_right hc this
  have hlogA : Nat.log 2 A ≤ Nat.log 2 (2 * m ^ 3) := Nat.log_mono_right (Am_le m)
  have hωA := card_primeFactors_le_log A hA
  calc F.card ≤ (A.divisors.filter (fun d => d.primeFactors.card ≤ K * K + 2 * K)).card :=
        card_le_card_of_injOn _ hmaps hinj
    _ ≤ ((A.primeFactors.card + 1) * (Nat.log 2 A + 1)) ^ (K * K + 2 * K) :=
        card_divisors_omega_le A _ hA
    _ ≤ ((Nat.log 2 (2 * m ^ 3) + 1) ^ 2) ^ (K * K + 2 * K) := by
        apply Nat.pow_le_pow_left
        rw [sq]
        exact Nat.mul_le_mul (by omega) (by omega)

/-- A smooth integer is small, has a large square divisor, or has many prime factors. -/
lemma smooth_split (x y : ℝ) (k : ℕ) (hy : 1 ≤ y) (hx : 0 < x)
    (hyk : y ^ (k - 1) ≤ x ^ (1 / 2 : ℝ))
    (n : ℕ) (hn : 0 < n) (hsm : ∀ p ∈ n.primeFactors, (p : ℝ) ≤ y) :
    (n : ℝ) ≤ x ^ (3 / 4 : ℝ) ∨ (∃ b : ℕ, x ^ (1 / 8 : ℝ) < b ∧ b ^ 2 ∣ n) ∨
      k ≤ n.primeFactors.card := by
  by_contra hcon
  push_neg at hcon
  obtain ⟨h1, h2, h3⟩ := hcon
  obtain ⟨a, b, ha, hb, hab, hsq⟩ := Nat.sq_mul_squarefree_of_pos hn
  have hbn : b ^ 2 ∣ n := by rw [← hab]; exact Dvd.intro a rfl
  have han : a ∣ n := by rw [← hab]; exact Dvd.intro_left _ rfl
  have hb' : (b : ℝ) ≤ x ^ (1 / 8 : ℝ) := by
    by_contra hc
    push_neg at hc
    exact h2 b hc hbn
  have hsub : a.primeFactors ⊆ n.primeFactors := Nat.primeFactors_mono han (by omega)
  have hωa : a.primeFactors.card ≤ k - 1 := by
    have := card_le_card hsub
    omega
  have hay : (a : ℝ) ≤ y ^ (k - 1) := by
    rw [← Nat.prod_primeFactors_of_squarefree hsq]
    push_cast
    calc ∏ p ∈ a.primeFactors, (p : ℝ) ≤ ∏ p ∈ a.primeFactors, y :=
          prod_le_prod (fun _ _ => by positivity) (fun p hp => hsm p (hsub hp))
      _ = y ^ a.primeFactors.card := prod_const _
      _ ≤ y ^ (k - 1) := pow_le_pow_right₀ hy hωa
  have hn' : (n : ℝ) ≤ x ^ (3 / 4 : ℝ) := by
    rw [← hab]
    push_cast
    have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
    calc (b : ℝ) ^ 2 * a ≤ (x ^ (1 / 8 : ℝ)) ^ 2 * x ^ (1 / 2 : ℝ) := by
          gcongr
          exact hay.trans hyk
      _ = x ^ (3 / 4 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le, ← Real.rpow_add hx]
          norm_num
  linarith


lemma card_small_le (X : ℕ) (z : ℝ) (hz : 0 ≤ z) :
    (((Ioc 0 X).filter (fun n : ℕ => (n : ℝ) ≤ z)).card : ℝ) ≤ z := by
  have hsub : (Ioc 0 X).filter (fun n : ℕ => (n : ℝ) ≤ z) ⊆ Ioc 0 ⌊z⌋₊ := by
    intro n hn
    rw [mem_filter, mem_Ioc] at hn
    exact mem_Ioc.2 ⟨hn.1.1, Nat.le_floor hn.2⟩
  have h1 := card_le_card hsub
  rw [Nat.card_Ioc, Nat.sub_zero] at h1
  calc (((Ioc 0 X).filter (fun n : ℕ => (n : ℝ) ≤ z)).card : ℝ) ≤ (⌊z⌋₊ : ℝ) := by exact_mod_cast h1
    _ ≤ z := Nat.floor_le hz

open Classical in
lemma smooth_bound (x y : ℝ) (hx : 1 ≤ x) (hy : 1 ≤ y) (k : ℕ)
    (hyk : y ^ (k - 1) ≤ x ^ (1 / 2 : ℝ)) (X : ℕ) :
    (((Ioc 0 X).filter (fun n : ℕ => ∀ p ∈ n.primeFactors, ((p : ℕ) : ℝ) ≤ y)).card : ℝ) ≤
      x ^ (3 / 4 : ℝ) + 2 * (X : ℝ) / x ^ (1 / 8 : ℝ) + X * (S X ^ k / k.factorial) := by
  have hx0 : 0 < x := by linarith
  have hsub : (Ioc 0 X).filter (fun n : ℕ => ∀ p ∈ n.primeFactors, ((p : ℕ) : ℝ) ≤ y) ⊆
      ((Ioc 0 X).filter (fun n : ℕ => (n : ℝ) ≤ x ^ (3 / 4 : ℝ)) ∪
        (Ioc 0 X).filter (fun n : ℕ => ∃ b : ℕ, x ^ (1 / 8 : ℝ) < (b : ℝ) ∧ b ^ 2 ∣ n)) ∪
        (Ioc 0 X).filter (fun n : ℕ => k ≤ n.primeFactors.card) := by
    intro n hn
    rw [mem_filter] at hn
    have hn0 : 0 < n := (mem_Ioc.1 hn.1).1
    rcases smooth_split x y k hy hx0 hyk n hn0 hn.2 with h | h | h
    · exact mem_union_left _ (mem_union_left _ (mem_filter.2 ⟨hn.1, h⟩))
    · exact mem_union_left _ (mem_union_right _ (mem_filter.2 ⟨hn.1, h⟩))
    · exact mem_union_right _ (mem_filter.2 ⟨hn.1, h⟩)
  have hc := (card_le_card hsub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))
  have h1 := card_small_le X (x ^ (3 / 4 : ℝ)) (by positivity)
  have hB : (1 : ℝ) ≤ x ^ (1 / 8 : ℝ) := Real.one_le_rpow hx (by norm_num)
  have h2 := card_sq_dvd X (x ^ (1 / 8 : ℝ)) hB
  have h3 := card_omega_ge X k
  calc (((Ioc 0 X).filter (fun n : ℕ => ∀ p ∈ n.primeFactors, ((p : ℕ) : ℝ) ≤ y)).card : ℝ)
      ≤ (((Ioc 0 X).filter (fun n : ℕ => (n : ℝ) ≤ x ^ (3 / 4 : ℝ))).card : ℝ) +
        (((Ioc 0 X).filter (fun n : ℕ => ∃ b : ℕ, x ^ (1 / 8 : ℝ) < (b : ℝ) ∧ b ^ 2 ∣ n)).card : ℝ) +
        (((Ioc 0 X).filter (fun n : ℕ => k ≤ n.primeFactors.card)).card : ℝ) := by
        exact_mod_cast hc
    _ ≤ _ := by
        have e : ((Ioc 0 X).filter (fun n : ℕ => ∃ b : ℕ, x ^ (1 / 8 : ℝ) < (b : ℝ) ∧ b ^ 2 ∣ n)) =
            ((Ioc 0 X).filter (fun n : ℕ => ∃ b : ℕ, x ^ (1 / 8 : ℝ) < (b : ℝ) ∧ b ^ 2 ∣ n)) := rfl
        linarith

open Classical in
lemma shift_bound (X K : ℕ) :
    (((Ioc 0 X).filter (fun n : ℕ => ∃ p ∈ n.primeFactors, K + 1 ≤ (p - 1).primeFactors.card)).card
      : ℝ) ≤ X * (H X * (S X ^ (K + 1) / (K + 1).factorial)) := by
  set P' := (Iic X).filter (fun p : ℕ => p.Prime ∧ K + 1 ≤ (p - 1).primeFactors.card)
  have hsub : (Ioc 0 X).filter (fun n : ℕ => ∃ p ∈ n.primeFactors, K + 1 ≤ (p - 1).primeFactors.card)
      ⊆ P'.biUnion (fun p : ℕ => (Ioc 0 X).filter (fun n : ℕ => p ∣ n)) := by
    intro n hn
    rw [mem_filter, mem_Ioc] at hn
    obtain ⟨⟨h0, hX⟩, p, hp, hK⟩ := hn
    rw [mem_biUnion]
    refine ⟨p, ?_, mem_filter.2 ⟨mem_Ioc.2 ⟨h0, hX⟩, Nat.dvd_of_mem_primeFactors hp⟩⟩
    rw [mem_filter, mem_Iic]
    exact ⟨(Nat.le_of_mem_primeFactors hp).trans hX, Nat.prime_of_mem_primeFactors hp, hK⟩
  have hc := (card_le_card hsub).trans card_biUnion_le
  have himg : P'.image (fun p : ℕ => p - 1) ⊆ (Ioc 0 X).filter (fun n : ℕ => K + 1 ≤ n.primeFactors.card) := by
    intro r hr
    rw [mem_image] at hr
    obtain ⟨p, hp, rfl⟩ := hr
    rw [mem_filter, mem_Iic] at hp
    have := hp.2.1.two_le
    exact mem_filter.2 ⟨mem_Ioc.2 ⟨by omega, by omega⟩, hp.2.2⟩
  have hinj : Set.InjOn (fun p : ℕ => p - 1) (P' : Set ℕ) := by
    intro a ha b hb h
    have ha' := (mem_filter.1 ha).2.1.two_le
    have hb' := (mem_filter.1 hb).2.1.two_le
    simp only at h
    omega
  calc (((Ioc 0 X).filter (fun n : ℕ => ∃ p ∈ n.primeFactors, K + 1 ≤ (p - 1).primeFactors.card)).card
        : ℝ) ≤ ∑ p ∈ P', (((Ioc 0 X).filter (fun n : ℕ => p ∣ n)).card : ℝ) := by exact_mod_cast hc
    _ = ∑ p ∈ P', ((X / p : ℕ) : ℝ) := by
        refine sum_congr rfl (fun p _ => ?_)
        rw [Nat.Ioc_filter_dvd_card_eq_div]
    _ ≤ ∑ p ∈ P', (X : ℝ) * (1 / ((p - 1 : ℕ) : ℝ)) := by
        refine sum_le_sum (fun p hp => ?_)
        have hp2 := (mem_filter.1 hp).2.1.two_le
        have h1 : (((p - 1 : ℕ)) : ℝ) ≤ p := by exact_mod_cast Nat.sub_le p 1
        have h2 : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := by
          have : 0 < p - 1 := by omega
          exact_mod_cast this
        calc ((X / p : ℕ) : ℝ) ≤ (X : ℝ) / p := Nat.cast_div_le
          _ ≤ (X : ℝ) / ((p - 1 : ℕ) : ℝ) := div_le_div_of_nonneg_left (Nat.cast_nonneg X) h2 h1
          _ = (X : ℝ) * (1 / ((p - 1 : ℕ) : ℝ)) := by ring
    _ = X * ∑ r ∈ P'.image (fun p : ℕ => p - 1), (1 : ℝ) / r := by
        rw [sum_image hinj, mul_sum]
    _ ≤ X * ∑ r ∈ (Ioc 0 X).filter (fun n : ℕ => K + 1 ≤ n.primeFactors.card), (1 : ℝ) / r := by
        exact mul_le_mul_of_nonneg_left
          (sum_le_sum_of_subset_of_nonneg himg (fun _ _ _ => by positivity)) (Nat.cast_nonneg X)
    _ ≤ X * (H X * (S X ^ (K + 1) / (K + 1).factorial)) := by
        gcongr
        exact recip_omega_ge X (K + 1)

open Classical in
lemma typical_bound (X K : ℕ) (y : ℝ) (hy : 1 ≤ y) :
    (((Ioc 0 X).filter (fun n : ℕ => OMA.S_oeis_a055940.IsTerm n ∧
        ¬ (∀ p ∈ n.primeFactors, ((p : ℕ) : ℝ) ≤ y) ∧ ¬ (∃ b : ℕ, y < (b : ℝ) ∧ b ^ 2 ∣ n) ∧
        ¬ (K + 1 ≤ n.primeFactors.card) ∧
        ¬ (∃ p ∈ n.primeFactors, K + 1 ≤ (p - 1).primeFactors.card))).card : ℝ) ≤
      (X / y) * ((((Nat.log 2 (2 * X ^ 3) + 1) ^ 2) ^ (K * K + 2 * K) : ℕ) : ℝ) := by
  have hy0 : 0 < y := by linarith
  set M := ⌊(X : ℝ) / y⌋₊
  set D := ((Nat.log 2 (2 * X ^ 3) + 1) ^ 2) ^ (K * K + 2 * K)
  set Pm : ℕ → Finset ℕ := fun m => (Iic X).filter (fun p : ℕ => p.Prime ∧ ¬ p ∣ m ∧
      OMA.S_oeis_a055940.IsTerm (p * m) ∧ (p - 1).primeFactors.card ≤ K ∧
      m.primeFactors.card ≤ K ∧ ∀ q ∈ m.primeFactors, (q - 1).primeFactors.card ≤ K)
  have hsub : (Ioc 0 X).filter (fun n : ℕ => OMA.S_oeis_a055940.IsTerm n ∧
        ¬ (∀ p ∈ n.primeFactors, ((p : ℕ) : ℝ) ≤ y) ∧ ¬ (∃ b : ℕ, y < (b : ℝ) ∧ b ^ 2 ∣ n) ∧
        ¬ (K + 1 ≤ n.primeFactors.card) ∧
        ¬ (∃ p ∈ n.primeFactors, K + 1 ≤ (p - 1).primeFactors.card)) ⊆
      (Icc 2 M).biUnion (fun m : ℕ => (Pm m).image (fun p : ℕ => p * m)) := by
    intro n hn
    rw [mem_filter, mem_Ioc] at hn
    obtain ⟨⟨h0, hX⟩, hterm, hsm, hbs, hmn, hsh⟩ := hn
    push_neg at hsm hbs hmn hsh
    obtain ⟨p, hp, hpy⟩ := hsm
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpn := Nat.dvd_of_mem_primeFactors hp
    obtain ⟨m, rfl⟩ := hpn
    have hm0 : m ≠ 0 := by rintro rfl; simp at h0
    have hm1 : m ≠ 1 := by rintro rfl; rw [mul_one] at hterm; exact hterm.2.1 hpp
    have hpm : ¬ p ∣ m := by
      rintro ⟨c, rfl⟩
      exact hbs p hpy ⟨c, by ring⟩
    have hmM : m ≤ M := by
      apply Nat.le_floor
      rw [le_div_iff₀ hy0]
      have h1 : (m : ℝ) * y ≤ m * p := by
        have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        nlinarith
      have h2 : ((p * m : ℕ) : ℝ) ≤ X := by exact_mod_cast hX
      push_cast at h2
      nlinarith
    rw [mem_biUnion]
    refine ⟨m, mem_Icc.2 ⟨by omega, hmM⟩, ?_⟩
    rw [mem_image]
    refine ⟨p, ?_, rfl⟩
    rw [mem_filter, mem_Iic]
    have hmn' : m.primeFactors ⊆ (p * m).primeFactors :=
      Nat.primeFactors_mono (Dvd.intro_left p rfl) (by positivity)
    refine ⟨le_trans (Nat.le_mul_of_pos_right p (Nat.pos_of_ne_zero hm0)) hX, hpp, hpm, hterm,
      Nat.lt_succ_iff.1 (hsh p hp), ?_, ?_⟩
    · exact Nat.lt_succ_iff.1 (lt_of_le_of_lt (card_le_card hmn') hmn)
    · intro q hq
      exact Nat.lt_succ_iff.1 (hsh q (hmn' hq))
  have hc := (card_le_card hsub).trans card_biUnion_le
  have hbound : ∀ m ∈ Icc 2 M, ((Pm m).image (fun p : ℕ => p * m)).card ≤ D := by
    intro m hm
    have hm2 := (mem_Icc.1 hm).1
    have hmX : m ≤ X := by
      have h1 : (M : ℝ) ≤ (X : ℝ) / y := Nat.floor_le (by positivity)
      have h2 : (X : ℝ) / y ≤ X := div_le_self (Nat.cast_nonneg X) hy
      have : (m : ℝ) ≤ X := le_trans (by exact_mod_cast (mem_Icc.1 hm).2) (h1.trans h2)
      exact_mod_cast this
    calc ((Pm m).image (fun p : ℕ => p * m)).card ≤ (Pm m).card := card_image_le
      _ ≤ ((Nat.log 2 (2 * m ^ 3) + 1) ^ 2) ^ (K * K + 2 * K) := card_Pm_le X K m hm2
      _ ≤ D := by
          apply Nat.pow_le_pow_left
          apply Nat.pow_le_pow_left
          apply Nat.add_le_add_right
          apply Nat.log_mono_right
          exact Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hmX 3)
  have hsum : ∑ m ∈ Icc 2 M, ((Pm m).image (fun p : ℕ => p * m)).card ≤ M * D := by
    calc ∑ m ∈ Icc 2 M, ((Pm m).image (fun p : ℕ => p * m)).card ≤ ∑ m ∈ Icc 2 M, D :=
          sum_le_sum hbound
      _ = (Icc 2 M).card * D := by rw [sum_const, smul_eq_mul]
      _ ≤ M * D := by
          apply Nat.mul_le_mul_right
          rw [Nat.card_Icc]; omega
  have hM : (M : ℝ) ≤ (X : ℝ) / y := Nat.floor_le (by positivity)
  calc _ ≤ ((M * D : ℕ) : ℝ) := by exact_mod_cast hc.trans hsum
    _ = (M : ℝ) * (D : ℝ) := by push_cast; ring
    _ ≤ (X / y) * (D : ℝ) := by gcongr

open Classical in
/-- The decomposition of the counting function. -/
lemma count_bound (x y : ℝ) (hx : 1 ≤ x) (hy : 1 ≤ y) (K k : ℕ)
    (hyk : y ^ (k - 1) ≤ x ^ (1 / 2 : ℝ)) :
    (OMA.S_oeis_a055940.N x : ℝ) ≤
      (x ^ (3 / 4 : ℝ) + 2 * (⌊x⌋₊ : ℝ) / x ^ (1 / 8 : ℝ) + ⌊x⌋₊ * (S ⌊x⌋₊ ^ k / k.factorial))
      + 2 * (⌊x⌋₊ : ℝ) / y + ⌊x⌋₊ * (S ⌊x⌋₊ ^ (K + 1) / (K + 1).factorial)
      + ⌊x⌋₊ * (H ⌊x⌋₊ * (S ⌊x⌋₊ ^ (K + 1) / (K + 1).factorial))
      + (⌊x⌋₊ / y) * ((((Nat.log 2 (2 * ⌊x⌋₊ ^ 3) + 1) ^ 2) ^ (K * K + 2 * K) : ℕ) : ℝ) := by
  set X := ⌊x⌋₊
  have hsub : (Icc 1 X).filter OMA.S_oeis_a055940.IsTerm ⊆
      (Ioc 0 X).filter (fun n : ℕ => ∀ p ∈ n.primeFactors, ((p : ℕ) : ℝ) ≤ y) ∪
      (Ioc 0 X).filter (fun n : ℕ => ∃ b : ℕ, y < (b : ℝ) ∧ b ^ 2 ∣ n) ∪
      (Ioc 0 X).filter (fun n : ℕ => K + 1 ≤ n.primeFactors.card) ∪
      (Ioc 0 X).filter (fun n : ℕ => ∃ p ∈ n.primeFactors, K + 1 ≤ (p - 1).primeFactors.card) ∪
      (Ioc 0 X).filter (fun n : ℕ => OMA.S_oeis_a055940.IsTerm n ∧
        ¬ (∀ p ∈ n.primeFactors, ((p : ℕ) : ℝ) ≤ y) ∧ ¬ (∃ b : ℕ, y < (b : ℝ) ∧ b ^ 2 ∣ n) ∧
        ¬ (K + 1 ≤ n.primeFactors.card) ∧
        ¬ (∃ p ∈ n.primeFactors, K + 1 ≤ (p - 1).primeFactors.card)) := by
    intro n hn
    rw [mem_filter, mem_Icc] at hn
    have hn' : n ∈ Ioc 0 X := mem_Ioc.2 ⟨by omega, hn.1.2⟩
    simp only [mem_union, mem_filter]
    by_cases h1 : ∀ p ∈ n.primeFactors, ((p : ℕ) : ℝ) ≤ y
    · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨hn', h1⟩)))
    by_cases h2 : ∃ b : ℕ, y < (b : ℝ) ∧ b ^ 2 ∣ n
    · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨hn', h2⟩)))
    by_cases h3 : K + 1 ≤ n.primeFactors.card
    · exact Or.inl (Or.inl (Or.inr ⟨hn', h3⟩))
    by_cases h4 : ∃ p ∈ n.primeFactors, K + 1 ≤ (p - 1).primeFactors.card
    · exact Or.inl (Or.inr ⟨hn', h4⟩)
    exact Or.inr ⟨hn', hn.2, h1, h2, h3, h4⟩
  have hN : OMA.S_oeis_a055940.N x = ((Icc 1 X).filter OMA.S_oeis_a055940.IsTerm).card := rfl
  have hc := (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_right
    ((card_union_le _ _).trans (Nat.add_le_add_right ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) _)) _)) _))
  have b1 := smooth_bound x y hx hy k hyk X
  have b2 := card_sq_dvd X y hy
  have b3 := card_omega_ge X (K + 1)
  have b4 := shift_bound X K
  have b5 := typical_bound X K y hy
  rw [hN]
  have hc' : (((Icc 1 X).filter OMA.S_oeis_a055940.IsTerm).card : ℝ) ≤
      (((Ioc 0 X).filter (fun n : ℕ => ∀ p ∈ n.primeFactors, ((p : ℕ) : ℝ) ≤ y)).card : ℝ) +
      (((Ioc 0 X).filter (fun n : ℕ => ∃ b : ℕ, y < (b : ℝ) ∧ b ^ 2 ∣ n)).card : ℝ) +
      (((Ioc 0 X).filter (fun n : ℕ => K + 1 ≤ n.primeFactors.card)).card : ℝ) +
      (((Ioc 0 X).filter (fun n : ℕ => ∃ p ∈ n.primeFactors,
          K + 1 ≤ (p - 1).primeFactors.card)).card : ℝ) +
      (((Ioc 0 X).filter (fun n : ℕ => OMA.S_oeis_a055940.IsTerm n ∧
        ¬ (∀ p ∈ n.primeFactors, ((p : ℕ) : ℝ) ≤ y) ∧ ¬ (∃ b : ℕ, y < (b : ℝ) ∧ b ^ 2 ∣ n) ∧
        ¬ (K + 1 ≤ n.primeFactors.card) ∧
        ¬ (∃ p ∈ n.primeFactors, K + 1 ≤ (p - 1).primeFactors.card))).card : ℝ) := by
    exact_mod_cast hc
  linarith


lemma grow (b : ℝ) (hb : 45 ≤ b) : b ^ 10 ≤ Real.exp (b ^ 3 / 3) := by
  have h := Real.pow_div_factorial_le_exp (x := b ^ 3 / 3) (by positivity) 4
  have hf : ((Nat.factorial 4 : ℕ) : ℝ) = 24 := by norm_num [Nat.factorial]
  rw [hf] at h
  have hb2 : 1944 ≤ b ^ 2 := by nlinarith
  have h10 : 0 ≤ b ^ 10 := by positivity
  have : b ^ 10 ≤ (b ^ 3 / 3) ^ 4 / 24 := by
    have e : (b ^ 3 / 3) ^ 4 / 24 = b ^ 10 * b ^ 2 / 1944 := by ring
    rw [e, le_div_iff₀ (by norm_num)]
    nlinarith
  linarith

lemma fact_bound (S : ℝ) (hS : 0 ≤ S) (k : ℕ) (hk : 1 ≤ k) :
    S ^ k / k.factorial ≤ (Real.exp 1 * S / k) ^ k := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have h := Real.pow_div_factorial_le_exp (x := (k : ℝ)) hk0.le k
  have hexp : Real.exp (k : ℝ) = Real.exp 1 ^ k := by
    rw [← Real.exp_nat_mul]; ring_nf
  rw [hexp] at h
  have hf : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have hkk : (0 : ℝ) < (k : ℝ) ^ k := by positivity
  rw [div_le_iff₀ hf] at h
  rw [div_pow, mul_pow, div_le_div_iff₀ hf hkk]
  calc S ^ k * (k : ℝ) ^ k ≤ S ^ k * (Real.exp 1 ^ k * k.factorial) :=
        mul_le_mul_of_nonneg_left h (by positivity)
    _ = Real.exp 1 ^ k * S ^ k * k.factorial := by ring

lemma core_decay (a b C : ℝ) (k : ℕ) (hb : 64 ≤ b) (ha : a = Real.exp (b ^ 3 / 3))
    (hC0 : 0 < C) (hC : C ≤ 12 * b ^ 3) (hk : a / (8 * b) ≤ k) :
    (C / k) ^ k ≤ Real.exp (-(a * b ^ 2 / 32)) := by
  have hb0 : 0 < b := by linarith
  have ha0 : 0 < a := by rw [ha]; exact Real.exp_pos _
  have hk0 : (0 : ℝ) < k := lt_of_lt_of_le (by positivity) hk
  have h3 : Real.log (96 * b ^ 4) ≤ b ^ 3 / 12 := by
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    have h4 : Real.log 96 ≤ 96 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
    have h5 : Real.log b ≤ b - 1 := Real.log_le_sub_one_of_pos hb0
    have hbb : (4096 : ℝ) ≤ b * b := by nlinarith
    have h6' : 4096 * b ≤ b ^ 3 := by
      rw [show b ^ 3 = b * b * b by ring]; exact mul_le_mul_of_nonneg_right hbb hb0.le
    have h6 : 48 * b + 1092 ≤ b ^ 3 := by linarith
    push_cast
    nlinarith
  have hlog : b ^ 3 / 4 ≤ Real.log (k / C) := by
    have h1 : a / (96 * b ^ 4) ≤ k / C := by
      rw [div_le_div_iff₀ (by positivity) hC0]
      calc a * C ≤ a * (12 * b ^ 3) := by gcongr
        _ = (a / (8 * b)) * (96 * b ^ 4) := by field_simp; ring
        _ ≤ k * (96 * b ^ 4) := by gcongr
    have h2 : Real.log (a / (96 * b ^ 4)) = b ^ 3 / 3 - Real.log (96 * b ^ 4) := by
      rw [Real.log_div ha0.ne' (by positivity), ha, Real.log_exp]
    have h7 : Real.log (a / (96 * b ^ 4)) ≤ Real.log (k / C) :=
      Real.log_le_log (by positivity) h1
    linarith
  have h5 : (C / k) ^ k = Real.exp (-(k * Real.log (k / C))) := by
    rw [← Real.exp_log (by positivity : (0 : ℝ) < (C / k) ^ k), Real.log_pow]
    congr 1
    rw [show C / (k : ℝ) = ((k : ℝ) / C)⁻¹ by field_simp, Real.log_inv]
    ring
  rw [h5]
  apply Real.exp_le_exp.2
  have : a * b ^ 2 / 32 ≤ k * Real.log (k / C) := by
    calc a * b ^ 2 / 32 = (a / (8 * b)) * (b ^ 3 / 4) := by field_simp; ring
      _ ≤ k * Real.log (k / C) := mul_le_mul hk hlog (by positivity) hk0.le
  linarith

lemma nat_log_le (n : ℕ) (hn : n ≠ 0) : (Nat.log 2 n : ℝ) * Real.log 2 ≤ Real.log n := by
  have h := Nat.pow_log_le_self 2 hn
  have h' : ((2 : ℝ)) ^ (Nat.log 2 n) ≤ n := by exact_mod_cast h
  calc (Nat.log 2 n : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ (Nat.log 2 n)) := by
        rw [Real.log_pow]
    _ ≤ Real.log n := Real.log_le_log (by positivity) h'

lemma sc_ab (a b : ℝ) (hb : 64 ≤ b) (ha : 8 * b ≤ a) : 4 ≤ a * b := by
  have ha' : 64 ≤ a := by linarith
  calc (4 : ℝ) ≤ 64 * 64 := by norm_num
    _ ≤ a * b := mul_le_mul ha' hb (by norm_num) (by linarith)

lemma sc_b10 (b : ℝ) (hb : 64 ≤ b) : 8 * b ≤ b ^ 10 := by
  have h9 : 8 ≤ b ^ 9 := by
    calc (8 : ℝ) ≤ 64 := by norm_num
      _ ≤ b := hb
      _ ≤ b ^ 9 := le_self_pow₀ (by linarith) (by norm_num)
  calc 8 * b ≤ b ^ 9 * b := mul_le_mul_of_nonneg_right h9 (by linarith)
    _ = b ^ 10 := by ring

lemma sc_quad (a b : ℝ) (hb : 64 ≤ b) (ha : 8 * b ≤ a) : 16 * b ≤ a ^ 2 := by
  have ha' : 2 ≤ a := by linarith
  calc 16 * b ≤ 2 * a := by linarith
    _ ≤ a * a := mul_le_mul_of_nonneg_right ha' (by linarith)
    _ = a ^ 2 := by ring

lemma sc_cube (a b : ℝ) (hb : 64 ≤ b) (ha : 8 * b ≤ a) : a * b + 4 ≤ a ^ 3 / 8 := by
  have h1 := sc_quad a b hb ha
  have h2 := sc_ab a b hb ha
  have ha0 : 0 ≤ a := by linarith
  have h3 : 16 * (a * b) ≤ a ^ 3 := by
    calc 16 * (a * b) = a * (16 * b) := by ring
      _ ≤ a * a ^ 2 := mul_le_mul_of_nonneg_left h1 ha0
      _ = a ^ 3 := by ring
  linarith

lemma sc_sq (a b : ℝ) (hb : 64 ≤ b) (ha : 8 * b ≤ a) : a * b + 4 ≤ 29 * a ^ 2 * b / 8 := by
  have h2 := sc_ab a b hb ha
  have ha1 : 1 ≤ a := by linarith
  have h3 : a * b ≤ a ^ 2 * b := by
    have : a ≤ a ^ 2 := by nlinarith
    exact mul_le_mul_of_nonneg_right this (by linarith)
  linarith

lemma sc_dec (a b : ℝ) (hb : 64 ≤ b) (ha : 8 * b ≤ a) : a * b + 3 ≤ a * b ^ 2 / 32 := by
  have h2 := sc_ab a b hb ha
  have h3 : 2 * (a * b) ≤ a * b ^ 2 / 32 := by
    have : a * b * 64 ≤ a * b * b := mul_le_mul_of_nonneg_left hb (by linarith)
    nlinarith
  linarith

lemma sc_decH (a b : ℝ) (hb : 64 ≤ b) (ha : b ^ 10 ≤ a) :
    a * b + 3 + (1 + b ^ 3) ≤ a * b ^ 2 / 32 := by
  have ha8 : 8 * b ≤ a := (sc_b10 b hb).trans ha
  have h2 := sc_ab a b hb ha8
  have h3 : 2 * (a * b) ≤ a * b ^ 2 / 32 := by
    have : a * b * 64 ≤ a * b * b := mul_le_mul_of_nonneg_left hb (by linarith)
    nlinarith
  have hb1 : 1 ≤ b := by linarith
  have h4 : b ^ 3 + 4 ≤ a * b := by
    have h5 : b ^ 3 + 4 ≤ b ^ 11 := by
      have h6 : b ^ 3 * 64 ≤ b ^ 3 * b ^ 8 := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        calc (64 : ℝ) ≤ b := hb
          _ ≤ b ^ 8 := le_self_pow₀ hb1 (by norm_num)
      have h7 : 1 ≤ b ^ 3 := one_le_pow₀ hb1
      have : b ^ 11 = b ^ 3 * b ^ 8 := by ring
      linarith
    calc b ^ 3 + 4 ≤ b ^ 11 := h5
      _ = b ^ 10 * b := by ring
      _ ≤ a * b := mul_le_mul_of_nonneg_right ha (by linarith)
  linarith

lemma sc_C (b : ℝ) (hb : 64 ≤ b) : Real.exp 1 * (4 * (2 + b ^ 3)) ≤ 12 * b ^ 3 := by
  have he : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have hb3 : (64 : ℝ) ^ 3 ≤ b ^ 3 := by gcongr
  have h0 : 0 ≤ 4 * (2 + b ^ 3) := by positivity
  calc Real.exp 1 * (4 * (2 + b ^ 3)) ≤ 2.7182818286 * (4 * (2 + b ^ 3)) :=
        mul_le_mul_of_nonneg_right he.le h0
    _ ≤ 12 * b ^ 3 := by nlinarith

lemma sc_J (K : ℕ) (u : ℝ) (hK : (K : ℝ) ≤ u) (hu : 2 ≤ u) :
    ((K * K + 2 * K : ℕ) : ℝ) ≤ 2 * u ^ 2 := by
  push_cast
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have h1 : (K : ℝ) * K ≤ u * u := mul_le_mul hK hK hK0 (by linarith)
  nlinarith

lemma sc_log2X (t : ℝ) (ht : 1 < t) : (Real.log 2 + 3 * t) / Real.log 2 ≤ 1 + 5 * t := by
  have hl2 : 0.69 < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  rw [div_le_iff₀ (by linarith)]
  nlinarith

lemma sc_seven : 7 * Real.exp (-3) ≤ 1 := by
  have he : 2.7 < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have h3 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
  have h4 : 7 ≤ Real.exp 3 := by
    rw [h3]
    have : (2.7 : ℝ) ^ 3 ≤ Real.exp 1 ^ 3 := by gcongr
    linarith [show (2.7 : ℝ) ^ 3 = 19.683 by norm_num]
  rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos 3)]
  linarith

set_option maxHeartbeats 1000000 in
/-- The analytic heart: `N x ≤ x exp(-(log x)^(1/3) (log log x)^(1/3))` for large `x`. -/
lemma main_bound (x : ℝ) (hx : 1 < x) (hs : (64 : ℝ) ^ 3 ≤ Real.log (Real.log x)) :
    (OMA.S_oeis_a055940.N x : ℝ) ≤
      x * Real.exp (-(Real.log x ^ (1 / 3 : ℝ) * Real.log (Real.log x) ^ (1 / 3 : ℝ))) := by
  set t := Real.log x with ht
  set s := Real.log t with hsdef
  have hx0 : 0 < x := by linarith
  have ht0 : 0 < t := Real.log_pos hx
  have hs0 : 0 < s := lt_of_lt_of_le (by norm_num) hs
  have ht1 : 1 < t := by
    by_contra h
    push_neg at h
    have : s ≤ 0 := Real.log_nonpos ht0.le h
    linarith
  have ht2 : 2 ≤ t := by
    by_contra h
    push_neg at h
    have h1 := Real.log_lt_log ht0 h
    have h2 := Real.log_two_lt_d9
    linarith
  set a := t ^ (1 / 3 : ℝ) with hadef
  set b := s ^ (1 / 3 : ℝ) with hbdef
  have hb3 : b ^ 3 = s := by
    rw [hbdef, ← Real.rpow_natCast, ← Real.rpow_mul hs0.le]; norm_num
  have ha3 : a ^ 3 = t := by
    rw [hadef, ← Real.rpow_natCast, ← Real.rpow_mul ht0.le]; norm_num
  have ha_exp : a = Real.exp (b ^ 3 / 3) := by
    rw [hb3, hadef, Real.rpow_def_of_pos ht0, ← hsdef]
    ring_nf
  have hloga : Real.log a = b ^ 3 / 3 := by rw [ha_exp, Real.log_exp]
  have hb64 : 64 ≤ b := by
    have h1 : ((64 : ℝ) ^ 3) ^ (1 / 3 : ℝ) ≤ s ^ (1 / 3 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hs (by norm_num)
    have h2 : ((64 : ℝ) ^ 3) ^ (1 / 3 : ℝ) = 64 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    rw [h2] at h1
    exact h1
  have hb0 : 0 < b := by linarith
  have ha10 : b ^ 10 ≤ a := ha_exp ▸ grow b (by linarith)
  have ha0 : 0 < a := lt_of_lt_of_le (by positivity) ha10
  have hab8 : 8 * b ≤ a := (sc_b10 b hb64).trans ha10
  -- parameters
  set u := a / (4 * b) with hudef
  have hu2 : 2 ≤ u := by rw [hudef, le_div_iff₀ (by positivity)]; linarith
  have hu0 : 0 < u := by linarith
  have htu : t / u = 4 * a ^ 2 * b := by
    rw [hudef, ← ha3]; field_simp <;> ring
  set y := Real.exp (t / u) with hydef
  have hy1 : 1 ≤ y := Real.one_le_exp (by positivity)
  set K := ⌊u⌋₊ with hK
  set k := ⌊u / 2⌋₊ + 1 with hk
  have hKu : (K : ℝ) ≤ u := Nat.floor_le hu0.le
  have hK1 : u ≤ (K + 1 : ℕ) := by push_cast; exact (Nat.lt_floor_add_one u).le
  have hk1 : u / 2 ≤ (k : ℝ) := by
    rw [hk]; push_cast; exact (Nat.lt_floor_add_one (u / 2)).le
  have hyk : y ^ (k - 1) ≤ x ^ (1 / 2 : ℝ) := by
    have e1 : k - 1 = ⌊u / 2⌋₊ := by rw [hk]; omega
    rw [e1, hydef, ← Real.exp_nat_mul, Real.rpow_def_of_pos hx0, ← ht]
    apply Real.exp_le_exp.2
    have h1 : (⌊u / 2⌋₊ : ℝ) ≤ u / 2 := Nat.floor_le (by positivity)
    calc (⌊u / 2⌋₊ : ℝ) * (t / u) ≤ (u / 2) * (t / u) := by gcongr
      _ = t * (1 / 2) := by field_simp
  have hcount := count_bound x y hx.le hy1 K k hyk
  set X := ⌊x⌋₊ with hX
  have hX1 : 1 ≤ X := Nat.le_floor (by exact_mod_cast hx.le)
  have hXx : (X : ℝ) ≤ x := Nat.floor_le hx0.le
  have hX0 : (0 : ℝ) ≤ X := Nat.cast_nonneg X
  have hlogX : Real.log X ≤ t := Real.log_le_log (by exact_mod_cast hX1) hXx
  -- the prime reciprocal sum
  have hS0 : 0 ≤ S X := S_nonneg X
  have hSle : S X ≤ 4 * (2 + b ^ 3) := by
    have h1 := S_le X
    have h2 : Real.log (Nat.log 2 X) ≤ 1 + b ^ 3 := by
      rcases Nat.eq_zero_or_pos (Nat.log 2 X) with h0 | h0
      · rw [h0]; simp; positivity
      · have hL : (Nat.log 2 X : ℝ) * Real.log 2 ≤ t :=
          (nat_log_le X (by omega)).trans hlogX
        have hl2 : 0.69 < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
        have hL' : (Nat.log 2 X : ℝ) ≤ t / Real.log 2 := by
          rw [le_div_iff₀ (by linarith)]; exact hL
        have hLpos : (0 : ℝ) < Nat.log 2 X := by exact_mod_cast h0
        calc Real.log (Nat.log 2 X) ≤ Real.log (t / Real.log 2) := Real.log_le_log hLpos hL'
          _ = s - Real.log (Real.log 2) := by
              rw [Real.log_div ht0.ne' (by linarith)]
          _ ≤ 1 + b ^ 3 := by
              rw [hb3]
              have : -Real.log (Real.log 2) ≤ 1 := by
                rw [← Real.log_inv]
                have h3 := Real.log_le_sub_one_of_pos (inv_pos.2 (by linarith : (0 : ℝ) < Real.log 2))
                have h4 : (Real.log 2)⁻¹ ≤ 2 := by
                  rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
                linarith
              linarith
    linarith
  set C := Real.exp 1 * (4 * (2 + b ^ 3)) with hCdef
  have hC0 : 0 < C := by positivity
  have hC12 : C ≤ 12 * b ^ 3 := sc_C b hb64
  have hH : H X ≤ 1 + a ^ 3 := by rw [ha3]; exact (H_le X).trans (by linarith)
  have hH0 : 0 ≤ H X := H_nonneg X
  -- the decay of the factorial terms
  have decay : ∀ j : ℕ, a / (8 * b) ≤ (j : ℝ) →
      S X ^ j / j.factorial ≤ Real.exp (-(a * b ^ 2 / 32)) := by
    intro j hj
    have hj1 : 1 ≤ j := by
      have : (0 : ℝ) < j := lt_of_lt_of_le (by positivity) hj
      exact_mod_cast this
    calc S X ^ j / j.factorial ≤ (Real.exp 1 * S X / j) ^ j := fact_bound _ hS0 j hj1
      _ ≤ (C / j) ^ j := by
          apply pow_le_pow_left₀ (by positivity)
          rw [hCdef]
          gcongr
      _ ≤ Real.exp (-(a * b ^ 2 / 32)) := core_decay a b C j hb64 ha_exp hC0 hC12 hj
  have hk8 : a / (8 * b) ≤ (k : ℝ) := by
    have : a / (8 * b) = u / 2 := by rw [hudef]; field_simp; ring
    rw [this]; exact hk1
  have hK8 : a / (8 * b) ≤ ((K + 1 : ℕ) : ℝ) := by
    have : a / (8 * b) ≤ u := by rw [hudef]; apply div_le_div_of_nonneg_left ha0.le (by positivity); linarith
    exact this.trans hK1
  have d3 := decay k hk8
  have d5 := decay (K + 1) hK8
  -- elementary comparisons
  set E := Real.exp (-(a * b + 3)) with hEdef
  have hE0 : 0 < E := Real.exp_pos _
  have hab4 : 4 ≤ a * b := sc_ab a b hb64 hab8
  have hl2 : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9; linarith
  have hdec : Real.exp (-(a * b ^ 2 / 32)) ≤ E := by
    apply Real.exp_le_exp.2
    have : a * b + 3 ≤ a * b ^ 2 / 32 := sc_dec a b hb64 hab8
    linarith
  have hdecH : (1 + a ^ 3) * Real.exp (-(a * b ^ 2 / 32)) ≤ E := by
    have hlog1 : Real.log (1 + a ^ 3) ≤ 1 + b ^ 3 := by
      have h1 : 1 + a ^ 3 ≤ 2 * a ^ 3 := by
        have : 1 ≤ a ^ 3 := one_le_pow₀ (by linarith)
        linarith
      calc Real.log (1 + a ^ 3) ≤ Real.log (2 * a ^ 3) := Real.log_le_log (by positivity) h1
        _ = Real.log 2 + 3 * Real.log a := by
            rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; push_cast; ring
        _ ≤ 1 + b ^ 3 := by rw [hloga]; linarith
    calc (1 + a ^ 3) * Real.exp (-(a * b ^ 2 / 32))
        = Real.exp (Real.log (1 + a ^ 3) - a * b ^ 2 / 32) := by
          rw [Real.exp_sub, Real.exp_log (by positivity), Real.exp_neg]; ring
      _ ≤ E := by
          apply Real.exp_le_exp.2
          have : a * b + 3 + (1 + b ^ 3) ≤ a * b ^ 2 / 32 := sc_decH a b hb64 ha10
          linarith
  -- the seven terms
  have T1 : x ^ (3 / 4 : ℝ) ≤ x * E := by
    rw [Real.rpow_def_of_pos hx0, hEdef, ← ht]
    calc Real.exp (t * (3 / 4)) = Real.exp t * Real.exp (-(t / 4)) := by
          rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp t * Real.exp (-(a * b + 3)) := by
          gcongr
          have : a * b + 3 ≤ t / 4 := by
            have := sc_cube a b hb64 hab8; rw [← ha3]; linarith
          linarith
      _ = x * Real.exp (-(a * b + 3)) := by rw [ht, Real.exp_log hx0]
  have T2 : 2 * (X : ℝ) / x ^ (1 / 8 : ℝ) ≤ x * E := by
    have hx8 : 0 < x ^ (1 / 8 : ℝ) := Real.rpow_pos_of_pos hx0 _
    rw [div_le_iff₀ hx8]
    calc 2 * (X : ℝ) ≤ 2 * x := by linarith
      _ ≤ x * E * x ^ (1 / 8 : ℝ) := by
          rw [Real.rpow_def_of_pos hx0, hEdef, ← ht]
          have : 2 ≤ Real.exp (-(a * b + 3)) * Real.exp (t * (1 / 8)) := by
            rw [← Real.exp_add]
            have h1 : Real.log 2 ≤ -(a * b + 3) + t * (1 / 8) := by
              have : a * b + 4 ≤ t / 8 := by
                have := sc_cube a b hb64 hab8; rw [← ha3]; linarith
              linarith
            calc (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
              _ ≤ _ := Real.exp_le_exp.2 h1
          calc 2 * x = x * 2 := by ring
            _ ≤ x * (Real.exp (-(a * b + 3)) * Real.exp (t * (1 / 8))) := by gcongr
            _ = x * Real.exp (-(a * b + 3)) * Real.exp (t * (1 / 8)) := by ring
  have T3 : (X : ℝ) * (S X ^ k / k.factorial) ≤ x * E := by
    have h1 : 0 ≤ S X ^ k / k.factorial := by positivity
    calc (X : ℝ) * (S X ^ k / k.factorial) ≤ x * (S X ^ k / k.factorial) := by gcongr
      _ ≤ x * E := by gcongr; exact d3.trans hdec
  have T4 : 2 * (X : ℝ) / y ≤ x * E := by
    have hy0 : 0 < y := Real.exp_pos _
    rw [div_le_iff₀ hy0]
    calc 2 * (X : ℝ) ≤ 2 * x := by linarith
      _ ≤ x * E * y := by
          rw [hydef, hEdef, htu]
          have : 2 ≤ Real.exp (-(a * b + 3)) * Real.exp (4 * a ^ 2 * b) := by
            rw [← Real.exp_add]
            have h1 : Real.log 2 ≤ -(a * b + 3) + 4 * a ^ 2 * b := by
              have : a * b + 4 ≤ 4 * a ^ 2 * b := by
                have := sc_sq a b hb64 hab8
                have : 0 ≤ a ^ 2 * b := by positivity
                linarith
              linarith
            calc (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
              _ ≤ _ := Real.exp_le_exp.2 h1
          calc 2 * x = x * 2 := by ring
            _ ≤ x * (Real.exp (-(a * b + 3)) * Real.exp (4 * a ^ 2 * b)) := by gcongr
            _ = x * Real.exp (-(a * b + 3)) * Real.exp (4 * a ^ 2 * b) := by ring
  have T5 : (X : ℝ) * (S X ^ (K + 1) / (K + 1).factorial) ≤ x * E := by
    have h1 : 0 ≤ S X ^ (K + 1) / (K + 1).factorial := by positivity
    calc (X : ℝ) * (S X ^ (K + 1) / (K + 1).factorial)
        ≤ x * (S X ^ (K + 1) / (K + 1).factorial) := by gcongr
      _ ≤ x * E := by gcongr; exact d5.trans hdec
  have T6 : (X : ℝ) * (H X * (S X ^ (K + 1) / (K + 1).factorial)) ≤ x * E := by
    have h1 : 0 ≤ S X ^ (K + 1) / (K + 1).factorial := by positivity
    calc (X : ℝ) * (H X * (S X ^ (K + 1) / (K + 1).factorial))
        ≤ x * ((1 + a ^ 3) * Real.exp (-(a * b ^ 2 / 32))) := by
          gcongr
      _ ≤ x * E := by gcongr
  have T7 : ((X : ℝ) / y) * ((((Nat.log 2 (2 * X ^ 3) + 1) ^ 2) ^ (K * K + 2 * K) : ℕ) : ℝ)
      ≤ x * E := by
    set J := K * K + 2 * K with hJ
    have hJu : (J : ℝ) ≤ 2 * u ^ 2 := by rw [hJ]; exact sc_J K u hKu hu2
    have hlog2X : ((Nat.log 2 (2 * X ^ 3) : ℕ) : ℝ) + 1 ≤ 6 * t := by
      have h1 := nat_log_le (2 * X ^ 3) (by positivity)
      have h2 : Real.log ((2 * X ^ 3 : ℕ) : ℝ) ≤ Real.log 2 + 3 * t := by
        push_cast
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
        push_cast
        linarith
      have hl2 : 0.69 < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
      have h3 : ((Nat.log 2 (2 * X ^ 3) : ℕ) : ℝ) ≤ (Real.log 2 + 3 * t) / Real.log 2 := by
        rw [le_div_iff₀ (by linarith)]; linarith
      have h4 : (Real.log 2 + 3 * t) / Real.log 2 ≤ 1 + 5 * t := sc_log2X t ht1
      linarith
    have hD : ((((Nat.log 2 (2 * X ^ 3) + 1) ^ 2) ^ J : ℕ) : ℝ) ≤ Real.exp (3 * a ^ 2 * b / 8) := by
      push_cast
      have h0 : (0 : ℝ) ≤ ((Nat.log 2 (2 * X ^ 3) : ℕ) : ℝ) + 1 := by positivity
      calc ((((Nat.log 2 (2 * X ^ 3) : ℕ) : ℝ) + 1) ^ 2) ^ J ≤ ((6 * t) ^ 2) ^ J := by gcongr
        _ = Real.exp (J * Real.log ((6 * t) ^ 2)) := by
            rw [← Real.log_pow, Real.exp_log (by positivity)]
        _ ≤ Real.exp (3 * a ^ 2 * b / 8) := by
            apply Real.exp_le_exp.2
            have hl : Real.log ((6 * t) ^ 2) ≤ 3 * b ^ 3 := by
              rw [Real.log_pow, Real.log_mul (by norm_num) ht0.ne', ← hsdef, ← hb3]
              have : Real.log 6 ≤ 5 := by
                have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 6); linarith
              have hb3' : (64 : ℝ) ^ 3 ≤ b ^ 3 := by gcongr
              push_cast
              linarith
            have hJ0 : (0 : ℝ) ≤ J := Nat.cast_nonneg J
            calc (J : ℝ) * Real.log ((6 * t) ^ 2) ≤ (2 * u ^ 2) * (3 * b ^ 3) :=
                  mul_le_mul hJu hl (by
                    rw [Real.log_pow]; push_cast
                    exact mul_nonneg (by norm_num) (Real.log_nonneg (by linarith))) (by positivity)
              _ = 3 * a ^ 2 * b / 8 := by rw [hudef]; field_simp; ring
    have hy0 : 0 < y := Real.exp_pos _
    calc ((X : ℝ) / y) * ((((Nat.log 2 (2 * X ^ 3) + 1) ^ 2) ^ J : ℕ) : ℝ)
        ≤ (x / y) * Real.exp (3 * a ^ 2 * b / 8) := by gcongr
      _ = x * Real.exp (-(4 * a ^ 2 * b) + 3 * a ^ 2 * b / 8) := by
          rw [hydef, htu, Real.exp_add, Real.exp_neg]; ring
      _ ≤ x * E := by
          rw [hEdef]
          gcongr
          have : a * b + 3 ≤ 4 * a ^ 2 * b - 3 * a ^ 2 * b / 8 := by
            have := sc_sq a b hb64 hab8; linarith
          linarith
  -- conclusion
  have hsum : (OMA.S_oeis_a055940.N x : ℝ) ≤ 7 * (x * E) := by linarith
  have h7 : 7 * E ≤ Real.exp (-(a * b)) := by
    rw [hEdef, show -(a * b + 3) = -(a * b) + -3 by ring, Real.exp_add]
    calc 7 * (Real.exp (-(a * b)) * Real.exp (-3)) = Real.exp (-(a * b)) * (7 * Real.exp (-3)) := by
          ring
      _ ≤ Real.exp (-(a * b)) * 1 := mul_le_mul_of_nonneg_left sc_seven (Real.exp_pos _).le
      _ = Real.exp (-(a * b)) := mul_one _
  calc (OMA.S_oeis_a055940.N x : ℝ) ≤ 7 * (x * E) := hsum
    _ = x * (7 * E) := by ring
    _ ≤ x * Real.exp (-(a * b)) := by gcongr


lemma const_le_one : (1 / 3 : ℝ) * Real.log 8 ^ (1 / 3 : ℝ) ≤ 1 := by
  have h8 : 0 ≤ Real.log 8 := Real.log_nonneg (by norm_num)
  have h27 : Real.log 8 ≤ 27 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 8); linarith
  have h1 : Real.log 8 ^ (1 / 3 : ℝ) ≤ (27 : ℝ) ^ (1 / 3 : ℝ) :=
    Real.rpow_le_rpow h8 h27 (by norm_num)
  have h2 : (27 : ℝ) ^ (1 / 3 : ℝ) = 3 := by
    rw [show (27 : ℝ) = 3 ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  rw [h2] at h1
  linarith

lemma partA : ∃ f : ℝ → ℝ, Filter.Tendsto f Filter.atTop (nhds 0) ∧
    ∀ᶠ x in Filter.atTop, (OMA.S_oeis_a055940.N x : ℝ) ≤
      x * Real.exp (-(((1 / 3 : ℝ) * Real.log 8 ^ (1 / 3 : ℝ) + f x) *
        Real.log x ^ (1 / 3 : ℝ) * Real.log (Real.log x) ^ (1 / 3 : ℝ))) := by
  refine ⟨fun _ => 0, tendsto_const_nhds, ?_⟩
  have h1 : ∀ᶠ x in Filter.atTop, (1 : ℝ) < x := Filter.eventually_gt_atTop 1
  have h2 : ∀ᶠ x in Filter.atTop, (64 : ℝ) ^ 3 ≤ Real.log (Real.log x) :=
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop _
  filter_upwards [h1, h2] with x hx hs
  have hmain := main_bound x hx hs
  have hlx : 0 ≤ Real.log x := Real.log_nonneg hx.le
  have hllx : 0 ≤ Real.log (Real.log x) := le_trans (by positivity) hs
  have ha : 0 ≤ Real.log x ^ (1 / 3 : ℝ) := Real.rpow_nonneg hlx _
  have hb : 0 ≤ Real.log (Real.log x) ^ (1 / 3 : ℝ) := Real.rpow_nonneg hllx _
  have hab : 0 ≤ Real.log x ^ (1 / 3 : ℝ) * Real.log (Real.log x) ^ (1 / 3 : ℝ) := mul_nonneg ha hb
  have hc := const_le_one
  have hx0 : 0 ≤ x := by linarith
  calc (OMA.S_oeis_a055940.N x : ℝ)
      ≤ x * Real.exp (-(Real.log x ^ (1 / 3 : ℝ) * Real.log (Real.log x) ^ (1 / 3 : ℝ))) := hmain
    _ ≤ x * Real.exp (-(((1 / 3 : ℝ) * Real.log 8 ^ (1 / 3 : ℝ) + 0) *
          Real.log x ^ (1 / 3 : ℝ) * Real.log (Real.log x) ^ (1 / 3 : ℝ))) := by
        apply mul_le_mul_of_nonneg_left _ hx0
        apply Real.exp_le_exp.2
        have : ((1 / 3 : ℝ) * Real.log 8 ^ (1 / 3 : ℝ) + 0) * Real.log x ^ (1 / 3 : ℝ) *
            Real.log (Real.log x) ^ (1 / 3 : ℝ) =
            ((1 / 3 : ℝ) * Real.log 8 ^ (1 / 3 : ℝ)) *
              (Real.log x ^ (1 / 3 : ℝ) * Real.log (Real.log x) ^ (1 / 3 : ℝ)) := by ring
        rw [this]
        have := mul_le_mul_of_nonneg_right hc hab
        linarith

end A055940

theorem OMA.solution : type_of% @OMA.S_oeis_a055940.main := by
  refine ⟨A055940.partA, ?_, ?_⟩
  · exact fun m hm hp hq => A055940.partB m hm hp hq
  · exact A055940.partC
