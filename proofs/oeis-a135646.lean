import OMAStatements.S_oeis_a135646

namespace OMA.P_oeis_a135646

open Filter Topology BigOperators
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta
open OMA.S_oeis_a135646

/-! ### Part 1: Exact algebraic identity -/

private lemma part1 (m n : ℕ) :
    (m : ℝ) * (n : ℝ) -
      ∑ i ∈ Finset.Icc 1 m, ((i : ℝ) - (Nat.totient i : ℝ)) * ((n : ℝ) / (i : ℝ)) =
    (n : ℝ) * ∑ i ∈ Finset.Icc 1 m, (Nat.totient i : ℝ) / (i : ℝ) := by
  have hterm :
      ∑ i ∈ Finset.Icc 1 m, ((i : ℝ) - (Nat.totient i : ℝ)) * ((n : ℝ) / (i : ℝ)) =
      ∑ i ∈ Finset.Icc 1 m, ((n : ℝ) - (n : ℝ) * ((Nat.totient i : ℝ) / (i : ℝ))) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi0 : (i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hi).1; omega)
    field_simp [hi0]
  rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc,
    show m + 1 - 1 = m by omega, nsmul_eq_mul, ← Finset.mul_sum]
  ring

/-! ### Part 2: Elementary harmonic and `1 / k^2` tail bounds -/

private lemma sum_inv_le (M : ℕ) :
    ∑ g ∈ Finset.Icc 1 M, (1 : ℝ) / (g : ℝ) ≤ 2 * ((Nat.sqrt M : ℝ) + 1) := by
  set K : ℕ := Nat.sqrt M + 1
  have hKpos : (0 : ℝ) < K := by positivity
  have hMlt : M < K * K := Nat.lt_succ_sqrt M
  have hsplit :
      Finset.Icc 1 M =
        (Finset.Icc 1 M).filter (fun g => g ≤ K) ∪ (Finset.Icc 1 M).filter (fun g => ¬ g ≤ K) :=
    (Finset.filter_union_filter_not_eq (fun g => g ≤ K) (Finset.Icc 1 M)).symm
  rw [hsplit, Finset.sum_union (Finset.disjoint_filter_filter_not _ _ _)]
  have h1 : ∑ g ∈ (Finset.Icc 1 M).filter (fun g => g ≤ K), (1 : ℝ) / (g : ℝ) ≤ (K : ℝ) := by
    calc ∑ g ∈ (Finset.Icc 1 M).filter (fun g => g ≤ K), (1 : ℝ) / (g : ℝ)
        ≤ ∑ _g ∈ (Finset.Icc 1 M).filter (fun g => g ≤ K), (1 : ℝ) := by
          refine Finset.sum_le_sum fun g hg => ?_
          have hg1 : 1 ≤ g := (Finset.mem_Icc.mp (Finset.mem_filter.mp hg).1).1
          rw [div_le_one (Nat.cast_pos.mpr (by omega))]
          exact_mod_cast hg1
      _ = (((Finset.Icc 1 M).filter (fun g => g ≤ K)).card : ℝ) := by simp
      _ ≤ ((Finset.Icc 1 K).card : ℝ) := by
          exact_mod_cast Finset.card_le_card (fun g hg => by
            simp only [Finset.mem_filter, Finset.mem_Icc] at hg ⊢
            exact ⟨hg.1.1, hg.2⟩)
      _ = (K : ℝ) := by simp [Nat.card_Icc]
  have h2 : ∑ g ∈ (Finset.Icc 1 M).filter (fun g => ¬ g ≤ K), (1 : ℝ) / (g : ℝ) ≤ (K : ℝ) := by
    calc ∑ g ∈ (Finset.Icc 1 M).filter (fun g => ¬ g ≤ K), (1 : ℝ) / (g : ℝ)
        ≤ ∑ _g ∈ (Finset.Icc 1 M).filter (fun g => ¬ g ≤ K), (1 : ℝ) / (K : ℝ) := by
          refine Finset.sum_le_sum fun g hg => ?_
          have hgt : K < g := Nat.lt_of_not_le (Finset.mem_filter.mp hg).2
          exact one_div_le_one_div_of_le hKpos (by exact_mod_cast hgt.le)
      _ = (((Finset.Icc 1 M).filter (fun g => ¬ g ≤ K)).card : ℝ) * (1 / (K : ℝ)) := by
          simp [nsmul_eq_mul]
      _ ≤ (M : ℝ) * (1 / (K : ℝ)) := by
          gcongr
          have hcard : ((Finset.Icc 1 M).filter (fun g => ¬ g ≤ K)).card ≤ (Finset.Icc 1 M).card :=
            Finset.card_filter_le _ _
          simpa [Nat.card_Icc] using hcard
      _ ≤ (K : ℝ) := by
          rw [mul_one_div, div_le_iff₀ hKpos]
          exact_mod_cast hMlt.le
  have hKcast : (K : ℝ) = (Nat.sqrt M : ℝ) + 1 := by simp [K]
  linarith

private lemma sum_inv_sq_Ioc_le (K N : ℕ) (hK : 1 ≤ K) :
    ∑ g ∈ Finset.Ioc K N, (1 : ℝ) / (g : ℝ) ^ 2 ≤ 1 / (K : ℝ) := by
  have htele : ∀ m : ℕ, K ≤ m →
      ∑ g ∈ Finset.Ioc K m, (1 : ℝ) / (g : ℝ) ^ 2 ≤ 1 / (K : ℝ) - 1 / (m : ℝ) := by
    intro m
    induction m with
    | zero => intro hm; omega
    | succ r ihr =>
      intro hr
      by_cases hKr : K ≤ r
      · have hI : Finset.Ioc K (r + 1) = insert (r + 1) (Finset.Ioc K r) := by
          ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
        rw [hI, Finset.sum_insert (by simp)]
        have hrpos : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
        have hr1pos : (0 : ℝ) < (r : ℝ) + 1 := by positivity
        have hstep : (1 : ℝ) / ((r + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (r : ℝ) - 1 / ((r + 1 : ℕ) : ℝ) := by
          push_cast
          rw [div_sub_div _ _ hrpos.ne' hr1pos.ne', div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
        linarith [ihr hKr]
      · have hEq : r + 1 = K := by omega
        rw [hEq, Finset.Ioc_eq_empty (by omega)]; simp
  by_cases hKN : K ≤ N
  · have hle := htele N hKN
    have hnonneg : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
    linarith
  · rw [Finset.Ioc_eq_empty (by omega), Finset.sum_empty]; positivity

private lemma sum_inv_sq_Icc_le (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) ^ 2 ≤ 2 := by
  by_cases hN : N = 0
  · subst hN; simp
  · have hsplit : Finset.Icc 1 N = insert 1 (Finset.Ioc 1 N) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have htail := sum_inv_sq_Ioc_le 1 N le_rfl
    norm_num at htail ⊢
    linarith

/-! ### Part 3: Dirichlet series of `μ(g) / g^2` equals `6 / π^2` -/

private lemma moebius_sum_divisors (d : ℕ) :
    ∑ g ∈ d.divisors, (μ g : ℤ) = if d = 1 then 1 else 0 := by
  have h := congrArg (fun f : ArithmeticFunction ℤ => f d) ArithmeticFunction.moebius_mul_coe_zeta
  simp only [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply,
    ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply] at h
  rw [← h]
  rw [Nat.sum_divisorsAntidiagonal (f := fun x y => μ x * ((if y = 0 then 0 else 1 : ℕ) : ℤ))]
  refine Finset.sum_congr rfl fun g hg => ?_
  have hd0 : d ≠ 0 := (Nat.mem_divisors.mp hg).2
  have hgdvd : g ∣ d := (Nat.mem_divisors.mp hg).1
  have hq0 : d / g ≠ 0 := by
    intro hq
    have := Nat.mul_div_cancel' hgdvd
    rw [hq, mul_zero] at this
    exact hd0 this.symm
  simp [hq0]

private lemma moebius_div_sq_prod_close (N : ℕ) (hN : 1 ≤ N) :
    |(∑ g ∈ Finset.Icc 1 N, (μ g : ℝ) / (g : ℝ) ^ 2) *
      (∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) ^ 2) - 1| ≤
      4 / (Nat.sqrt N : ℝ) := by
  set K : ℕ := Nat.sqrt N
  have hK1 : 1 ≤ K := Nat.le_sqrt.mpr (by simpa using hN)
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr (by omega)
  -- Expand product as double sum over Icc 1 N ×ˢ Icc 1 N
  have hprod :
      (∑ g ∈ Finset.Icc 1 N, (μ g : ℝ) / (g : ℝ) ^ 2) *
        (∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) ^ 2) =
      ∑ p ∈ Finset.Icc 1 N ×ˢ Finset.Icc 1 N,
        (μ p.1 : ℝ) / ((p.1 : ℝ) ^ 2 * (p.2 : ℝ) ^ 2) := by
    rw [Finset.sum_product, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun k _ => by ring
  rw [hprod]
  -- Split pairs into p.1 * p.2 ≤ N and N < p.1 * p.2
  have hsplit :
      Finset.Icc 1 N ×ˢ Finset.Icc 1 N =
        (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter (fun p => p.1 * p.2 ≤ N) ∪
        (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter (fun p => ¬ p.1 * p.2 ≤ N) :=
    (Finset.filter_union_filter_not_eq (fun p : ℕ × ℕ => p.1 * p.2 ≤ N) _).symm
  rw [hsplit, Finset.sum_union (Finset.disjoint_filter_filter_not _ _ _)]
  -- The first part equals 1!
  have hmain :
      ∑ p ∈ (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter (fun p => p.1 * p.2 ≤ N),
        (μ p.1 : ℝ) / ((p.1 : ℝ) ^ 2 * (p.2 : ℝ) ^ 2) = 1 := by
    have hfib :
        ∑ p ∈ (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter (fun p => p.1 * p.2 ≤ N),
          (μ p.1 : ℝ) / ((p.1 : ℝ) ^ 2 * (p.2 : ℝ) ^ 2) =
        ∑ d ∈ Finset.Icc 1 N,
          ∑ p ∈ ((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter (fun p => p.1 * p.2 ≤ N)).filter
            (fun p => p.1 * p.2 = d),
            (μ p.1 : ℝ) / ((p.1 : ℝ) ^ 2 * (p.2 : ℝ) ^ 2) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : ℕ × ℕ => p.1 * p.2)]
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp ⊢
      exact ⟨Nat.mul_pos (by omega) (by omega), hp.2⟩
    rw [hfib]
    have hinner : ∀ d ∈ Finset.Icc 1 N,
        ∑ p ∈ ((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter (fun p => p.1 * p.2 ≤ N)).filter
          (fun p => p.1 * p.2 = d),
          (μ p.1 : ℝ) / ((p.1 : ℝ) ^ 2 * (p.2 : ℝ) ^ 2) =
        if d = 1 then 1 else 0 := by
      intro d hd
      have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
      have hdN : d ≤ N := (Finset.mem_Icc.mp hd).2
      have hbij :
          ∑ p ∈ ((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter (fun p => p.1 * p.2 ≤ N)).filter
            (fun p => p.1 * p.2 = d),
            (μ p.1 : ℝ) / ((p.1 : ℝ) ^ 2 * (p.2 : ℝ) ^ 2) =
          ∑ g ∈ d.divisors, (μ g : ℝ) / (d : ℝ) ^ 2 := by
        refine Finset.sum_bij (fun p _ => p.1) ?_ ?_ ?_ ?_
        · intro p hp
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
          exact Nat.mem_divisors.mpr ⟨⟨p.2, hp.2.symm⟩, by omega⟩
        · intro p1 hp1 p2 hp2 hEq
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp1 hp2
          have h1 : p1.1 * p1.2 = p2.1 * p2.2 := hp1.2.trans hp2.2.symm
          rw [hEq] at h1
          have h2 : p1.2 = p2.2 := Nat.eq_of_mul_eq_mul_left (by omega) h1
          exact Prod.ext hEq h2
        · intro g hg
          have hgdvd : g ∣ d := (Nat.mem_divisors.mp hg).1
          have hg0 : g ≠ 0 := ne_zero_of_dvd_ne_zero (by omega) hgdvd
          have hq0 : d / g ≠ 0 := by
            intro hq; have := Nat.mul_div_cancel' hgdvd; rw [hq, mul_zero] at this; omega
          have hq1 : 1 ≤ d / g := Nat.pos_of_ne_zero hq0
          refine ⟨(g, d / g), ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
          refine ⟨⟨⟨⟨by omega, (Nat.le_of_dvd (by omega) hgdvd).trans hdN⟩,
            ⟨hq1, (Nat.div_le_self d g).trans hdN⟩⟩, ?_⟩, Nat.mul_div_cancel' hgdvd⟩
          rw [Nat.mul_div_cancel' hgdvd]; exact hdN
        · intro p hp
          simp only [Finset.mem_filter] at hp
          have hmul : ((p.1 : ℝ) * (p.2 : ℝ)) ^ 2 = (d : ℝ) ^ 2 := by
            rw [← Nat.cast_mul, hp.2]
          rw [← mul_pow, hmul]
      rw [hbij, ← Finset.sum_div]
      have hms : (∑ g ∈ d.divisors, (μ g : ℝ)) = if d = 1 then 1 else 0 := by
        have := congrArg (fun z : ℤ => (z : ℝ)) (moebius_sum_divisors d)
        push_cast at this
        split_ifs at this ⊢ <;> simpa using this
      rw [hms]
      split_ifs with h1
      · subst h1; norm_num
      · simp
    rw [Finset.sum_congr rfl hinner]
    simp [Finset.mem_Icc, hN]
  rw [hmain, add_sub_cancel_left]
  -- Bound the tail E = {p ∈ Icc 1 N ×ˢ Icc 1 N | N < p.1 * p.2}
  set E := (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter (fun p => ¬ p.1 * p.2 ≤ N)
  have hsub : E ⊆ (Finset.Ioc K N ×ˢ Finset.Icc 1 N) ∪ (Finset.Icc 1 N ×ˢ Finset.Ioc K N) := by
    intro p hp
    simp only [E, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_union,
      Finset.mem_Ioc] at hp ⊢
    by_cases h1 : K < p.1
    · exact Or.inl ⟨⟨h1, hp.1.1.2⟩, hp.1.2⟩
    · refine Or.inr ⟨hp.1.1, ⟨?_, hp.1.2.2⟩⟩
      by_contra h2
      have : p.1 * p.2 ≤ K * K := Nat.mul_le_mul (by omega) (by omega)
      have hKK : K * K ≤ N := Nat.sqrt_le N
      omega
  calc |∑ p ∈ E, (μ p.1 : ℝ) / ((p.1 : ℝ) ^ 2 * (p.2 : ℝ) ^ 2)|
      ≤ ∑ p ∈ E, |(μ p.1 : ℝ) / ((p.1 : ℝ) ^ 2 * (p.2 : ℝ) ^ 2)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ E, (1 : ℝ) / ((p.1 : ℝ) ^ 2 * (p.2 : ℝ) ^ 2) := by
        refine Finset.sum_le_sum fun p _ => ?_
        rw [abs_div, abs_of_nonneg (show (0 : ℝ) ≤ (p.1 : ℝ) ^ 2 * (p.2 : ℝ) ^ 2 by positivity)]
        gcongr
        have hmu : |(μ p.1 : ℤ)| ≤ 1 := ArithmeticFunction.abs_moebius_le_one
        exact_mod_cast hmu
    _ ≤ ∑ p ∈ (Finset.Ioc K N ×ˢ Finset.Icc 1 N) ∪ (Finset.Icc 1 N ×ˢ Finset.Ioc K N),
          (1 : ℝ) / ((p.1 : ℝ) ^ 2 * (p.2 : ℝ) ^ 2) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ (∑ p ∈ Finset.Ioc K N ×ˢ Finset.Icc 1 N, (1 : ℝ) / ((p.1 : ℝ) ^ 2 * (p.2 : ℝ) ^ 2)) +
        (∑ p ∈ Finset.Icc 1 N ×ˢ Finset.Ioc K N, (1 : ℝ) / ((p.1 : ℝ) ^ 2 * (p.2 : ℝ) ^ 2)) := by
        have hinter : 0 ≤ ∑ p ∈ (Finset.Ioc K N ×ˢ Finset.Icc 1 N) ∩ (Finset.Icc 1 N ×ˢ Finset.Ioc K N),
            (1 : ℝ) / ((p.1 : ℝ) ^ 2 * (p.2 : ℝ) ^ 2) :=
          Finset.sum_nonneg fun _ _ => by positivity
        linarith [Finset.sum_union_inter (s₁ := Finset.Ioc K N ×ˢ Finset.Icc 1 N)
          (s₂ := Finset.Icc 1 N ×ˢ Finset.Ioc K N)
          (f := fun p : ℕ × ℕ => (1 : ℝ) / ((p.1 : ℝ) ^ 2 * (p.2 : ℝ) ^ 2))]
    _ = (∑ g ∈ Finset.Ioc K N, (1 : ℝ) / (g : ℝ) ^ 2) *
          (∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) ^ 2) +
        (∑ g ∈ Finset.Icc 1 N, (1 : ℝ) / (g : ℝ) ^ 2) *
          (∑ k ∈ Finset.Ioc K N, (1 : ℝ) / (k : ℝ) ^ 2) := by
        congr 1 <;>
          (rw [Finset.sum_product, Finset.sum_mul_sum]
           refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun k _ => by ring)
    _ ≤ (1 / (K : ℝ)) * 2 + 2 * (1 / (K : ℝ)) := by
        have htail := sum_inv_sq_Ioc_le K N hK1
        have hfull := sum_inv_sq_Icc_le N
        have htail0 : 0 ≤ ∑ g ∈ Finset.Ioc K N, (1 : ℝ) / (g : ℝ) ^ 2 :=
          Finset.sum_nonneg fun _ _ => by positivity
        have hfull0 : 0 ≤ ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) ^ 2 :=
          Finset.sum_nonneg fun _ _ => by positivity
        nlinarith
    _ = 4 / (K : ℝ) := by ring

private lemma tendsto_moebius_div_sq :
    Tendsto (fun N : ℕ => ∑ g ∈ Finset.Icc 1 N, (μ g : ℝ) / (g : ℝ) ^ 2)
      atTop (𝓝 (6 / Real.pi ^ 2)) := by
  have hζ : HasSum (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) (Real.pi ^ 2 / 6) := hasSum_zeta_two
  have hB : Tendsto (fun N : ℕ => ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) ^ 2)
      atTop (𝓝 (Real.pi ^ 2 / 6)) := by
    have h1 := hζ.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
    refine h1.congr fun N => ?_
    have hEq : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by
      ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [Function.comp_apply, hEq, Finset.sum_insert (by simp)]
    simp
  have hpi : Real.pi ^ 2 / 6 ≠ 0 := by positivity
  -- Show (A_N * B_N) → 1
  have hAB : Tendsto (fun N : ℕ =>
      (∑ g ∈ Finset.Icc 1 N, (μ g : ℝ) / (g : ℝ) ^ 2) *
      (∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) ^ 2)) atTop (𝓝 1) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨K0, hK0⟩ := exists_nat_gt (4 / ε)
    refine ⟨(K0 + 1) ^ 2, fun N hN => ?_⟩
    have hN1 : 1 ≤ N := by
      have : 1 ≤ (K0 + 1) ^ 2 := Nat.one_le_pow 2 (K0 + 1) (by omega)
      omega
    have hKge : K0 + 1 ≤ Nat.sqrt N := Nat.le_sqrt.mpr (by simpa [sq] using hN)
    rw [Real.dist_eq]
    calc |(∑ g ∈ Finset.Icc 1 N, (μ g : ℝ) / (g : ℝ) ^ 2) *
            (∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) ^ 2) - 1|
        ≤ 4 / (Nat.sqrt N : ℝ) := moebius_div_sq_prod_close N hN1
      _ < ε := by
          have hsqpos : (0 : ℝ) < (Nat.sqrt N : ℝ) := Nat.cast_pos.mpr (by omega)
          rw [div_lt_iff₀ hsqpos]
          have h1 : 4 < (K0 : ℝ) * ε := (div_lt_iff₀ hε).mp hK0
          have h2 : (K0 : ℝ) < (Nat.sqrt N : ℝ) := by exact_mod_cast (by omega : K0 < Nat.sqrt N)
          nlinarith
  have hdiv : Tendsto (fun N : ℕ =>
      ((∑ g ∈ Finset.Icc 1 N, (μ g : ℝ) / (g : ℝ) ^ 2) *
       (∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) ^ 2)) /
      (∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) ^ 2))
      atTop (𝓝 (1 / (Real.pi ^ 2 / 6))) := hAB.div hB hpi
  have hev : ∀ᶠ N in atTop,
      ((∑ g ∈ Finset.Icc 1 N, (μ g : ℝ) / (g : ℝ) ^ 2) *
       (∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) ^ 2)) /
      (∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) ^ 2) =
      ∑ g ∈ Finset.Icc 1 N, (μ g : ℝ) / (g : ℝ) ^ 2 := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hBpos : 0 < ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) ^ 2 :=
      Finset.sum_pos (fun k hk => by
        have := (Finset.mem_Icc.mp hk).1; positivity) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hN⟩⟩
    exact mul_div_cancel_right₀ _ hBpos.ne'
  have hlim := hdiv.congr' hev
  rwa [show (1 : ℝ) / (Real.pi ^ 2 / 6) = 6 / Real.pi ^ 2 by ring] at hlim

/-! ### Part 4: Möbius formulas for `∑ φ(i)/i` and `a(m, n)` -/

private lemma card_Icc_dvd (m g : ℕ) (hg : 1 ≤ g) :
    ((Finset.Icc 1 m).filter (fun i => g ∣ i)).card = m / g := by
  have hbij :
      ((Finset.Icc 1 m).filter (fun i => g ∣ i)).card = (Finset.Icc 1 (m / g)).card := by
    refine Finset.card_bij (fun i _ => i / g) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_Icc] at hi ⊢
      have h1 : 1 ≤ i / g := by
        rcases hi.2 with ⟨k, rfl⟩
        have hk : 1 ≤ k := by
          by_contra h0; push_neg at h0
          have : k = 0 := by omega
          subst this; omega
        rw [Nat.mul_div_cancel_left _ (by omega)]; exact hk
      exact ⟨h1, Nat.div_le_div_right hi.1.2⟩
    · intro i1 hi1 i2 hi2 hEq
      simp only [Finset.mem_filter] at hi1 hi2
      rw [← Nat.mul_div_cancel' hi1.2, ← Nat.mul_div_cancel' hi2.2, hEq]
    · intro k hk
      simp only [Finset.mem_Icc] at hk
      refine ⟨g * k, ?_, Nat.mul_div_cancel_left k (by omega)⟩
      simp only [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨Nat.mul_pos (by omega) (by omega), ?_⟩, dvd_mul_right g k⟩
      calc g * k ≤ g * (m / g) := Nat.mul_le_mul_left g hk.2
        _ ≤ m := Nat.mul_div_le m g
  rw [hbij, Nat.card_Icc]; simp

private lemma totient_div_eq_moebius (i : ℕ) (hi : 1 ≤ i) :
    (Nat.totient i : ℝ) / (i : ℝ) = ∑ d ∈ i.divisors, (μ d : ℝ) / (d : ℝ) := by
  have hinv : (Nat.totient i : ℤ) = ∑ d ∈ i.divisors, (μ d : ℤ) * ((i / d : ℕ) : ℤ) := by
    have hsum : ∀ n : ℕ, 0 < n → ∑ d ∈ n.divisors, (Nat.totient d : ℤ) = (n : ℤ) := fun n _ => by
      exact_mod_cast Nat.sum_totient n
    have hmob := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq (R := ℤ)
      (f := fun n => (Nat.totient n : ℤ)) (g := fun n => (n : ℤ))).mp hsum i (by omega)
    rw [← hmob]
    simp only [Int.cast_id]
    rw [Nat.sum_divisorsAntidiagonal (f := fun x y => (μ x : ℤ) * (y : ℤ))]
  have hi0 : (i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hinvR : (Nat.totient i : ℝ) = ∑ d ∈ i.divisors, (μ d : ℝ) * ((i / d : ℕ) : ℝ) := by
    have h := congrArg (fun z : ℤ => (z : ℝ)) hinv
    push_cast at h
    exact h
  rw [hinvR, Finset.sum_div]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdvd : d ∣ i := (Nat.mem_divisors.mp hd).1
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_zero_of_dvd_ne_zero (by omega) hdvd)
  have hdiv : ((i / d : ℕ) : ℝ) = (i : ℝ) / (d : ℝ) := by
    rw [eq_div_iff hd0, ← Nat.cast_mul, Nat.div_mul_cancel hdvd]
  rw [hdiv]
  field_simp [hi0, hd0]

private lemma sum_totient_div_eq (m : ℕ) :
    ∑ i ∈ Finset.Icc 1 m, (Nat.totient i : ℝ) / (i : ℝ) =
      ∑ d ∈ Finset.Icc 1 m, ((μ d : ℝ) / (d : ℝ)) * ((m / d : ℕ) : ℝ) := by
  have h1 :
      ∑ i ∈ Finset.Icc 1 m, (Nat.totient i : ℝ) / (i : ℝ) =
      ∑ i ∈ Finset.Icc 1 m, ∑ d ∈ Finset.Icc 1 m,
        if d ∣ i then (μ d : ℝ) / (d : ℝ) else 0 := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    have him : i ≤ m := (Finset.mem_Icc.mp hi).2
    rw [totient_div_eq_moebius i hi1, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext d
    simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨hdvd, _⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hdvd (by omega), (Nat.le_of_dvd (by omega) hdvd).trans him⟩, hdvd⟩
    · rintro ⟨_, hdvd⟩
      exact ⟨hdvd, by omega⟩
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
    card_Icc_dvd m d (Finset.mem_Icc.mp hd).1, mul_comm]

private lemma a_eq_moebius (m n : ℕ) :
    (a m n : ℝ) =
      ∑ g ∈ Finset.Icc 1 (min m n),
        (μ g : ℝ) * ((m / g : ℕ) : ℝ) * ((n / g : ℕ) : ℝ) := by
  have hint :
      (a m n : ℤ) =
        ∑ g ∈ Finset.Icc 1 (min m n),
          (μ g : ℤ) * ((m / g : ℕ) : ℤ) * ((n / g : ℕ) : ℤ) := by
    unfold a
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
    have h1 :
        ∑ p ∈ Finset.Icc 1 m ×ˢ Finset.Icc 1 n, (if Nat.Coprime p.1 p.2 then (1 : ℤ) else 0) =
        ∑ p ∈ Finset.Icc 1 m ×ˢ Finset.Icc 1 n,
          ∑ g ∈ Finset.Icc 1 (min m n), if g ∣ p.1 ∧ g ∣ p.2 then (μ g : ℤ) else 0 := by
      refine Finset.sum_congr rfl fun p hp => ?_
      have hp1 : 1 ≤ p.1 ∧ p.1 ≤ m := Finset.mem_Icc.mp (Finset.mem_product.mp hp).1
      have hp2 : 1 ≤ p.2 ∧ p.2 ≤ n := Finset.mem_Icc.mp (Finset.mem_product.mp hp).2
      have hite : (if Nat.Coprime p.1 p.2 then (1 : ℤ) else 0) =
          if Nat.gcd p.1 p.2 = 1 then 1 else 0 := rfl
      rw [hite, ← moebius_sum_divisors (Nat.gcd p.1 p.2), ← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext g
      simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc, Nat.dvd_gcd_iff]
      have hgcd0 : Nat.gcd p.1 p.2 ≠ 0 := by
        intro h0; exact (by omega : p.1 ≠ 0) (Nat.eq_zero_of_gcd_eq_zero_left h0)
      constructor
      · rintro ⟨⟨h1, h2⟩, _⟩
        exact ⟨⟨Nat.pos_of_dvd_of_pos h1 (by omega),
          le_min ((Nat.le_of_dvd (by omega) h1).trans hp1.2)
                 ((Nat.le_of_dvd (by omega) h2).trans hp2.2)⟩, h1, h2⟩
      · rintro ⟨_, h1, h2⟩
        exact ⟨⟨h1, h2⟩, hgcd0⟩
    have hcast :
        (∑ x ∈ Finset.Icc 1 m ×ˢ Finset.Icc 1 n,
          if Nat.Coprime x.1 x.2 then ((1 : ℕ) : ℤ) else 0) =
        ∑ x ∈ Finset.Icc 1 m ×ˢ Finset.Icc 1 n,
          if Nat.Coprime x.1 x.2 then (1 : ℤ) else 0 := by
      refine Finset.sum_congr rfl fun x _ => by split_ifs <;> simp
    rw [hcast, h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun g hg => ?_
    have hg1 : 1 ≤ g := (Finset.mem_Icc.mp hg).1
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hfilt :
        (Finset.Icc 1 m ×ˢ Finset.Icc 1 n).filter (fun p => g ∣ p.1 ∧ g ∣ p.2) =
        (Finset.Icc 1 m).filter (fun i => g ∣ i) ×ˢ (Finset.Icc 1 n).filter (fun j => g ∣ j) := by
      ext ⟨i, j⟩
      simp only [Finset.mem_filter, Finset.mem_product]
      tauto
    rw [hfilt, Finset.card_product, card_Icc_dvd m g hg1, card_Icc_dvd n g hg1]
    push_cast
    ring
  have h := congrArg (fun z : ℤ => (z : ℝ)) hint
  push_cast at h
  exact h

/-! ### Part 5: Asymptotic limits -/

private lemma tendsto_sqrt_div :
    Tendsto (fun M : ℕ => 2 * ((Nat.sqrt M : ℝ) + 1) / (M : ℝ)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K, hK⟩ := exists_nat_gt (4 / ε)
  refine ⟨(K + 1) ^ 2, fun M hM => ?_⟩
  have hM1 : 1 ≤ M := by
    have : 1 ≤ (K + 1) ^ 2 := Nat.one_le_pow 2 (K + 1) (by omega)
    omega
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hK1 : K + 1 ≤ Nat.sqrt M := Nat.le_sqrt.mpr (by simpa [sq] using hM)
  have hsqle : (Nat.sqrt M : ℝ) ^ 2 ≤ (M : ℝ) := by
    rw [sq]; exact_mod_cast Nat.sqrt_le M
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), div_lt_iff₀ hMpos]
  have h1 : 4 < (K : ℝ) * ε := (div_lt_iff₀ hε).mp hK
  have h2 : (K : ℝ) + 1 ≤ (Nat.sqrt M : ℝ) := by exact_mod_cast hK1
  have h3 : 1 ≤ (Nat.sqrt M : ℝ) := by linarith
  have h4 : 2 * ((Nat.sqrt M : ℝ) + 1) ≤ 4 * (Nat.sqrt M : ℝ) := by linarith
  have h5 : 4 * (Nat.sqrt M : ℝ) < ε * (Nat.sqrt M : ℝ) ^ 2 := by nlinarith
  nlinarith

private lemma tendsto_totient_div_avg :
    Tendsto (fun m : ℕ => (∑ i ∈ Finset.Icc 1 m, (Nat.totient i : ℝ) / (i : ℝ)) / (m : ℝ))
      atTop (𝓝 (6 / Real.pi ^ 2)) := by
  have hdiff :
      Tendsto (fun m : ℕ =>
        (∑ i ∈ Finset.Icc 1 m, (Nat.totient i : ℝ) / (i : ℝ)) / (m : ℝ) -
        ∑ d ∈ Finset.Icc 1 m, (μ d : ℝ) / (d : ℝ) ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ tendsto_sqrt_div
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hmpos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    rw [Real.norm_eq_abs, sum_totient_div_eq, Finset.sum_div, ← Finset.sum_sub_distrib]
    calc |∑ d ∈ Finset.Icc 1 m,
            (((μ d : ℝ) / (d : ℝ)) * ((m / d : ℕ) : ℝ) / (m : ℝ) - (μ d : ℝ) / (d : ℝ) ^ 2)|
        ≤ ∑ d ∈ Finset.Icc 1 m,
            |((μ d : ℝ) / (d : ℝ)) * ((m / d : ℕ) : ℝ) / (m : ℝ) - (μ d : ℝ) / (d : ℝ) ^ 2| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ d ∈ Finset.Icc 1 m, (1 : ℝ) / ((d : ℝ) * (m : ℝ)) := by
          refine Finset.sum_le_sum fun d hd => ?_
          have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
          have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
          have hrew :
              ((μ d : ℝ) / (d : ℝ)) * ((m / d : ℕ) : ℝ) / (m : ℝ) - (μ d : ℝ) / (d : ℝ) ^ 2 =
              ((μ d : ℝ) / ((d : ℝ) * (m : ℝ))) * (((m / d : ℕ) : ℝ) - (m : ℝ) / (d : ℝ)) := by
            field_simp [hdpos.ne', hmpos.ne']
          rw [hrew, abs_mul, abs_div, abs_of_nonneg (show (0 : ℝ) ≤ (d : ℝ) * (m : ℝ) by positivity)]
          have hmu : |(μ d : ℝ)| ≤ 1 := by
            exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))
          have hfl1 : ((m / d : ℕ) : ℝ) ≤ (m : ℝ) / (d : ℝ) := by
            rw [le_div_iff₀ hdpos, ← Nat.cast_mul]
            exact_mod_cast Nat.div_mul_le_self m d
          have hfl2 : (m : ℝ) / (d : ℝ) - 1 ≤ ((m / d : ℕ) : ℝ) := by
            have hlt : m < (m / d + 1) * d := by
              have := Nat.div_add_mod m d
              have hmod : m % d < d := Nat.mod_lt m (by omega)
              nlinarith
            have hltR : (m : ℝ) < (((m / d : ℕ) : ℝ) + 1) * (d : ℝ) := by exact_mod_cast hlt
            rw [sub_le_iff_le_add, div_le_iff₀ hdpos]
            linarith
          have habs : |((m / d : ℕ) : ℝ) - (m : ℝ) / (d : ℝ)| ≤ 1 := by
            rw [abs_le]; constructor <;> linarith
          calc |(μ d : ℝ)| / ((d : ℝ) * (m : ℝ)) * |((m / d : ℕ) : ℝ) - (m : ℝ) / (d : ℝ)|
              ≤ (1 / ((d : ℝ) * (m : ℝ))) * 1 := by
                gcongr
            _ = 1 / ((d : ℝ) * (m : ℝ)) := mul_one _
      _ = (∑ d ∈ Finset.Icc 1 m, (1 : ℝ) / (d : ℝ)) / (m : ℝ) := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun d _ => by ring
      _ ≤ 2 * ((Nat.sqrt m : ℝ) + 1) / (m : ℝ) := by
          gcongr; exact sum_inv_le m
  have hadd := hdiff.add tendsto_moebius_div_sq
  simp only [sub_add_cancel, zero_add] at hadd
  exact hadd

private lemma tendsto_a_div_mul :
    Tendsto (fun p : ℕ × ℕ => (a p.1 p.2 : ℝ) / ((p.1 : ℝ) * (p.2 : ℝ)))
      (atTop ×ˢ atTop) (𝓝 (6 / Real.pi ^ 2)) := by
  have hmin : Tendsto (fun p : ℕ × ℕ => min p.1 p.2) (atTop ×ˢ atTop) atTop :=
    tendsto_atTop.mpr fun b =>
      Filter.eventually_prod_iff.mpr
        ⟨fun m => b ≤ m, eventually_ge_atTop b, fun n => b ≤ n, eventually_ge_atTop b,
          fun {_} hm {_} hn => le_min hm hn⟩
  have hmain_lim :
      Tendsto (fun p : ℕ × ℕ => ∑ g ∈ Finset.Icc 1 (min p.1 p.2), (μ g : ℝ) / (g : ℝ) ^ 2)
        (atTop ×ˢ atTop) (𝓝 (6 / Real.pi ^ 2)) :=
    tendsto_moebius_div_sq.comp hmin
  have herr_lim :
      Tendsto (fun p : ℕ × ℕ => 2 * (2 * ((Nat.sqrt (min p.1 p.2) : ℝ) + 1) / (min p.1 p.2 : ℝ)))
        (atTop ×ˢ atTop) (𝓝 0) := by
    simpa using (tendsto_sqrt_div.comp hmin).const_mul 2
  have hdiff :
      Tendsto (fun p : ℕ × ℕ =>
        (a p.1 p.2 : ℝ) / ((p.1 : ℝ) * (p.2 : ℝ)) -
        ∑ g ∈ Finset.Icc 1 (min p.1 p.2), (μ g : ℝ) / (g : ℝ) ^ 2)
        (atTop ×ˢ atTop) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ herr_lim
    refine Filter.eventually_prod_iff.mpr
      ⟨fun m => 1 ≤ m, eventually_ge_atTop 1, fun n => 1 ≤ n, eventually_ge_atTop 1,
        fun {m} hm {n} hn => ?_⟩
    dsimp only at hm hn
    set p : ℕ × ℕ := (m, n)
    have hmpos : (0 : ℝ) < p.1 := Nat.cast_pos.mpr (by exact Nat.lt_of_lt_of_le Nat.zero_lt_one hm)
    have hnpos : (0 : ℝ) < p.2 := Nat.cast_pos.mpr (by exact Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
    set M := min p.1 p.2
    have hM1 : 1 ≤ M := le_min hm hn
    have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
    rw [Real.norm_eq_abs, a_eq_moebius, Finset.sum_div, ← Finset.sum_sub_distrib]
    calc |∑ g ∈ Finset.Icc 1 M,
            ((μ g : ℝ) * ((p.1 / g : ℕ) : ℝ) * ((p.2 / g : ℕ) : ℝ) / ((p.1 : ℝ) * (p.2 : ℝ)) -
             (μ g : ℝ) / (g : ℝ) ^ 2)|
        ≤ ∑ g ∈ Finset.Icc 1 M,
            |(μ g : ℝ) * ((p.1 / g : ℕ) : ℝ) * ((p.2 / g : ℕ) : ℝ) / ((p.1 : ℝ) * (p.2 : ℝ)) -
             (μ g : ℝ) / (g : ℝ) ^ 2| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ g ∈ Finset.Icc 1 M, ((1 : ℝ) / (p.1 : ℝ) + 1 / (p.2 : ℝ)) * (1 / (g : ℝ)) := by
          refine Finset.sum_le_sum fun g hg => ?_
          have hg1 : 1 ≤ g := (Finset.mem_Icc.mp hg).1
          have hgpos : (0 : ℝ) < g := Nat.cast_pos.mpr (by omega)
          have hrew :
              (μ g : ℝ) * ((p.1 / g : ℕ) : ℝ) * ((p.2 / g : ℕ) : ℝ) / ((p.1 : ℝ) * (p.2 : ℝ)) -
                (μ g : ℝ) / (g : ℝ) ^ 2 =
              (μ g : ℝ) * ((((p.1 / g : ℕ) : ℝ) * ((p.2 / g : ℕ) : ℝ) -
                ((p.1 : ℝ) / (g : ℝ)) * ((p.2 : ℝ) / (g : ℝ))) / ((p.1 : ℝ) * (p.2 : ℝ))) := by
            field_simp [hmpos.ne', hnpos.ne', hgpos.ne']
          rw [hrew, abs_mul, abs_div, abs_of_nonneg (show (0 : ℝ) ≤ (p.1 : ℝ) * (p.2 : ℝ) by positivity)]
          have hmu : |(μ g : ℝ)| ≤ 1 := by
            exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := g))
          set x1 : ℝ := ((p.1 / g : ℕ) : ℝ)
          set y1 : ℝ := (p.1 : ℝ) / (g : ℝ)
          set x2 : ℝ := ((p.2 / g : ℕ) : ℝ)
          set y2 : ℝ := (p.2 : ℝ) / (g : ℝ)
          have hx10 : 0 ≤ x1 := by positivity
          have hx20 : 0 ≤ x2 := by positivity
          have hle1 : x1 ≤ y1 := by
            rw [le_div_iff₀ hgpos, ← Nat.cast_mul]; exact_mod_cast Nat.div_mul_le_self p.1 g
          have hle2 : x2 ≤ y2 := by
            rw [le_div_iff₀ hgpos, ← Nat.cast_mul]; exact_mod_cast Nat.div_mul_le_self p.2 g
          have hge1 : y1 - 1 ≤ x1 := by
            have hlt : p.1 < (p.1 / g + 1) * g := by
              have := Nat.div_add_mod p.1 g; have := Nat.mod_lt p.1 (by omega : 0 < g); nlinarith
            have hltR : (p.1 : ℝ) < (x1 + 1) * (g : ℝ) := by simp only [x1]; exact_mod_cast hlt
            rw [sub_le_iff_le_add, div_le_iff₀ hgpos]; linarith
          have hge2 : y2 - 1 ≤ x2 := by
            have hlt : p.2 < (p.2 / g + 1) * g := by
              have := Nat.div_add_mod p.2 g; have := Nat.mod_lt p.2 (by omega : 0 < g); nlinarith
            have hltR : (p.2 : ℝ) < (x2 + 1) * (g : ℝ) := by simp only [x2]; exact_mod_cast hlt
            rw [sub_le_iff_le_add, div_le_iff₀ hgpos]; linarith
          have hdiff_le : |x1 * x2 - y1 * y2| ≤ y1 + y2 := by
            rw [abs_of_nonpos (by nlinarith)]
            have : y1 * y2 - x1 * x2 = (y1 - x1) * y2 + x1 * (y2 - x2) := by ring
            nlinarith
          calc |(μ g : ℝ)| * (|x1 * x2 - y1 * y2| / ((p.1 : ℝ) * (p.2 : ℝ)))
              ≤ 1 * ((y1 + y2) / ((p.1 : ℝ) * (p.2 : ℝ))) := by gcongr
            _ = (1 / (p.1 : ℝ) + 1 / (p.2 : ℝ)) * (1 / (g : ℝ)) := by
                simp only [y1, y2]; field_simp [hmpos.ne', hnpos.ne', hgpos.ne']; ring
      _ = (1 / (p.1 : ℝ) + 1 / (p.2 : ℝ)) * ∑ g ∈ Finset.Icc 1 M, (1 : ℝ) / (g : ℝ) := by
          rw [← Finset.mul_sum]
      _ ≤ (2 / (M : ℝ)) * (2 * ((Nat.sqrt M : ℝ) + 1)) := by
          have h1 : (1 : ℝ) / (p.1 : ℝ) ≤ 1 / (M : ℝ) :=
            one_div_le_one_div_of_le hMpos (by exact_mod_cast min_le_left p.1 p.2)
          have h2 : (1 : ℝ) / (p.2 : ℝ) ≤ 1 / (M : ℝ) :=
            one_div_le_one_div_of_le hMpos (by exact_mod_cast min_le_right p.1 p.2)
          have hsum_le : (1 : ℝ) / (p.1 : ℝ) + 1 / (p.2 : ℝ) ≤ 2 / (M : ℝ) := by
            rw [show (2 : ℝ) / (M : ℝ) = 1 / (M : ℝ) + 1 / (M : ℝ) by ring]; linarith
          have h3 := sum_inv_le M
          have h4 : 0 ≤ ∑ g ∈ Finset.Icc 1 M, (1 : ℝ) / (g : ℝ) :=
            Finset.sum_nonneg fun _ _ => by positivity
          have h5 : (0 : ℝ) ≤ 2 / (M : ℝ) := by positivity
          nlinarith
      _ = 2 * (2 * ((Nat.sqrt M : ℝ) + 1) / (M : ℝ)) := by ring
      _ = 2 * (2 * ((Nat.sqrt (min p.1 p.2) : ℝ) + 1) / min (p.1 : ℝ) (p.2 : ℝ)) := by
          simp [M, Nat.cast_min]
  have hadd := hdiff.add hmain_lim
  simp only [sub_add_cancel, zero_add] at hadd
  exact hadd

private lemma main_proof :
    (∀ m n : ℕ,
      (m : ℝ) * (n : ℝ) -
        ∑ i ∈ Finset.Icc 1 m, ((i : ℝ) - (Nat.totient i : ℝ)) * ((n : ℝ) / (i : ℝ)) =
      (n : ℝ) * ∑ i ∈ Finset.Icc 1 m, (Nat.totient i : ℝ) / (i : ℝ)) ∧
    Tendsto
      (fun m : ℕ =>
        (∑ i ∈ Finset.Icc 1 m, (Nat.totient i : ℝ) / (i : ℝ)) /
          (6 * (m : ℝ) / Real.pi ^ 2))
      atTop (𝓝 1) ∧
    Tendsto
      (fun p : ℕ × ℕ =>
        (a p.1 p.2 : ℝ) /
          ((p.2 : ℝ) * ∑ i ∈ Finset.Icc 1 p.1, (Nat.totient i : ℝ) / (i : ℝ)))
      (atTop ×ˢ atTop) (𝓝 1) ∧
    Tendsto
      (fun p : ℕ × ℕ =>
        (a p.1 p.2 : ℝ) / (6 * (p.1 : ℝ) * (p.2 : ℝ) / Real.pi ^ 2))
      (atTop ×ˢ atTop) (𝓝 1) := by
  have hc : (6 : ℝ) / Real.pi ^ 2 ≠ 0 := by positivity
  have hpart2 :
      Tendsto
        (fun m : ℕ =>
          (∑ i ∈ Finset.Icc 1 m, (Nat.totient i : ℝ) / (i : ℝ)) /
            (6 * (m : ℝ) / Real.pi ^ 2))
        atTop (𝓝 1) := by
    have hdiv := tendsto_totient_div_avg.div_const (6 / Real.pi ^ 2)
    rw [div_self hc] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hm0, Real.pi_ne_zero]
  have hpart4 :
      Tendsto
        (fun p : ℕ × ℕ =>
          (a p.1 p.2 : ℝ) / (6 * (p.1 : ℝ) * (p.2 : ℝ) / Real.pi ^ 2))
        (atTop ×ˢ atTop) (𝓝 1) := by
    have hdiv := tendsto_a_div_mul.div_const (6 / Real.pi ^ 2)
    rw [div_self hc] at hdiv
    refine hdiv.congr' ?_
    refine Filter.eventually_prod_iff.mpr
      ⟨fun m => 1 ≤ m, eventually_ge_atTop 1, fun n => 1 ≤ n, eventually_ge_atTop 1,
        fun {m} hm {n} hn => ?_⟩
    have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hm0, hn0, Real.pi_ne_zero]
  have hpart3 :
      Tendsto
        (fun p : ℕ × ℕ =>
          (a p.1 p.2 : ℝ) /
            ((p.2 : ℝ) * ∑ i ∈ Finset.Icc 1 p.1, (Nat.totient i : ℝ) / (i : ℝ)))
        (atTop ×ˢ atTop) (𝓝 1) := by
    have hfst : Tendsto (fun p : ℕ × ℕ =>
        (∑ i ∈ Finset.Icc 1 p.1, (Nat.totient i : ℝ) / (i : ℝ)) / (p.1 : ℝ))
        (atTop ×ˢ atTop) (𝓝 (6 / Real.pi ^ 2)) :=
      tendsto_totient_div_avg.comp tendsto_fst
    have hdiv := tendsto_a_div_mul.div hfst hc
    rw [div_self hc] at hdiv
    refine hdiv.congr' ?_
    refine Filter.eventually_prod_iff.mpr
      ⟨fun m => 1 ≤ m, eventually_ge_atTop 1, fun n => 1 ≤ n, eventually_ge_atTop 1,
        fun {m} hm {n} hn => ?_⟩
    have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsum_pos : 0 < ∑ i ∈ Finset.Icc 1 m, (Nat.totient i : ℝ) / (i : ℝ) :=
      Finset.sum_pos (fun i hi => by
        have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
        have htot : 0 < Nat.totient i := Nat.totient_pos.mpr (by omega)
        positivity) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hm⟩⟩
    dsimp only [Pi.div_apply]
    field_simp [hm0, hn0, hsum_pos.ne']
  exact ⟨part1, hpart2, hpart3, hpart4⟩

end OMA.P_oeis_a135646

theorem OMA.solution : type_of% @OMA.S_oeis_a135646.main := OMA.P_oeis_a135646.main_proof
