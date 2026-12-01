import OMAStatements.S_oeis_a338486

namespace OMA.A338486Proof

open OMA.S_oeis_a338486

private lemma exists_two_pow_mul_odd (k : ℕ) (hk : 1 ≤ k) :
    ∃ m q : ℕ, Odd q ∧ k = 2 ^ m * q := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hev : k % 2 = 0
    · rcases ih (k / 2) (by omega) (by omega) with ⟨m, q, hq, hEq⟩
      refine ⟨m + 1, q, hq, ?_⟩
      rw [pow_succ', mul_assoc, ← hEq]
      omega
    · exact ⟨0, k, ⟨k / 2, by omega⟩, by simp⟩

private lemma two_pow_mul_odd_inj {a b q1 q2 : ℕ} (h1 : Odd q1) (h2 : Odd q2)
    (heq : 2 ^ a * q1 = 2 ^ b * q2) : a = b ∧ q1 = q2 := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => simpa using heq
    | succ b' =>
      rw [pow_zero, one_mul, pow_succ', mul_assoc] at heq
      rcases h1 with ⟨t, rfl⟩; omega
  | succ a' ih =>
    cases b with
    | zero =>
      rw [pow_zero, one_mul, pow_succ', mul_assoc] at heq
      rcases h2 with ⟨t, rfl⟩; omega
    | succ b' =>
      rw [pow_succ', pow_succ', mul_assoc, mul_assoc] at heq
      rcases ih (b := b') (by omega) with ⟨hab, hq⟩
      exact ⟨by omega, hq⟩

private lemma srsRowLen_spec {j : ℕ} (hj : 1 ≤ j) :
    1 ≤ srsRowLen j ∧ srsRowLen j * (srsRowLen j + 1) ≤ 2 * j ∧
    2 * j < (srsRowLen j + 1) * (srsRowLen j + 2) := by
  unfold srsRowLen
  set s := Nat.sqrt (8 * j + 1)
  have hs1 : s * s ≤ 8 * j + 1 := Nat.sqrt_le (8 * j + 1)
  have hs2 : 8 * j + 1 < (s + 1) * (s + 1) := Nat.lt_succ_sqrt (8 * j + 1)
  have hs3 : 3 ≤ s := by
    by_contra h
    have : s ≤ 2 := by omega
    nlinarith only [hs2, hj, this]
  set c := (s - 1) / 2
  have hc1 : 1 ≤ c := by omega
  have hsc1 : 2 * c + 1 ≤ s := by omega
  have hsc2 : s ≤ 2 * c + 2 := by omega
  refine ⟨hc1, ?_, ?_⟩
  · nlinarith only [hs1, hsc1]
  · nlinarith only [hs2, hsc2]

private lemma srsRowLen_eq_of {j c : ℕ} (hj : 1 ≤ j)
    (h1 : c * (c + 1) ≤ 2 * j) (h2 : 2 * j < (c + 1) * (c + 2)) :
    srsRowLen j = c := by
  rcases srsRowLen_spec hj with ⟨_, ha, hb⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have : (srsRowLen j + 1) * (srsRowLen j + 2) ≤ c * (c + 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    omega
  · have : (c + 1) * (c + 2) ≤ srsRowLen j * (srsRowLen j + 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    omega

private lemma srsLegTail_one {j : ℕ} (hj : 1 ≤ j) : srsLegTail j 1 = j := by
  unfold srsLegTail
  have h : 1 ≤ 1 ∧ 1 * (1 + 1) ≤ 2 * j := by omega
  simp only [h, and_self, ↓reduceIte]
  omega

private lemma srsLegTail_succ_rowLen {j : ℕ} (hj : 1 ≤ j) :
    srsLegTail j (srsRowLen j + 1) = 0 := by
  rcases srsRowLen_spec hj with ⟨_, _, hlt⟩
  unfold srsLegTail
  have hnot : ¬ (1 ≤ srsRowLen j + 1 ∧ (srsRowLen j + 1) * (srsRowLen j + 1 + 1) ≤ 2 * j) := by
    rw [show srsRowLen j + 1 + 1 = srsRowLen j + 2 by omega]
    omega
  rw [if_neg hnot]

private lemma srsLegTail_pos {j k : ℕ} (hj : 1 ≤ j) (hk1 : 1 ≤ k) (hkc : k ≤ srsRowLen j) :
    1 ≤ srsLegTail j k := by
  rcases srsRowLen_spec hj with ⟨_, hle, _⟩
  have hkle : k * (k + 1) ≤ 2 * j :=
    le_trans (Nat.mul_le_mul hkc (by omega)) hle
  unfold srsLegTail
  simp only [hk1, hkle, and_self, ↓reduceIte]
  have hnum : 2 * k ≤ 2 * (j + 1) - k * (k + 1) + 2 * k - 1 := by omega
  exact (Nat.le_div_iff_mul_le (by omega : 0 < 2 * k)).mpr (by omega)

private lemma srsLegTail_strict_anti {j k : ℕ} (hj : 1 ≤ j) (hk1 : 1 ≤ k) (hkc : k < srsRowLen j) :
    srsLegTail j (k + 1) < srsLegTail j k := by
  rcases srsRowLen_spec hj with ⟨_, hle, _⟩
  have hkle1 : k * (k + 1) ≤ 2 * j :=
    le_trans (Nat.mul_le_mul (by omega) (by omega)) hle
  have hkle2 : (k + 1) * (k + 1 + 1) ≤ 2 * j :=
    le_trans (Nat.mul_le_mul (by omega) (by omega)) hle
  unfold srsLegTail
  simp only [hk1, hkle1, show 1 ≤ k + 1 by omega, hkle2, and_self, ↓reduceIte]
  set A := 2 * (j + 1) - k * (k + 1)
  set A' := 2 * (j + 1) - (k + 1) * (k + 1 + 1)
  have hA' : A' + 2 * (k + 1) = A := by
    have hdiff : (k + 1) * (k + 1 + 1) = k * (k + 1) + 2 * (k + 1) := by ring
    dsimp only [A, A']
    omega
  have hA2 : 2 ≤ A := by omega
  set q' := (A' + 2 * (k + 1) - 1) / (2 * (k + 1))
  have hq'_mul : q' * (2 * (k + 1)) ≤ A' + 2 * (k + 1) - 1 :=
    Nat.div_mul_le_self _ _
  have hstep : (q' + 1) * (2 * k) ≤ A + 2 * k - 1 := by
    have h1 : q' * (2 * k) * (k + 1) ≤ (A - 1) * k := by
      have : q' * (2 * k) * (k + 1) = q' * (2 * (k + 1)) * k := by ring
      rw [this]
      have h2 : A' + 2 * (k + 1) - 1 = A - 1 := by omega
      rw [h2] at hq'_mul
      exact Nat.mul_le_mul_right k hq'_mul
    have h2 : (A - 1) * k < (A - 1) * (k + 1) := by
      have hA1 : 1 ≤ A - 1 := by omega
      nlinarith only [hA1]
    have h3 : q' * (2 * k) < A - 1 := by nlinarith only [h1, h2]
    have h4 : (q' + 1) * (2 * k) = q' * (2 * k) + 2 * k := by ring
    omega
  have hdiv := (Nat.le_div_iff_mul_le (by omega : 0 < 2 * k)).mpr hstep
  omega

private lemma srsLegTail_sub_pos {j k : ℕ} (hj : 1 ≤ j) (hk1 : 1 ≤ k) (hkc : k ≤ srsRowLen j) :
    1 ≤ srsLegTail j k - srsLegTail j (k + 1) := by
  by_cases hlt : k < srsRowLen j
  · have := srsLegTail_strict_anti hj hk1 hlt; omega
  · have heq : k = srsRowLen j := by omega
    subst heq
    rw [srsLegTail_succ_rowLen hj]
    have := srsLegTail_pos hj hk1 le_rfl
    omega

private lemma srsWidthsHalf_len {j : ℕ} (hj : 1 ≤ j) :
    (srsWidthsHalf j).length = j := by
  unfold srsWidthsHalf
  rw [List.length_flatten, List.map_map]
  have htel : ∀ n, n ≤ srsRowLen j →
      ((List.range n).map fun idx =>
        (List.replicate (srsLegTail j (idx + 1) - srsLegTail j (idx + 1 + 1))
          (srsLegWidth j (idx + 1))).length).sum =
      srsLegTail j 1 - srsLegTail j (n + 1) := by
    intro n hn
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.map_append, List.sum_append, ih (by omega)]
      simp only [List.map_singleton, List.sum_singleton, List.length_replicate]
      have hmono1 : srsLegTail j (n + 1 + 1) ≤ srsLegTail j (n + 1) := by
        have := srsLegTail_sub_pos hj (by omega) hn
        omega
      have hmono2 : srsLegTail j (n + 1) ≤ srsLegTail j 1 := by
        clear ih hmono1
        induction n with
        | zero => exact le_rfl
        | succ m ihm =>
          have h1 := srsLegTail_strict_anti hj (by omega) (by omega : m + 1 < srsRowLen j)
          exact le_trans (le_of_lt h1) (ihm (by omega))
      omega
  simp only [Function.comp_def]
  rw [htel (srsRowLen j) le_rfl, srsLegTail_one hj, srsLegTail_succ_rowLen hj, Nat.sub_zero]


/-! ### Part 2: Exact formula for `srsLegWidth` and center-meeting equivalence -/

private lemma a237048_odd {j m q i : ℕ} (hq : Odd q) (hj : j = 2 ^ m * q) (hi_odd : i % 2 = 1) :
    a237048 j i = if i ∣ q then 1 else 0 := by
  unfold a237048
  simp only [hi_odd, ↓reduceIte]
  have hiff : i ∣ j ↔ i ∣ q := by
    rw [hj]
    constructor
    · intro hdvd
      have hcop : Nat.Coprime i (2 ^ m) :=
        Nat.Coprime.pow_right m (Nat.coprime_two_right.mpr ⟨i / 2, by omega⟩)
      exact hcop.dvd_of_dvd_mul_left hdvd
    · exact fun hdvd => dvd_mul_of_dvd_right hdvd (2 ^ m)
  by_cases h : i ∣ q
  · simp [h, hiff.mpr h]
  · simp [h, mt hiff.mp h]

private lemma a237048_even {j m q i : ℕ} (hq : Odd q) (hj : j = 2 ^ m * q)
    (hi1 : 1 ≤ i) (hi_even : i % 2 = 0) (hi_le : i ≤ 2 * j) :
    a237048 j i = if (2 ^ (m + 1) ∣ i ∧ (i / 2 ^ (m + 1)) ∣ q) then 1 else 0 := by
  unfold a237048
  simp only [show ¬ (i % 2 = 1) by omega, ↓reduceIte]
  have hiff : i ∣ (j - i / 2) ↔ 2 ^ (m + 1) ∣ i ∧ (i / 2 ^ (m + 1)) ∣ q := by
    set B := 2 ^ (m + 1)
    have hB_pos : 0 < B := Nat.pos_of_ne_zero (by positivity)
    constructor
    · intro hdvd
      set r := i / 2
      have hir : i = 2 * r := by omega
      have hr1 : 1 ≤ r := by omega
      have hrj : r ≤ j := by omega
      rcases hdvd with ⟨u, hu⟩
      have hjeq : j = r * (2 * u + 1) := by
        have h1 : j - r = 2 * r * u := by change j - r = i * u at hu; rw [hir] at hu; exact hu
        have h2 : r * (2 * u + 1) = 2 * r * u + r := by ring
        omega
      rcases exists_two_pow_mul_odd r hr1 with ⟨a, d, hd_odd, hr_eq⟩
      have hprod_odd : Odd (d * (2 * u + 1)) := Odd.mul hd_odd ⟨u, rfl⟩
      have hcomb : 2 ^ m * q = 2 ^ a * (d * (2 * u + 1)) := by
        rw [← hj, hjeq, hr_eq]; ring
      rcases two_pow_mul_odd_inj hq hprod_odd hcomb with ⟨hma, hqeq⟩
      have hi_eq : i = B * d := by rw [hir, hr_eq, ← hma]; dsimp only [B]; rw [pow_succ']; ring
      refine ⟨⟨d, hi_eq⟩, ?_⟩
      rw [hi_eq, Nat.mul_div_right d hB_pos]
      exact ⟨2 * u + 1, hqeq⟩
    · rintro ⟨⟨d, hi_eq⟩, hdvd⟩
      rw [hi_eq, Nat.mul_div_right d hB_pos] at hdvd
      rcases hdvd with ⟨t, ht⟩
      have ht_odd : Odd t := by
        rcases hq with ⟨s, hs⟩
        refine ⟨t / 2, ?_⟩
        by_contra hne
        have hev : t % 2 = 0 := by omega
        have : (d * t) % 2 = 0 := by rw [Nat.mul_mod, hev, mul_zero, Nat.zero_mod]
        omega
      rcases ht_odd with ⟨u, rfl⟩
      refine ⟨u, ?_⟩
      have hdiv2 : i / 2 = 2 ^ m * d := by
        rw [hi_eq]; dsimp only [B]; rw [pow_succ', mul_assoc]; omega
      rw [hdiv2, hj, ht, hi_eq]
      dsimp only [B]
      have hcalc : 2 ^ m * (d * (2 * u + 1)) = 2 ^ m * d + 2 ^ (m + 1) * d * u := by
        rw [pow_succ']; ring
      omega
  by_cases h : 2 ^ (m + 1) ∣ i ∧ (i / 2 ^ (m + 1)) ∣ q
  · simp [h, hiff.mpr h]
  · simp [h, mt hiff.mp h]

private lemma srsLegWidth_eq_card_sub {j m q k : ℕ} (hq : Odd q) (hj : j = 2 ^ m * q)
    (hk : k ≤ 2 * j) :
    srsLegWidth j k =
      ((q.divisors.filter (· ≤ k)).card : ℤ) -
      ((q.divisors.filter (fun e => 2 ^ (m + 1) * e ≤ k)).card : ℤ) := by
  have hq0 : q ≠ 0 := by rcases hq with ⟨t, rfl⟩; omega
  set B := 2 ^ (m + 1)
  have hB2 : 2 ≤ B := by
    have : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by omega)
    dsimp only [B]; rw [pow_succ']; omega
  have hBeven : B % 2 = 0 := by dsimp only [B]; rw [pow_succ']; omega
  unfold srsLegWidth
  -- Split Icc 1 k into odd and even indices
  have hsplit : ∑ i ∈ Finset.Icc 1 k, (if i % 2 = 1 then a237048 j i else -a237048 j i) =
      (∑ i ∈ (Finset.Icc 1 k).filter (fun i => i % 2 = 1), a237048 j i) -
      (∑ i ∈ (Finset.Icc 1 k).filter (fun i => i % 2 = 0), a237048 j i) := by
    have hdisj : Disjoint ((Finset.Icc 1 k).filter (fun i => i % 2 = 1))
        ((Finset.Icc 1 k).filter (fun i => i % 2 = 0)) := by
      rw [Finset.disjoint_filter]; intro x _ h1 h2; omega
    have hunion : (Finset.Icc 1 k).filter (fun i => i % 2 = 1) ∪
        (Finset.Icc 1 k).filter (fun i => i % 2 = 0) = Finset.Icc 1 k := by
      ext x
      simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h
        by_cases h1 : x % 2 = 1
        · exact Or.inl ⟨h, h1⟩
        · exact Or.inr ⟨h, by omega⟩
    calc ∑ i ∈ Finset.Icc 1 k, (if i % 2 = 1 then a237048 j i else -a237048 j i)
        = ∑ i ∈ (Finset.Icc 1 k).filter (fun i => i % 2 = 1) ∪
            (Finset.Icc 1 k).filter (fun i => i % 2 = 0),
            (if i % 2 = 1 then a237048 j i else -a237048 j i) := by rw [hunion]
      _ = (∑ i ∈ (Finset.Icc 1 k).filter (fun i => i % 2 = 1),
            (if i % 2 = 1 then a237048 j i else -a237048 j i)) +
          (∑ i ∈ (Finset.Icc 1 k).filter (fun i => i % 2 = 0),
            (if i % 2 = 1 then a237048 j i else -a237048 j i)) := Finset.sum_union hdisj
      _ = (∑ i ∈ (Finset.Icc 1 k).filter (fun i => i % 2 = 1), a237048 j i) -
          (∑ i ∈ (Finset.Icc 1 k).filter (fun i => i % 2 = 0), a237048 j i) := by
          rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
          congr 1
          · refine Finset.sum_congr rfl fun i hi => ?_
            rw [Finset.mem_filter] at hi; simp [hi.2]
          · refine Finset.sum_congr rfl fun i hi => ?_
            rw [Finset.mem_filter] at hi; simp [show ¬ (i % 2 = 1) by omega]
  rw [hsplit]
  congr 1
  · -- Odd sum = (q.divisors.filter (· ≤ k)).card
    have h1 : ∑ i ∈ (Finset.Icc 1 k).filter (fun i => i % 2 = 1), a237048 j i =
        ∑ i ∈ (Finset.Icc 1 k).filter (fun i => i % 2 = 1), if i ∣ q then (1 : ℤ) else 0 := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_filter] at hi
      exact a237048_odd hq hj hi.2
    rw [h1, Finset.sum_boole]
    congr 2
    ext d
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨⟨_, hle⟩, _⟩, hdvd⟩
      exact ⟨⟨hdvd, hq0⟩, hle⟩
    · rintro ⟨⟨hdvd, _⟩, hle⟩
      have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hdvd (by omega)
      have hdodd : d % 2 = 1 := by
        rcases hdvd with ⟨t, ht⟩
        rcases hq with ⟨u, hu⟩
        by_contra h
        have h2 : d % 2 = 0 := by omega
        have : (d * t) % 2 = 0 := by rw [Nat.mul_mod, h2, zero_mul, Nat.zero_mod]
        omega
      exact ⟨⟨⟨hd1, hle⟩, hdodd⟩, hdvd⟩
  · -- Even sum = (q.divisors.filter (fun e => B * e ≤ k)).card
    have h1 : ∑ i ∈ (Finset.Icc 1 k).filter (fun i => i % 2 = 0), a237048 j i =
        ∑ i ∈ (Finset.Icc 1 k).filter (fun i => i % 2 = 0),
          if (B ∣ i ∧ (i / B) ∣ q) then (1 : ℤ) else 0 := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_filter, Finset.mem_Icc] at hi
      exact a237048_even hq hj hi.1.1 hi.2 (by omega)
    rw [h1, Finset.sum_boole]
    congr 1
    symm
    refine Finset.card_bij (fun e _ => B * e) ?_ ?_ ?_
    · intro e he
      simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc] at he ⊢
      have he1 : 1 ≤ e := Nat.pos_of_dvd_of_pos he.1.1 (by omega)
      have hBe_even : (B * e) % 2 = 0 := by rw [Nat.mul_mod, hBeven, zero_mul, Nat.zero_mod]
      refine ⟨⟨⟨by nlinarith only [hB2, he1], he.2⟩, hBe_even⟩, ⟨e, rfl⟩, ?_⟩
      rw [Nat.mul_div_right e (by omega)]
      exact he.1.1
    · intro e1 _ e2 _ hEq
      exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < B) hEq
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors] at hi ⊢
      refine ⟨i / B, ⟨⟨hi.2.2, hq0⟩, ?_⟩, Nat.mul_div_cancel' hi.2.1⟩
      rw [Nat.mul_div_cancel' hi.2.1]
      exact hi.1.1.2

private lemma srsLegWidth_nonneg {j k : ℕ} (hj : 1 ≤ j) (hk : k ≤ 2 * j) :
    0 ≤ srsLegWidth j k := by
  rcases exists_two_pow_mul_odd j hj with ⟨m, q, hq, hjeq⟩
  rw [srsLegWidth_eq_card_sub hq hjeq hk]
  have hsub : q.divisors.filter (fun e => 2 ^ (m + 1) * e ≤ k) ⊆ q.divisors.filter (· ≤ k) := by
    intro e he
    simp only [Finset.mem_filter] at he ⊢
    have hB2 : 2 ≤ 2 ^ (m + 1) := by
      have : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by omega)
      rw [pow_succ']; omega
    exact ⟨he.1, by nlinarith only [hB2, he.2]⟩
  have hle := Finset.card_le_card hsub
  omega

private lemma srsLegWidth_eq_zero_iff {j m q k : ℕ} (hq : Odd q) (hj : j = 2 ^ m * q)
    (hk : k ≤ 2 * j) :
    srsLegWidth j k = 0 ↔ ∀ d ∈ q.divisors, d ≤ k → 2 ^ (m + 1) * d ≤ k := by
  rw [srsLegWidth_eq_card_sub hq hj hk]
  set S1 := q.divisors.filter (fun e => 2 ^ (m + 1) * e ≤ k)
  set S2 := q.divisors.filter (· ≤ k)
  have hsub : S1 ⊆ S2 := by
    intro e he
    simp only [S1, S2, Finset.mem_filter] at he ⊢
    have hB2 : 2 ≤ 2 ^ (m + 1) := by
      have : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by omega)
      rw [pow_succ']; omega
    exact ⟨he.1, by nlinarith only [hB2, he.2]⟩
  constructor
  · intro h0 d hd hdk
    have hcard : S1.card = S2.card := by omega
    have heq : S1 = S2 := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)
    have hmem : d ∈ S1 := by rw [heq]; exact Finset.mem_filter.mpr ⟨hd, hdk⟩
    exact (Finset.mem_filter.mp hmem).2
  · intro hall
    have heq : S1 = S2 := by
      ext d
      simp only [S1, S2, Finset.mem_filter]
      constructor
      · intro h; exact ⟨h.1, (Finset.mem_filter.mp (hsub (Finset.mem_filter.mpr h))).2⟩
      · intro h; exact ⟨h.1, hall d h.1 h.2⟩
    rw [heq, sub_self]




/-! ### Part 2: Universal characterization of `splitDense` and 2-dense block lifting -/


private lemma srsLegTail_odd_dvd {j m q d : ℕ} (hq : Odd q) (hj : j = 2 ^ m * q)
    (hdq : d ∣ q) (hdc : d ≤ srsRowLen j) :
    srsLegTail j d = 2 ^ m * (q / d) - (d - 1) / 2 := by
  have hq1 : 1 ≤ q := by rcases hq with ⟨t, rfl⟩; omega
  have hj1 : 1 ≤ j := by
    have : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by omega)
    rw [hj]; nlinarith only [this, hq1]
  have hspec := srsRowLen_spec hj1
  have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hdq (by omega)
  have hd_odd : Odd d := by
    rcases hdq with ⟨u, hu⟩; rcases hq with ⟨w, hw⟩
    by_contra h; rw [Nat.not_odd_iff_even] at h; rcases h with ⟨v, hv⟩
    have : (d * u) % 2 = 0 := by rw [hv, show (v + v) * u = 2 * (v * u) by ring, Nat.mul_mod_right]
    omega
  have hmul : d * (d + 1) ≤ 2 * j :=
    le_trans (Nat.mul_le_mul hdc (Nat.add_le_add_right hdc 1)) hspec.2.1
  unfold srsLegTail
  rw [if_pos ⟨hd1, hmul⟩]
  have hdmul : d * (q / d) = q := Nat.mul_div_cancel' hdq
  have h2j : 2 * j = d * (2 ^ (m + 1) * (q / d)) := by
    calc 2 * j = 2 * (2 ^ m * q) := by rw [hj]
      _ = 2 * (2 ^ m * (d * (q / d))) := by rw [hdmul]
      _ = d * (2 ^ (m + 1) * (q / d)) := by rw [pow_succ']; ring
  rcases hd_odd with ⟨u, hu⟩
  have hle : u ≤ 2 ^ m * (q / d) := by
    have : d * (d + 1) ≤ d * (2 ^ (m + 1) * (q / d)) := by linarith only [hmul, h2j]
    have : d + 1 ≤ 2 ^ (m + 1) * (q / d) := Nat.le_of_mul_le_mul_left this (by omega)
    have hpow : 2 ^ (m + 1) * (q / d) = 2 * (2 ^ m * (q / d)) := by rw [pow_succ']; ring
    omega
  have hnum : 2 * (j + 1) - d * (d + 1) + 2 * d - 1 = 1 + (2 * d) * (2 ^ m * (q / d) - u) := by
    have h1 : 2 * (j + 1) = d * (2 ^ (m + 1) * (q / d)) + 2 := by linarith only [h2j]
    have h2 : d * (2 ^ (m + 1) * (q / d)) - d * (d + 1) + 2 * d =
        (2 * d) * (2 ^ m * (q / d) - u) := by
      set e := q / d
      have hd1_le : d * (d + 1) ≤ d * (2 ^ (m + 1) * e) := by linarith only [hmul, h2j]
      have hpow : (2 : ℤ) ^ (m + 1) = 2 * (2 : ℤ) ^ m := by rw [pow_succ']
      have huZ : (d : ℤ) = 2 * (u : ℤ) + 1 := by exact_mod_cast hu
      rw [← Int.ofNat_inj]
      simp only [Nat.cast_add, Nat.cast_sub hd1_le, Nat.cast_sub hle, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      rw [hpow, huZ]
      ring
    have hd1_le : d * (d + 1) ≤ d * (2 ^ (m + 1) * (q / d)) := by linarith only [hmul, h2j]
    omega
  have hu_eq : (d - 1) / 2 = u := by omega
  rw [hnum, hu_eq, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega)]
  omega

private lemma srsLegTail_even_drop {j m q d : ℕ} (hq : Odd q) (hj : j = 2 ^ m * q)
    (hdq : d ∣ q) (hBdc : 2 ^ (m + 1) * d ≤ srsRowLen j) :
    srsLegTail j (2 ^ (m + 1) * d) = (q / d - 2 ^ (m + 1) * d + 1) / 2 := by
  have hq1 : 1 ≤ q := by rcases hq with ⟨t, rfl⟩; omega
  have hj1 : 1 ≤ j := by
    have : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by omega)
    rw [hj]; nlinarith only [this, hq1]
  have hspec := srsRowLen_spec hj1
  set B := 2 ^ (m + 1)
  have hB2 : 2 ≤ B := by
    have : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by omega)
    dsimp only [B]; rw [pow_succ']; omega
  have hBeven : B % 2 = 0 := by dsimp only [B]; rw [pow_succ']; omega
  have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hdq (by omega)
  have hBd1 : 1 ≤ B * d := by nlinarith only [hB2, hd1]
  have hmul : (B * d) * (B * d + 1) ≤ 2 * j :=
    le_trans (Nat.mul_le_mul hBdc (Nat.add_le_add_right hBdc 1)) hspec.2.1
  unfold srsLegTail
  rw [if_pos ⟨hBd1, hmul⟩]
  have hdmul : d * (q / d) = q := Nat.mul_div_cancel' hdq
  have h2j : 2 * j = (B * d) * (q / d) := by
    calc 2 * j = 2 * (2 ^ m * q) := by rw [hj]
      _ = 2 * (2 ^ m * (d * (q / d))) := by rw [hdmul]
      _ = (B * d) * (q / d) := by dsimp only [B]; rw [pow_succ']; ring
  have hle_e : B * d + 1 ≤ q / d := by
    have : (B * d) * (B * d + 1) ≤ (B * d) * (q / d) := by linarith only [hmul, h2j]
    exact Nat.le_of_mul_le_mul_left this (by omega)
  have he_odd : (q / d) % 2 = 1 := by
    rcases hq with ⟨w, hw⟩
    by_contra h; have h2 : (q / d) % 2 = 0 := by omega
    have : (d * (q / d)) % 2 = 0 := by rw [Nat.mul_mod, h2, mul_zero, Nat.zero_mod]
    omega
  have hBd_even : (B * d) % 2 = 0 := by rw [Nat.mul_mod, hBeven, zero_mul, Nat.zero_mod]
  set r := (q / d - B * d + 1) / 2
  have h2r : 2 * r = q / d - B * d + 1 := by omega
  have hnum : 2 * (j + 1) - (B * d) * (B * d + 1) + 2 * (B * d) - 1 = 1 + (2 * (B * d)) * r := by
    have h1 : 2 * (j + 1) = (B * d) * (q / d) + 2 := by linarith only [h2j]
    have h2 : (B * d) * (q / d) - (B * d) * (B * d + 1) + 2 * (B * d) = (2 * (B * d)) * r := by
      set e := q / d
      have hle' : (B * d) * (B * d + 1) ≤ (B * d) * e := by linarith only [hmul, h2j]
      have h2rZ : (2 : ℤ) * (r : ℤ) = (e : ℤ) - (B : ℤ) * (d : ℤ) + 1 := by
        have hsub : B * d ≤ e := by omega
        have := congrArg (Nat.cast (R := ℤ)) h2r
        rw [Nat.cast_add, Nat.cast_sub hsub] at this
        push_cast at this; linarith
      rw [← Int.ofNat_inj]
      rw [Nat.cast_add, Nat.cast_sub hle']
      push_cast
      nlinarith only [h2rZ]
    have hle' : (B * d) * (B * d + 1) ≤ (B * d) * (q / d) := by linarith only [hmul, h2j]
    omega
  rw [hnum, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega)]
  omega



/-- Exact characterization of divisors of `5 * 3^k`. -/
private lemma mem_divisors_five_mul_three_pow (k d : ℕ) :
    d ∈ (5 * 3 ^ k).divisors ↔ (∃ i ≤ k, d = 3 ^ i) ∨ (∃ j ≤ k, d = 5 * 3 ^ j) := by
  have hne : 5 * 3 ^ k ≠ 0 := by positivity
  rw [Nat.mem_divisors]
  constructor
  · rintro ⟨hdvd, _⟩
    have hcop : Nat.Coprime 5 (3 ^ k) :=
      Nat.Coprime.pow_right k (by decide : Nat.Coprime 5 3)
    have hprime3 : Nat.Prime 3 := by norm_num
    have hprime5 : Nat.Prime 5 := by norm_num
    -- Split d into gcd(d, 5) * gcd(d, 3^k)
    by_cases h5 : 5 ∣ d
    · rcases h5 with ⟨u, rfl⟩
      have hu : u ∣ 3 ^ k := Nat.dvd_of_mul_dvd_mul_left (by omega : 0 < 5) hdvd
      rcases (Nat.dvd_prime_pow hprime3).mp hu with ⟨j, hjk, rfl⟩
      exact Or.inr ⟨j, hjk, rfl⟩
    · have hcop_d5 : Nat.Coprime d 5 := (hprime5.coprime_iff_not_dvd.mpr h5).symm
      have hd3 : d ∣ 3 ^ k := hcop_d5.dvd_of_dvd_mul_left hdvd
      rcases (Nat.dvd_prime_pow hprime3).mp hd3 with ⟨i, hik, rfl⟩
      exact Or.inl ⟨i, hik, rfl⟩
  · rintro (⟨i, hik, rfl⟩ | ⟨j, hjk, rfl⟩)
    · exact ⟨dvd_mul_of_dvd_right (Nat.pow_dvd_pow 3 hik) 5, hne⟩
    · exact ⟨Nat.mul_dvd_mul_left 5 (Nat.pow_dvd_pow 3 hjk), hne⟩

/-- Exact characterization of when `srsLegWidth (5 * 3^k) t = 2` for `1 <= t <= 2 * (5 * 3^k)`. -/
private lemma srsLegWidth_five_three_pow_eq_two {k t : ℕ} (hk : 1 ≤ k) (ht : t ≤ 2 * (5 * 3 ^ k)) :
    srsLegWidth (5 * 3 ^ k) t = 2 ↔
      (∃ j < k, 5 * 3 ^ j ≤ t ∧ t < 6 * 3 ^ j) ∨
      (∃ j, j + 2 ≤ k ∧ 9 * 3 ^ j ≤ t ∧ t < 10 * 3 ^ j) := by
  set n := 5 * 3 ^ k
  have hodd : Odd n := by
    have h3 : Odd (3 ^ k) := Odd.pow (by exact ⟨1, by omega⟩)
    exact Odd.mul ⟨2, by omega⟩ h3
  have hn_eq : n = 2 ^ 0 * n := by simp
  rw [srsLegWidth_eq_card_sub hodd hn_eq ht]
  have hsub : n.divisors.filter (fun d => 2 ^ (0 + 1) * d ≤ t) ⊆ n.divisors.filter (· ≤ t) := by
    intro d hd; simp only [Finset.mem_filter] at hd ⊢
    exact ⟨hd.1, by simp only [zero_add, pow_one] at hd; omega⟩
  have hsdiff_card :
      ((n.divisors.filter (· ≤ t)).card : ℤ) - ((n.divisors.filter (fun d => 2 ^ (0 + 1) * d ≤ t)).card : ℤ) =
        ((n.divisors.filter (fun d => d ≤ t ∧ t < 2 * d)).card : ℤ) := by
    have hcard := Finset.card_sdiff_of_subset hsub
    have hle := Finset.card_le_card hsub
    have hs : (n.divisors.filter (· ≤ t)) \ (n.divisors.filter (fun d => 2 ^ (0 + 1) * d ≤ t)) =
        n.divisors.filter (fun d => d ≤ t ∧ t < 2 * d) := by
      ext d; simp only [Finset.mem_sdiff, Finset.mem_filter, zero_add, pow_one, not_and, not_le]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, h2, h3 h1⟩
      · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2⟩, fun _ => h3⟩
    rw [hs] at hcard; omega
  rw [hsdiff_card]
  -- Partition active divisors into S3 (powers of 3) and S5 (5 * powers of 3)
  set S := n.divisors.filter (fun d => d ≤ t ∧ t < 2 * d)
  set S3 := S.filter (fun d => ¬ 5 ∣ d)
  set S5 := S.filter (fun d => 5 ∣ d)
  have hS_card : S.card = S3.card + S5.card := by
    have hu : S3 ∪ S5 = S := by
      ext d; simp only [S3, S5, Finset.mem_union, Finset.mem_filter]; tauto
    have hd : Disjoint S3 S5 := by
      rw [Finset.disjoint_left]; intro d h1 h2
      simp only [S3, S5, Finset.mem_filter] at h1 h2; exact h1.2 h2.2
    rw [← hu, Finset.card_union_of_disjoint hd]
  have hS3_le1 : S3.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    simp only [S3, S, n, Finset.mem_filter, mem_divisors_five_mul_three_pow] at ha hb
    rcases ha.1.1 with ⟨ia, hia, rfl⟩ | ⟨ja, _, rfl⟩
    · rcases hb.1.1 with ⟨ib, hib, rfl⟩ | ⟨jb, _, rfl⟩
      · by_contra hne
        have hne' : ia ≠ ib := fun h => hne (by rw [h])
        have hlt : ia < ib ∨ ib < ia := by omega
        rcases hlt with h | h
        · have hpow : 3 ^ (ia + 1) ≤ 3 ^ ib := Nat.pow_le_pow_right (by omega) h
          rw [pow_succ'] at hpow; omega
        · have hpow : 3 ^ (ib + 1) ≤ 3 ^ ia := Nat.pow_le_pow_right (by omega) h
          rw [pow_succ'] at hpow; omega
      · exact absurd (dvd_mul_right 5 _) hb.2
    · exact absurd (dvd_mul_right 5 _) ha.2
  have hS5_le1 : S5.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    simp only [S5, S, n, Finset.mem_filter, mem_divisors_five_mul_three_pow] at ha hb
    have h5ndvd3 : ∀ i, ¬ 5 ∣ 3 ^ i := by
      intro i hdvd
      have hcop : Nat.Coprime 5 (3 ^ i) := Nat.Coprime.pow_right i (by decide)
      have := Nat.dvd_gcd (dvd_refl 5) hdvd
      rw [hcop.gcd_eq_one] at this; omega
    rcases ha.1.1 with ⟨ia, _, rfl⟩ | ⟨ja, _, rfl⟩
    · exact absurd ha.2 (h5ndvd3 ia)
    · rcases hb.1.1 with ⟨ib, _, rfl⟩ | ⟨jb, _, rfl⟩
      · exact absurd hb.2 (h5ndvd3 ib)
      · by_contra hne
        have hne' : ja ≠ jb := fun h => hne (by rw [h])
        have hlt : ja < jb ∨ jb < ja := by omega
        rcases hlt with h | h
        · have hpow : 3 ^ (ja + 1) ≤ 3 ^ jb := Nat.pow_le_pow_right (by omega) h
          rw [pow_succ'] at hpow; omega
        · have hpow : 3 ^ (jb + 1) ≤ 3 ^ ja := Nat.pow_le_pow_right (by omega) h
          rw [pow_succ'] at hpow; omega
  have hS_eq2 : (S.card : ℤ) = 2 ↔ S3.Nonempty ∧ S5.Nonempty := by
    constructor
    · intro h
      have h2 : S.card = 2 := by omega
      rw [Finset.nonempty_iff_ne_empty, Finset.nonempty_iff_ne_empty]
      constructor <;> (intro he; rw [he, Finset.card_empty] at hS_card; omega)
    · rintro ⟨h3, h5⟩
      have c3 : 1 ≤ S3.card := Finset.one_le_card.mpr h3
      have c5 : 1 ≤ S5.card := Finset.one_le_card.mpr h5
      have : S.card = 2 := by omega
      exact_mod_cast this
  rw [hS_eq2]
  have h5ndvd3 : ∀ i, ¬ 5 ∣ 3 ^ i := by
    intro i hdvd
    have hcop : Nat.Coprime 5 (3 ^ i) := Nat.Coprime.pow_right i (by decide)
    have := Nat.dvd_gcd (dvd_refl 5) hdvd
    rw [hcop.gcd_eq_one] at this; omega
  constructor
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    simp only [S3, S5, S, n, Finset.mem_filter, mem_divisors_five_mul_three_pow] at ha hb
    rcases ha.1.1 with ⟨i, hik, rfl⟩ | ⟨ja, _, rfl⟩
    · rcases hb.1.1 with ⟨ib, _, rfl⟩ | ⟨j, hjk, rfl⟩
      · exact absurd hb.2 (h5ndvd3 ib)
      · have h1 := ha.1.2.1; have h2 := ha.1.2.2
        have h3 := hb.1.2.1; have h4 := hb.1.2.2
        have hi_gt : j < i := by
          by_contra hle; push_neg at hle
          have : 3 ^ i ≤ 3 ^ j := Nat.pow_le_pow_right (by omega) hle
          omega
        have hi_lt : i ≤ j + 2 := by
          by_contra hgt; push_neg at hgt
          have hpow : 3 ^ (j + 3) ≤ 3 ^ i := Nat.pow_le_pow_right (by omega) hgt
          have h27 : 3 ^ (j + 3) = 27 * 3 ^ j := by rw [pow_add]; ring
          omega
        have hcase : i = j + 1 ∨ i = j + 2 := by omega
        rcases hcase with rfl | rfl
        · left
          have h3p : 3 ^ (j + 1) = 3 * 3 ^ j := by rw [pow_succ']
          exact ⟨j, by omega, h3, by omega⟩
        · right
          have h9p : 3 ^ (j + 2) = 9 * 3 ^ j := by rw [pow_add]; ring
          exact ⟨j, hik, by omega, by omega⟩
    · exact absurd (dvd_mul_right 5 _) ha.2
  · rintro (⟨j, hjk, h1, h2⟩ | ⟨j, hjk, h1, h2⟩)
    · refine ⟨⟨3 ^ (j + 1), ?_⟩, ⟨5 * 3 ^ j, ?_⟩⟩
      · simp only [S3, S, n, Finset.mem_filter, mem_divisors_five_mul_three_pow]
        have h3p : 3 ^ (j + 1) = 3 * 3 ^ j := by rw [pow_succ']
        exact ⟨⟨Or.inl ⟨j + 1, by omega, rfl⟩, by omega, by omega⟩, h5ndvd3 (j + 1)⟩
      · simp only [S5, S, n, Finset.mem_filter, mem_divisors_five_mul_three_pow]
        exact ⟨⟨Or.inr ⟨j, by omega, rfl⟩, h1, by omega⟩, dvd_mul_right 5 _⟩
    · refine ⟨⟨3 ^ (j + 2), ?_⟩, ⟨5 * 3 ^ j, ?_⟩⟩
      · simp only [S3, S, n, Finset.mem_filter, mem_divisors_five_mul_three_pow]
        have h9p : 3 ^ (j + 2) = 9 * 3 ^ j := by rw [pow_add]; ring
        exact ⟨⟨Or.inl ⟨j + 2, hjk, rfl⟩, by omega, by omega⟩, h5ndvd3 (j + 2)⟩
      · simp only [S5, S, n, Finset.mem_filter, mem_divisors_five_mul_three_pow]
        exact ⟨⟨Or.inr ⟨j, by omega, rfl⟩, by omega, by omega⟩, dvd_mul_right 5 _⟩

/-- Geometric sum helper: `2 * ∑_{j < m} 3^j = 3^m - 1`. -/
private lemma two_mul_sum_three_pow (m : ℕ) :
    2 * (∑ j ∈ Finset.range m, 3 ^ j) = 3 ^ m - 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      have h1 : 1 ≤ 3 ^ m := Nat.one_le_pow m 3 (by omega)
      rw [pow_succ']
      omega

/-- Exact count of `2`s in `srsWidthsFull n` expressed via legs `1..srsRowLen n`. -/
private lemma srsWidthTwoExtent_eq {n : ℕ} (hn : 1 ≤ n)
    (hWc : srsLegWidth n (srsRowLen n) = 2) :
    srsWidthTwoExtent n =
      2 * (∑ t ∈ (Finset.Icc 1 (srsRowLen n)).filter (fun t => srsLegWidth n t = 2),
        (srsLegTail n t - srsLegTail n (t + 1))) - 1 := by
  set c := srsRowLen n
  have hspec := srsRowLen_spec hn
  have hfilt_half : ((srsWidthsHalf n).filter (· == 2)).length =
      ∑ t ∈ (Finset.Icc 1 c).filter (fun t => srsLegWidth n t = 2),
        (srsLegTail n t - srsLegTail n (t + 1)) := by
    unfold srsWidthsHalf
    rw [List.filter_flatten, List.length_flatten, List.map_map]
    have hmap : ((List.range c).map (fun idx =>
        ((List.replicate (srsLegTail n (idx + 1) - srsLegTail n (idx + 1 + 1))
          (srsLegWidth n (idx + 1))).filter (· == 2)).length)).sum =
        ∑ idx ∈ Finset.range c,
          if srsLegWidth n (idx + 1) = 2 then srsLegTail n (idx + 1) - srsLegTail n (idx + 2) else 0 := by
      have hsum : ∀ (m : ℕ),
          ((List.range m).map (fun idx =>
            ((List.replicate (srsLegTail n (idx + 1) - srsLegTail n (idx + 1 + 1))
              (srsLegWidth n (idx + 1))).filter (· == 2)).length)).sum =
          ∑ idx ∈ Finset.range m,
            if srsLegWidth n (idx + 1) = 2 then srsLegTail n (idx + 1) - srsLegTail n (idx + 2) else 0 := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
            rw [List.range_succ, List.map_append, List.sum_append, ih, List.map_singleton,
              List.sum_singleton, Finset.sum_range_succ]
            congr 1
            by_cases h2 : srsLegWidth n (m + 1) = 2
            · rw [if_pos h2, h2]
              simp [List.filter_replicate]
            · rw [if_neg h2]
              have hb : (srsLegWidth n (m + 1) == 2) = false := by simp [h2]
              simp [List.filter_replicate, hb]
      exact hsum c
    rw [List.map_map]
    change ((List.range c).map (fun idx =>
        ((List.replicate (srsLegTail n (idx + 1) - srsLegTail n (idx + 1 + 1))
          (srsLegWidth n (idx + 1))).filter (· == 2)).length)).sum = _
    rw [hmap, ← Finset.sum_filter]
    symm
    apply Finset.sum_bij (fun t _ => t - 1)
    · intro t ht; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range] at ht ⊢
      exact ⟨by omega, by rw [show t - 1 + 1 = t by omega]; exact ht.2⟩
    · intro t1 ht1 t2 ht2 h; simp only [Finset.mem_filter, Finset.mem_Icc] at ht1 ht2; omega
    · intro idx hidx; simp only [Finset.mem_filter, Finset.mem_range] at hidx
      exact ⟨idx + 1, by simp only [Finset.mem_filter, Finset.mem_Icc]; exact ⟨⟨by omega, by omega⟩, hidx.2⟩, by omega⟩
    · intro t ht; simp only [Finset.mem_filter, Finset.mem_Icc] at ht
      have h1 : t - 1 + 1 = t := by omega
      have h2 : t - 1 + 2 = t + 1 := by omega
      rw [h1, h2]
  -- Also last element of srsWidthsHalf n is srsLegWidth n c = 2!
  have hne_half : srsWidthsHalf n ≠ [] := by
    have hlen := srsWidthsHalf_len hn
    intro h; rw [h] at hlen; simp at hlen; omega
  have hlast_eq : (srsWidthsHalf n).getLast hne_half = 2 := by
    -- Last block of srsWidthsHalf n is replicate (T_c - T_{c+1}) (W_c), which is nonempty!
    have hcm1 : c = (c - 1) + 1 := by omega
    have hsplit : srsWidthsHalf n =
        ((List.range (c - 1)).map fun idx =>
          List.replicate (srsLegTail n (idx + 1) - srsLegTail n (idx + 2)) (srsLegWidth n (idx + 1))).flatten ++
        List.replicate (srsLegTail n c - srsLegTail n (c + 1)) (srsLegWidth n c) := by
      unfold srsWidthsHalf
      change ((List.range c).map fun idx =>
          List.replicate (srsLegTail n (idx + 1) - srsLegTail n (idx + 2)) (srsLegWidth n (idx + 1))).flatten = _
      conv_lhs => rw [hcm1, List.range_succ, List.map_append, List.flatten_append,
        List.map_singleton, List.flatten_singleton]
      rw [← hcm1, show c - 1 + 2 = c + 1 by omega]
    have hrep_ne : List.replicate (srsLegTail n c - srsLegTail n (c + 1)) (srsLegWidth n c) ≠ [] := by
      have hpos : 0 < srsLegTail n c - srsLegTail n (c + 1) := srsLegTail_sub_pos hn hspec.1 le_rfl
      simp; omega
    have hgl : (srsWidthsHalf n).getLast? = some (srsLegWidth n c) := by
      have hpos : 0 < srsLegTail n c - srsLegTail n (c + 1) := srsLegTail_sub_pos hn hspec.1 le_rfl
      rw [hsplit, List.getLast?_append_of_ne_nil _ hrep_ne, List.getLast?_replicate,
        if_neg (by omega)]
    rw [List.getLast?_eq_some_getLast hne_half] at hgl
    rw [Option.some.inj hgl, hWc]
  have hrev_eq : (srsWidthsHalf n).reverse = 2 :: (srsWidthsHalf n).reverse.tail := by
    cases hr : (srsWidthsHalf n).reverse with
    | nil => exact absurd (List.reverse_eq_nil_iff.mp hr) hne_half
    | cons h0 t0 =>
        have : h0 = 2 := by
          have := congrArg List.head? hr
          rw [List.head?_reverse, List.getLast?_eq_some_getLast hne_half, hlast_eq] at this
          exact Option.some.inj this.symm
        simp [this]
  have htail_filt : ((srsWidthsHalf n).reverse.tail.filter (· == 2)).length + 1 =
      ((srsWidthsHalf n).filter (· == 2)).length := by
    have h1 : ((srsWidthsHalf n).reverse.filter (· == 2)).length =
        ((srsWidthsHalf n).filter (· == 2)).length := by
      rw [List.filter_reverse, List.length_reverse]
    rw [← h1]
    conv_rhs => rw [hrev_eq]
    simp [List.filter_cons]
  unfold srsWidthTwoExtent srsWidthsFull
  dsimp only
  rw [List.filter_append, List.length_append, hfilt_half]
  omega

/-- Telescoping sum of leg lengths over `[u, v]` (`1 <= u <= v <= srsRowLen n`). -/
private lemma sum_leg_lengths_Icc {n u v : ℕ} (hn : 1 ≤ n) (hu : 1 ≤ u) (huv : u ≤ v)
    (hvc : v ≤ srsRowLen n) :
    ∑ t ∈ Finset.Icc u v, (srsLegTail n t - srsLegTail n (t + 1)) =
      srsLegTail n u - srsLegTail n (v + 1) := by
  have hanti : ∀ t, 1 ≤ t → t ≤ srsRowLen n → srsLegTail n (t + 1) ≤ srsLegTail n t := by
    intro t ht1 htc
    by_cases hlt : t < srsRowLen n
    · exact le_of_lt (srsLegTail_strict_anti hn ht1 hlt)
    · have : t = srsRowLen n := by omega
      subst this; rw [srsLegTail_succ_rowLen hn]; exact Nat.zero_le _
  induction v with
  | zero => omega
  | succ v ih =>
      by_cases hbase : u = v + 1
      · subst hbase; simp
      · have huv' : u ≤ v := by omega
        have hvc' : v ≤ srsRowLen n := by omega
        have hIcc : Finset.Icc u (v + 1) = insert (v + 1) (Finset.Icc u v) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih huv' hvc']
        have hle1 : srsLegTail n (v + 1) ≤ srsLegTail n u := by
          have : ∀ m, u ≤ m → m ≤ srsRowLen n → srsLegTail n m ≤ srsLegTail n u := by
            intro m hum hmc
            induction m with
            | zero => omega
            | succ m ihm =>
                by_cases hb : u = m + 1
                · subst hb; exact le_rfl
                · exact le_trans (hanti m (by omega) (by omega)) (ihm (by omega) (by omega))
          exact this (v + 1) (by omega) hvc
        have hle2 : srsLegTail n (v + 1 + 1) ≤ srsLegTail n (v + 1) := hanti (v + 1) (by omega) hvc
        omega

theorem main_proof :
    ∀ k : ℕ, 1 ≤ k → srsWidthTwoExtent (5 * 3 ^ k) = 2 * 3 ^ (k - 1) - 1 := by
  intro k hk
  set n := 5 * 3 ^ k
  have hn1 : 1 ≤ n := by have : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by omega); dsimp only [n]; omega
  have hodd : Odd n := Odd.mul ⟨2, by omega⟩ (Odd.pow ⟨1, by omega⟩)
  have hn_eq : n = 2 ^ 0 * n := by simp
  set c := srsRowLen n
  have hspec := srsRowLen_spec hn1
  have hc_le_2n : c ≤ 2 * n := by
    by_contra hgt; have hge : 2 * n + 1 ≤ c := by omega
    nlinarith only [hge, hspec.2.1, hn1]
  -- Exact extent of complete Type A interval [5*3^j, 6*3^j - 1] (when 6*3^j <= c):
  have hExtA : ∀ j, j < k → 6 * 3 ^ j ≤ c →
      2 * (∑ t ∈ Finset.Icc (5 * 3 ^ j) (6 * 3 ^ j - 1), (srsLegTail n t - srsLegTail n (t + 1))) =
        3 ^ (k - 1 - j) + 3 ^ j := by
    intro j hjk h6c
    have h3j1 : 1 ≤ 3 ^ j := Nat.one_le_pow j 3 (by omega)
    rw [sum_leg_lengths_Icc hn1 (by omega) (by omega) (by omega),
      show 6 * 3 ^ j - 1 + 1 = 6 * 3 ^ j by omega]
    have hd1 : 5 * 3 ^ j ∣ n := Nat.mul_dvd_mul_left 5 (Nat.pow_dvd_pow 3 (by omega))
    have hd2 : 3 ^ (j + 1) ∣ n := dvd_mul_of_dvd_right (Nat.pow_dvd_pow 3 (by omega)) 5
    have hq1 : n / (5 * 3 ^ j) = 3 ^ (k - j) := by
      have hmul : 5 * 3 ^ j * 3 ^ (k - j) = n := by
        dsimp only [n]; rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' (by omega)]
      rw [← hmul, Nat.mul_div_right _ (by positivity)]
    have hq2 : n / (3 ^ (j + 1)) = 5 * 3 ^ (k - 1 - j) := by
      have hmul : 3 ^ (j + 1) * (5 * 3 ^ (k - 1 - j)) = n := by
        dsimp only [n]
        calc 3 ^ (j + 1) * (5 * 3 ^ (k - 1 - j)) = 5 * (3 ^ (j + 1) * 3 ^ (k - 1 - j)) := by ring
          _ = 5 * 3 ^ ((j + 1) + (k - 1 - j)) := by rw [← pow_add]
          _ = 5 * 3 ^ k := by rw [show (j + 1) + (k - 1 - j) = k by omega]
      rw [← hmul, Nat.mul_div_right _ (by positivity)]
    have h6eq : 6 * 3 ^ j = 2 ^ (0 + 1) * 3 ^ (j + 1) := by rw [zero_add, pow_one, pow_succ']; ring
    have hT1 := srsLegTail_odd_dvd hodd hn_eq hd1 (by omega)
    have hT2 := srsLegTail_even_drop hodd hn_eq hd2 (by rw [← h6eq]; exact h6c)
    rw [h6eq, hT1, hT2, hq1, hq2]
    have h3j_odd : (5 * 3 ^ j) % 2 = 1 := by
      have : Odd (5 * 3 ^ j) := Odd.mul ⟨2, by omega⟩ (Odd.pow ⟨1, by omega⟩)
      rcases this with ⟨t, ht⟩; omega
    have hnum2_even : (5 * 3 ^ (k - 1 - j) - 2 ^ (0 + 1) * 3 ^ (j + 1) + 1) % 2 = 0 := by
      have hodd5 : Odd (5 * 3 ^ (k - 1 - j)) := Odd.mul ⟨2, by omega⟩ (Odd.pow ⟨1, by omega⟩)
      have hle_cmp : 2 ^ (0 + 1) * 3 ^ (j + 1) ≤ 5 * 3 ^ (k - 1 - j) := by
        -- From 6*3^j <= c, (6*3^j)*(6*3^j + 1) <= 2*n = (6*3^j) * (5 * 3^(k-1-j))!
        have hmul_le : (6 * 3 ^ j) * (6 * 3 ^ j + 1) ≤ 2 * n :=
          le_trans (Nat.mul_le_mul h6c (Nat.add_le_add_right h6c 1)) hspec.2.1
        have h2n_eq : 2 * n = (6 * 3 ^ j) * (5 * 3 ^ (k - 1 - j)) := by
          have : 3 ^ j * 3 ^ (k - 1 - j) = 3 ^ (k - 1) := by
            rw [← pow_add, show j + (k - 1 - j) = k - 1 by omega]
          have h3k : 3 ^ k = 3 * 3 ^ (k - 1) := by
            conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
          dsimp only [n]; rw [h3k, ← this]; ring
        have hmul_le' : (6 * 3 ^ j) * (6 * 3 ^ j + 1) ≤ (6 * 3 ^ j) * (5 * 3 ^ (k - 1 - j)) := by
          linarith only [hmul_le, h2n_eq]
        have : 6 * 3 ^ j + 1 ≤ 5 * 3 ^ (k - 1 - j) :=
          Nat.le_of_mul_le_mul_left hmul_le' (by omega)
        rw [← h6eq]; omega
      rcases hodd5 with ⟨t, ht⟩
      have hev : (2 ^ (0 + 1) * 3 ^ (j + 1)) % 2 = 0 := by simp [pow_succ']
      omega
    have hpow_k : 3 ^ (k - j) = 3 * 3 ^ (k - 1 - j) := by
      conv_lhs => rw [show k - j = (k - 1 - j) + 1 by omega, pow_succ']
    have h6eq' : 2 ^ (0 + 1) * 3 ^ (j + 1) = 6 * 3 ^ j := h6eq.symm
    have hle_cmp : 6 * 3 ^ j ≤ 5 * 3 ^ (k - 1 - j) := by
      have hmul_le : (6 * 3 ^ j) * (6 * 3 ^ j + 1) ≤ 2 * n :=
        le_trans (Nat.mul_le_mul h6c (Nat.add_le_add_right h6c 1)) hspec.2.1
      have h2n_eq : 2 * n = (6 * 3 ^ j) * (5 * 3 ^ (k - 1 - j)) := by
        have : 3 ^ j * 3 ^ (k - 1 - j) = 3 ^ (k - 1) := by
          rw [← pow_add, show j + (k - 1 - j) = k - 1 by omega]
        have h3k : 3 ^ k = 3 * 3 ^ (k - 1) := by
          conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
        dsimp only [n]; rw [h3k, ← this]; ring
      have hmul_le' : (6 * 3 ^ j) * (6 * 3 ^ j + 1) ≤ (6 * 3 ^ j) * (5 * 3 ^ (k - 1 - j)) := by
        linarith only [hmul_le, h2n_eq]
      have : 6 * 3 ^ j + 1 ≤ 5 * 3 ^ (k - 1 - j) :=
        Nat.le_of_mul_le_mul_left hmul_le' (by omega)
      omega
    rw [pow_zero, one_mul, h6eq', hpow_k]
    omega
  -- Exact extent of complete Type B interval [9*3^j, 10*3^j - 1] (when 10*3^j <= c):
  have hExtB : ∀ j, j + 2 ≤ k → 10 * 3 ^ j ≤ c →
      2 * (∑ t ∈ Finset.Icc (9 * 3 ^ j) (10 * 3 ^ j - 1), (srsLegTail n t - srsLegTail n (t + 1))) =
        3 ^ (k - 2 - j) + 3 ^ j := by
    intro j hjk h10c
    have h3j1 : 1 ≤ 3 ^ j := Nat.one_le_pow j 3 (by omega)
    rw [sum_leg_lengths_Icc hn1 (by omega) (by omega) (by omega),
      show 10 * 3 ^ j - 1 + 1 = 10 * 3 ^ j by omega]
    have hd1 : 3 ^ (j + 2) ∣ n := dvd_mul_of_dvd_right (Nat.pow_dvd_pow 3 hjk) 5
    have hd2 : 5 * 3 ^ j ∣ n := Nat.mul_dvd_mul_left 5 (Nat.pow_dvd_pow 3 (by omega))
    have h9eq : 9 * 3 ^ j = 3 ^ (j + 2) := by rw [pow_add]; ring
    have h10eq : 10 * 3 ^ j = 2 ^ (0 + 1) * (5 * 3 ^ j) := by rw [zero_add, pow_one]; ring
    have hq1 : n / (3 ^ (j + 2)) = 5 * 3 ^ (k - 2 - j) := by
      have hmul : 3 ^ (j + 2) * (5 * 3 ^ (k - 2 - j)) = n := by
        dsimp only [n]
        calc 3 ^ (j + 2) * (5 * 3 ^ (k - 2 - j)) = 5 * (3 ^ (j + 2) * 3 ^ (k - 2 - j)) := by ring
          _ = 5 * 3 ^ ((j + 2) + (k - 2 - j)) := by rw [← pow_add]
          _ = 5 * 3 ^ k := by rw [show (j + 2) + (k - 2 - j) = k by omega]
      rw [← hmul, Nat.mul_div_right _ (by positivity)]
    have hq2 : n / (5 * 3 ^ j) = 3 ^ (k - j) := by
      have hmul : 5 * 3 ^ j * 3 ^ (k - j) = n := by
        dsimp only [n]; rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' (by omega)]
      rw [← hmul, Nat.mul_div_right _ (by positivity)]
    have hT1 := srsLegTail_odd_dvd hodd hn_eq hd1 (by rw [← h9eq]; omega)
    have hT2 := srsLegTail_even_drop hodd hn_eq hd2 (by rw [← h10eq]; exact h10c)
    rw [h9eq, h10eq, hT1, hT2, hq1, hq2, pow_zero, one_mul, ← h9eq, ← h10eq]
    have h9_odd : (9 * 3 ^ j) % 2 = 1 := by
      have : Odd (9 * 3 ^ j) := Odd.mul ⟨4, by omega⟩ (Odd.pow ⟨1, by omega⟩)
      rcases this with ⟨t, ht⟩; omega
    have hpow_k : 3 ^ (k - j) = 9 * 3 ^ (k - 2 - j) := by
      conv_lhs => rw [show k - j = (k - 2 - j) + 2 by omega, pow_add]
      ring
    have hle_cmp : 10 * 3 ^ j ≤ 3 ^ (k - j) := by
      have hmul_le : (10 * 3 ^ j) * (10 * 3 ^ j + 1) ≤ 2 * n :=
        le_trans (Nat.mul_le_mul h10c (Nat.add_le_add_right h10c 1)) hspec.2.1
      have h2n_eq : 2 * n = (10 * 3 ^ j) * 3 ^ (k - j) := by
        dsimp only [n]
        calc 2 * (5 * 3 ^ k) = 10 * 3 ^ (j + (k - j)) := by rw [Nat.add_sub_cancel' (by omega)]; ring
          _ = (10 * 3 ^ j) * 3 ^ (k - j) := by rw [pow_add]; ring
      have hmul_le' : (10 * 3 ^ j) * (10 * 3 ^ j + 1) ≤ (10 * 3 ^ j) * 3 ^ (k - j) := by
        linarith only [hmul_le, h2n_eq]
      have : 10 * 3 ^ j + 1 ≤ 3 ^ (k - j) :=
        Nat.le_of_mul_le_mul_left hmul_le' (by omega)
      omega
    have h3_odd : (3 ^ (k - j)) % 2 = 1 := by
      have : Odd (3 ^ (k - j)) := Odd.pow ⟨1, by omega⟩
      rcases this with ⟨t, ht⟩; omega
    omega
  -- Split by parity of k: k = 2*r + 1 vs k = 2*r + 2!
  rcases Nat.even_or_odd k with ⟨r', hr'⟩ | ⟨r, hr⟩
  · -- k = 2 * r' with k >= 1, so r' = r + 1 and k = 2 * r + 2
    obtain ⟨r, rfl⟩ : ∃ r, r' = r + 1 := ⟨r' - 1, by omega⟩
    have hk_eq : k = 2 * r + 2 := by omega
    have h3r1 : 1 ≤ 3 ^ r := Nat.one_le_pow r 3 (by omega)
    have h2n_eq : 2 * n = 90 * (3 ^ r * 3 ^ r) := by
      dsimp only [n]; rw [hk_eq, pow_add, show 2 * r = r + r by omega, pow_add]; ring
    -- Show 9 * 3^r <= c < 10 * 3^r!
    have hc_ge : 9 * 3 ^ r ≤ c := by
      by_contra hlt; push_neg at hlt
      have hle : c + 1 ≤ 9 * 3 ^ r := by omega
      have hmul : (c + 1) * (c + 2) ≤ (9 * 3 ^ r) * (9 * 3 ^ r + 1) :=
        Nat.mul_le_mul hle (by omega)
      nlinarith only [hmul, hspec.2.2, h2n_eq, h3r1]
    have hc_lt : c < 10 * 3 ^ r := by
      by_contra hge; push_neg at hge
      have hmul : (10 * 3 ^ r) * (10 * 3 ^ r + 1) ≤ c * (c + 1) :=
        Nat.mul_le_mul hge (by omega)
      nlinarith only [hmul, hspec.2.1, h2n_eq, h3r1]
    have hWc2 : srsLegWidth n c = 2 := by
      rw [srsLegWidth_five_three_pow_eq_two hk hc_le_2n]
      exact Or.inr ⟨r, by omega, hc_ge, hc_lt⟩
    rw [srsWidthTwoExtent_eq hn1 hWc2]
    -- Partition filtered set into:
    --   UA = biUnion_{j < r + 1} Icc (5*3^j) (6*3^j - 1)
    --   UB = biUnion_{j < r} Icc (9*3^j) (10*3^j - 1)
    --   UC = Icc (9*3^r) c
    set UA := (Finset.range (r + 1)).biUnion (fun j => Finset.Icc (5 * 3 ^ j) (6 * 3 ^ j - 1))
    set UB := (Finset.range r).biUnion (fun j => Finset.Icc (9 * 3 ^ j) (10 * 3 ^ j - 1))
    set UC := Finset.Icc (9 * 3 ^ r) c
    have hfilt_eq : (Finset.Icc 1 c).filter (fun t => srsLegWidth n t = 2) = UA ∪ UB ∪ UC := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_union, UA, UB, UC,
        Finset.mem_biUnion, Finset.mem_range]
      constructor
      · rintro ⟨⟨ht1, htc⟩, hw2⟩
        rw [srsLegWidth_five_three_pow_eq_two hk (by omega)] at hw2
        rcases hw2 with ⟨j, hjk, h1, h2⟩ | ⟨j, hjk, h1, h2⟩
        · left; left
          have hjr : j < r + 1 := by
            by_contra hge; push_neg at hge
            have hpow : 3 ^ (r + 1) ≤ 3 ^ j := Nat.pow_le_pow_right (by omega) hge
            rw [pow_succ'] at hpow; omega
          exact ⟨j, hjr, h1, by omega⟩
        · by_cases hjr : j < r
          · left; right; exact ⟨j, hjr, h1, by omega⟩
          · have hjeq : j = r := by
              by_contra hne
              have hge : r + 1 ≤ j := by omega
              have hpow : 3 ^ (r + 1) ≤ 3 ^ j := Nat.pow_le_pow_right (by omega) hge
              rw [pow_succ'] at hpow; omega
            subst hjeq; right; exact ⟨h1, htc⟩
      · rintro ((⟨j, hjr, h1, h2⟩ | ⟨j, hjr, h1, h2⟩) | ⟨h1, h2⟩)
        · have h3j1 : 1 ≤ 3 ^ j := Nat.one_le_pow j 3 (by omega)
          have hpow : 3 ^ j ≤ 3 ^ r := Nat.pow_le_pow_right (by omega) (by omega)
          have htc : t ≤ c := by omega
          refine ⟨⟨by omega, htc⟩, ?_⟩
          rw [srsLegWidth_five_three_pow_eq_two hk (by omega)]
          exact Or.inl ⟨j, by omega, h1, by omega⟩
        · have h3j1 : 1 ≤ 3 ^ j := Nat.one_le_pow j 3 (by omega)
          have hpow : 3 ^ (j + 1) ≤ 3 ^ r := Nat.pow_le_pow_right (by omega) hjr
          rw [pow_succ'] at hpow
          have htc : t ≤ c := by omega
          refine ⟨⟨by omega, htc⟩, ?_⟩
          rw [srsLegWidth_five_three_pow_eq_two hk (by omega)]
          exact Or.inr ⟨j, by omega, h1, by omega⟩
        · refine ⟨⟨by omega, h2⟩, ?_⟩
          rw [srsLegWidth_five_three_pow_eq_two hk (by omega)]
          exact Or.inr ⟨r, by omega, h1, by omega⟩
    have hdisj_AB : Disjoint UA UB := by
      rw [Finset.disjoint_left]; intro t hA hB
      simp only [UA, UB, Finset.mem_biUnion, Finset.mem_range, Finset.mem_Icc] at hA hB
      rcases hA with ⟨j1, _, h1a, h1b⟩; rcases hB with ⟨j2, _, h2a, h2b⟩
      have h1p : 1 ≤ 3 ^ j1 := Nat.one_le_pow _ 3 (by omega)
      have h2p : 1 ≤ 3 ^ j2 := Nat.one_le_pow _ 3 (by omega)
      by_cases hlt : j1 ≤ j2
      · have : 3 ^ j1 ≤ 3 ^ j2 := Nat.pow_le_pow_right (by omega) hlt; omega
      · have : 3 ^ (j2 + 1) ≤ 3 ^ j1 := Nat.pow_le_pow_right (by omega) (by omega)
        rw [pow_succ'] at this; omega
    have hdisj_AB_C : Disjoint (UA ∪ UB) UC := by
      rw [Finset.disjoint_left]; intro t hAB hC
      simp only [Finset.mem_union, UA, UB, UC, Finset.mem_biUnion, Finset.mem_range, Finset.mem_Icc] at hAB hC
      rcases hAB with ⟨j, hjr, _, h1b⟩ | ⟨j, hjr, _, h1b⟩
      · have : 3 ^ j ≤ 3 ^ r := Nat.pow_le_pow_right (by omega) (by omega); omega
      · have : 3 ^ (j + 1) ≤ 3 ^ r := Nat.pow_le_pow_right (by omega) hjr
        rw [pow_succ'] at this; omega
    have hpwA : Set.PairwiseDisjoint (Finset.range (r + 1) : Set ℕ)
        (fun j => Finset.Icc (5 * 3 ^ j) (6 * 3 ^ j - 1)) := by
      intro j1 _ j2 _ hne
      rw [Function.onFun, Finset.disjoint_left]; intro t h1 h2
      simp only [Finset.mem_Icc] at h1 h2
      have h1p : 1 ≤ 3 ^ j1 := Nat.one_le_pow _ 3 (by omega)
      have h2p : 1 ≤ 3 ^ j2 := Nat.one_le_pow _ 3 (by omega)
      rcases lt_or_gt_of_ne hne with h | h
      · have : 3 ^ (j1 + 1) ≤ 3 ^ j2 := Nat.pow_le_pow_right (by omega) h
        rw [pow_succ'] at this; omega
      · have : 3 ^ (j2 + 1) ≤ 3 ^ j1 := Nat.pow_le_pow_right (by omega) h
        rw [pow_succ'] at this; omega
    have hpwB : Set.PairwiseDisjoint (Finset.range r : Set ℕ)
        (fun j => Finset.Icc (9 * 3 ^ j) (10 * 3 ^ j - 1)) := by
      intro j1 _ j2 _ hne
      rw [Function.onFun, Finset.disjoint_left]; intro t h1 h2
      simp only [Finset.mem_Icc] at h1 h2
      have h1p : 1 ≤ 3 ^ j1 := Nat.one_le_pow _ 3 (by omega)
      have h2p : 1 ≤ 3 ^ j2 := Nat.one_le_pow _ 3 (by omega)
      rcases lt_or_gt_of_ne hne with h | h
      · have : 3 ^ (j1 + 1) ≤ 3 ^ j2 := Nat.pow_le_pow_right (by omega) h
        rw [pow_succ'] at this; omega
      · have : 3 ^ (j2 + 1) ≤ 3 ^ j1 := Nat.pow_le_pow_right (by omega) h
        rw [pow_succ'] at this; omega
    rw [hfilt_eq, Finset.sum_union hdisj_AB_C, Finset.sum_union hdisj_AB,
      Finset.sum_biUnion hpwA, Finset.sum_biUnion hpwB]
    have hsumA : 2 * (∑ j ∈ Finset.range (r + 1),
        ∑ t ∈ Finset.Icc (5 * 3 ^ j) (6 * 3 ^ j - 1), (srsLegTail n t - srsLegTail n (t + 1))) =
        ∑ j ∈ Finset.range (r + 1), (3 ^ (2 * r + 1 - j) + 3 ^ j) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j hj
      rw [Finset.mem_range] at hj
      have hpow : 3 ^ j ≤ 3 ^ r := Nat.pow_le_pow_right (by omega) (by omega)
      have := hExtA j (by omega) (by omega)
      rwa [show k - 1 - j = 2 * r + 1 - j by omega] at this
    have hsumB : 2 * (∑ j ∈ Finset.range r,
        ∑ t ∈ Finset.Icc (9 * 3 ^ j) (10 * 3 ^ j - 1), (srsLegTail n t - srsLegTail n (t + 1))) =
        ∑ j ∈ Finset.range r, (3 ^ (2 * r - j) + 3 ^ j) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j hj
      rw [Finset.mem_range] at hj
      have hpow : 3 ^ (j + 1) ≤ 3 ^ r := Nat.pow_le_pow_right (by omega) hj
      rw [pow_succ'] at hpow
      have := hExtB j (by omega) (by omega)
      rwa [show k - 2 - j = 2 * r - j by omega] at this
    have hsumC : 2 * (∑ t ∈ UC, (srsLegTail n t - srsLegTail n (t + 1))) = 3 ^ r + 1 := by
      dsimp only [UC]
      rw [sum_leg_lengths_Icc hn1 (by omega) hc_ge le_rfl, srsLegTail_succ_rowLen hn1, Nat.sub_zero]
      have h9eq : 9 * 3 ^ r = 3 ^ (r + 2) := by rw [pow_add]; ring
      have hd1 : 3 ^ (r + 2) ∣ n := dvd_mul_of_dvd_right (Nat.pow_dvd_pow 3 (by omega)) 5
      have hq1 : n / (3 ^ (r + 2)) = 5 * 3 ^ r := by
        have hmul : 3 ^ (r + 2) * (5 * 3 ^ r) = n := by
          dsimp only [n]; rw [hk_eq, pow_add, show 2 * r = r + r by omega, pow_add, pow_add]; ring
        rw [← hmul, Nat.mul_div_right _ (by positivity)]
      rw [h9eq, srsLegTail_odd_dvd hodd hn_eq hd1 (by rw [← h9eq]; exact hc_ge),
        hq1, pow_zero, one_mul, ← h9eq]
      have h9_odd : (9 * 3 ^ r) % 2 = 1 := by
        have : Odd (9 * 3 ^ r) := Odd.mul ⟨4, by omega⟩ (Odd.pow ⟨1, by omega⟩)
        rcases this with ⟨t, ht⟩; omega
      omega
    -- Combine sums!
    have hcombA : ∑ j ∈ Finset.range (r + 1), (3 ^ (2 * r + 1 - j) + 3 ^ j) =
        ∑ t ∈ Finset.range (2 * r + 2), 3 ^ t := by
      rw [Finset.sum_add_distrib]
      conv_rhs => rw [show 2 * r + 2 = (r + 1) + (r + 1) by omega, Finset.sum_range_add]
      rw [add_comm]
      congr 1
      apply Finset.sum_bij (fun j _ => r - j)
      · intro j hj; simp only [Finset.mem_range] at hj ⊢; omega
      · intro j1 h1 j2 h2 h; simp only [Finset.mem_range] at h1 h2; omega
      · intro i hi; simp only [Finset.mem_range] at hi; exact ⟨r - i, by simp only [Finset.mem_range]; omega, by omega⟩
      · intro j hj; simp only [Finset.mem_range] at hj; congr 1; omega
    have hcombB : (∑ j ∈ Finset.range r, (3 ^ (2 * r - j) + 3 ^ j)) + 3 ^ r =
        ∑ t ∈ Finset.range (2 * r + 1), 3 ^ t := by
      rw [Finset.sum_add_distrib, show 2 * r + 1 = (r + 1) + r by omega, Finset.sum_range_add]
      have h1 : (∑ x ∈ Finset.range r, 3 ^ x) + 3 ^ r = ∑ x ∈ Finset.range (r + 1), 3 ^ x := by
        rw [Finset.sum_range_succ]
      have h2 : ∑ j ∈ Finset.range r, 3 ^ (2 * r - j) = ∑ x ∈ Finset.range r, 3 ^ (r + 1 + x) := by
        apply Finset.sum_bij (fun j _ => r - 1 - j)
        · intro j hj; simp only [Finset.mem_range] at hj ⊢; omega
        · intro j1 h1 j2 h2 h; simp only [Finset.mem_range] at h1 h2; omega
        · intro i hi; simp only [Finset.mem_range] at hi; exact ⟨r - 1 - i, by simp only [Finset.mem_range]; omega, by omega⟩
        · intro j hj; simp only [Finset.mem_range] at hj; congr 1; omega
      linarith only [h1, h2]
    have hg1 := two_mul_sum_three_pow (2 * r + 2)
    have hg2 := two_mul_sum_three_pow (2 * r + 1)
    have h3p : 3 ^ (2 * r + 2) = 3 * 3 ^ (2 * r + 1) := by rw [pow_succ']
    have hkm1 : k - 1 = 2 * r + 1 := by omega
    rw [hkm1]
    have h1le : 1 ≤ 3 ^ (2 * r + 1) := Nat.one_le_pow _ 3 (by omega)
    omega
  · -- k = 2 * r + 1 (odd!)
    have h3r1 : 1 ≤ 3 ^ r := Nat.one_le_pow r 3 (by omega)
    have h2n_eq : 2 * n = 30 * (3 ^ r * 3 ^ r) := by
      dsimp only [n]; rw [hr, pow_succ, show 2 * r = r + r by omega, pow_add]; ring
    have hc_ge : 5 * 3 ^ r ≤ c := by
      by_contra hlt; push_neg at hlt
      have hle : c + 1 ≤ 5 * 3 ^ r := by omega
      have hmul : (c + 1) * (c + 2) ≤ (5 * 3 ^ r) * (5 * 3 ^ r + 1) :=
        Nat.mul_le_mul hle (by omega)
      nlinarith only [hmul, hspec.2.2, h2n_eq, h3r1]
    have hc_lt : c < 6 * 3 ^ r := by
      by_contra hge; push_neg at hge
      have hmul : (6 * 3 ^ r) * (6 * 3 ^ r + 1) ≤ c * (c + 1) :=
        Nat.mul_le_mul hge (by omega)
      nlinarith only [hmul, hspec.2.1, h2n_eq, h3r1]
    have hWc2 : srsLegWidth n c = 2 := by
      rw [srsLegWidth_five_three_pow_eq_two hk hc_le_2n]
      exact Or.inl ⟨r, by omega, hc_ge, hc_lt⟩
    rw [srsWidthTwoExtent_eq hn1 hWc2]
    set UA := (Finset.range r).biUnion (fun j => Finset.Icc (5 * 3 ^ j) (6 * 3 ^ j - 1))
    set UB := (Finset.range r).biUnion (fun j => Finset.Icc (9 * 3 ^ j) (10 * 3 ^ j - 1))
    set UC := Finset.Icc (5 * 3 ^ r) c
    have hfilt_eq : (Finset.Icc 1 c).filter (fun t => srsLegWidth n t = 2) = UA ∪ UB ∪ UC := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_union, UA, UB, UC,
        Finset.mem_biUnion, Finset.mem_range]
      constructor
      · rintro ⟨⟨ht1, htc⟩, hw2⟩
        rw [srsLegWidth_five_three_pow_eq_two hk (by omega)] at hw2
        rcases hw2 with ⟨j, hjk, h1, h2⟩ | ⟨j, hjk, h1, h2⟩
        · by_cases hjr : j < r
          · left; left; exact ⟨j, hjr, h1, by omega⟩
          · have hjeq : j = r := by
              by_contra hne
              have hge : r + 1 ≤ j := by omega
              have hpow : 3 ^ (r + 1) ≤ 3 ^ j := Nat.pow_le_pow_right (by omega) hge
              rw [pow_succ'] at hpow; omega
            subst hjeq; right; exact ⟨h1, htc⟩
        · left; right
          have hjr : j < r := by
            by_contra hge; push_neg at hge
            have hpow : 3 ^ r ≤ 3 ^ j := Nat.pow_le_pow_right (by omega) hge
            omega
          exact ⟨j, hjr, h1, by omega⟩
      · rintro ((⟨j, hjr, h1, h2⟩ | ⟨j, hjr, h1, h2⟩) | ⟨h1, h2⟩)
        · have h3j1 : 1 ≤ 3 ^ j := Nat.one_le_pow j 3 (by omega)
          have hpow : 3 ^ (j + 1) ≤ 3 ^ r := Nat.pow_le_pow_right (by omega) hjr
          rw [pow_succ'] at hpow
          have htc : t ≤ c := by omega
          refine ⟨⟨by omega, htc⟩, ?_⟩
          rw [srsLegWidth_five_three_pow_eq_two hk (by omega)]
          exact Or.inl ⟨j, by omega, h1, by omega⟩
        · have h3j1 : 1 ≤ 3 ^ j := Nat.one_le_pow j 3 (by omega)
          have hpow : 3 ^ (j + 1) ≤ 3 ^ r := Nat.pow_le_pow_right (by omega) hjr
          rw [pow_succ'] at hpow
          have htc : t ≤ c := by omega
          refine ⟨⟨by omega, htc⟩, ?_⟩
          rw [srsLegWidth_five_three_pow_eq_two hk (by omega)]
          exact Or.inr ⟨j, by omega, h1, by omega⟩
        · refine ⟨⟨by omega, h2⟩, ?_⟩
          rw [srsLegWidth_five_three_pow_eq_two hk (by omega)]
          exact Or.inl ⟨r, by omega, h1, by omega⟩
    have hdisj_AB : Disjoint UA UB := by
      rw [Finset.disjoint_left]; intro t hA hB
      simp only [UA, UB, Finset.mem_biUnion, Finset.mem_range, Finset.mem_Icc] at hA hB
      rcases hA with ⟨j1, _, h1a, h1b⟩; rcases hB with ⟨j2, _, h2a, h2b⟩
      have h1p : 1 ≤ 3 ^ j1 := Nat.one_le_pow _ 3 (by omega)
      have h2p : 1 ≤ 3 ^ j2 := Nat.one_le_pow _ 3 (by omega)
      by_cases hlt : j1 ≤ j2
      · have : 3 ^ j1 ≤ 3 ^ j2 := Nat.pow_le_pow_right (by omega) hlt; omega
      · have : 3 ^ (j2 + 1) ≤ 3 ^ j1 := Nat.pow_le_pow_right (by omega) (by omega)
        rw [pow_succ'] at this; omega
    have hdisj_AB_C : Disjoint (UA ∪ UB) UC := by
      rw [Finset.disjoint_left]; intro t hAB hC
      simp only [Finset.mem_union, UA, UB, UC, Finset.mem_biUnion, Finset.mem_range, Finset.mem_Icc] at hAB hC
      rcases hAB with ⟨j, hjr, _, h1b⟩ | ⟨j, hjr, _, h1b⟩
      · have : 3 ^ (j + 1) ≤ 3 ^ r := Nat.pow_le_pow_right (by omega) hjr
        rw [pow_succ'] at this; omega
      · have : 3 ^ (j + 1) ≤ 3 ^ r := Nat.pow_le_pow_right (by omega) hjr
        rw [pow_succ'] at this; omega
    have hpwA : Set.PairwiseDisjoint (Finset.range r : Set ℕ)
        (fun j => Finset.Icc (5 * 3 ^ j) (6 * 3 ^ j - 1)) := by
      intro j1 _ j2 _ hne
      rw [Function.onFun, Finset.disjoint_left]; intro t h1 h2
      simp only [Finset.mem_Icc] at h1 h2
      have h1p : 1 ≤ 3 ^ j1 := Nat.one_le_pow _ 3 (by omega)
      have h2p : 1 ≤ 3 ^ j2 := Nat.one_le_pow _ 3 (by omega)
      rcases lt_or_gt_of_ne hne with h | h
      · have : 3 ^ (j1 + 1) ≤ 3 ^ j2 := Nat.pow_le_pow_right (by omega) h
        rw [pow_succ'] at this; omega
      · have : 3 ^ (j2 + 1) ≤ 3 ^ j1 := Nat.pow_le_pow_right (by omega) h
        rw [pow_succ'] at this; omega
    have hpwB : Set.PairwiseDisjoint (Finset.range r : Set ℕ)
        (fun j => Finset.Icc (9 * 3 ^ j) (10 * 3 ^ j - 1)) := by
      intro j1 _ j2 _ hne
      rw [Function.onFun, Finset.disjoint_left]; intro t h1 h2
      simp only [Finset.mem_Icc] at h1 h2
      have h1p : 1 ≤ 3 ^ j1 := Nat.one_le_pow _ 3 (by omega)
      have h2p : 1 ≤ 3 ^ j2 := Nat.one_le_pow _ 3 (by omega)
      rcases lt_or_gt_of_ne hne with h | h
      · have : 3 ^ (j1 + 1) ≤ 3 ^ j2 := Nat.pow_le_pow_right (by omega) h
        rw [pow_succ'] at this; omega
      · have : 3 ^ (j2 + 1) ≤ 3 ^ j1 := Nat.pow_le_pow_right (by omega) h
        rw [pow_succ'] at this; omega
    rw [hfilt_eq, Finset.sum_union hdisj_AB_C, Finset.sum_union hdisj_AB,
      Finset.sum_biUnion hpwA, Finset.sum_biUnion hpwB]
    have hsumA : 2 * (∑ j ∈ Finset.range r,
        ∑ t ∈ Finset.Icc (5 * 3 ^ j) (6 * 3 ^ j - 1), (srsLegTail n t - srsLegTail n (t + 1))) =
        ∑ j ∈ Finset.range r, (3 ^ (2 * r - j) + 3 ^ j) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j hj
      rw [Finset.mem_range] at hj
      have hpow : 3 ^ (j + 1) ≤ 3 ^ r := Nat.pow_le_pow_right (by omega) hj
      rw [pow_succ'] at hpow
      have := hExtA j (by omega) (by omega)
      rwa [show k - 1 - j = 2 * r - j by omega] at this
    have hsumB : 2 * (∑ j ∈ Finset.range r,
        ∑ t ∈ Finset.Icc (9 * 3 ^ j) (10 * 3 ^ j - 1), (srsLegTail n t - srsLegTail n (t + 1))) =
        ∑ j ∈ Finset.range r, (3 ^ (2 * r - 1 - j) + 3 ^ j) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j hj
      rw [Finset.mem_range] at hj
      have hpow : 3 ^ (j + 1) ≤ 3 ^ r := Nat.pow_le_pow_right (by omega) hj
      rw [pow_succ'] at hpow
      have := hExtB j (by omega) (by omega)
      rwa [show k - 2 - j = 2 * r - 1 - j by omega] at this
    have hsumC : 2 * (∑ t ∈ UC, (srsLegTail n t - srsLegTail n (t + 1))) = 3 ^ r + 1 := by
      dsimp only [UC]
      rw [sum_leg_lengths_Icc hn1 (by omega) hc_ge le_rfl, srsLegTail_succ_rowLen hn1, Nat.sub_zero]
      have hd1 : 5 * 3 ^ r ∣ n := Nat.mul_dvd_mul_left 5 (Nat.pow_dvd_pow 3 (by omega))
      have hq1 : n / (5 * 3 ^ r) = 3 ^ (r + 1) := by
        have hmul : 5 * 3 ^ r * 3 ^ (r + 1) = n := by
          dsimp only [n]; rw [hr, mul_assoc, ← pow_add, show r + (r + 1) = 2 * r + 1 by omega]
        rw [← hmul, Nat.mul_div_right _ (by positivity)]
      rw [srsLegTail_odd_dvd hodd hn_eq hd1 hc_ge, hq1, pow_zero, one_mul]
      have h5_odd : (5 * 3 ^ r) % 2 = 1 := by
        have : Odd (5 * 3 ^ r) := Odd.mul ⟨2, by omega⟩ (Odd.pow ⟨1, by omega⟩)
        rcases this with ⟨t, ht⟩; omega
      have h3p : 3 ^ (r + 1) = 3 * 3 ^ r := by rw [pow_succ']
      omega
    have hcombA : (∑ j ∈ Finset.range r, (3 ^ (2 * r - j) + 3 ^ j)) + 3 ^ r =
        ∑ t ∈ Finset.range (2 * r + 1), 3 ^ t := by
      rw [Finset.sum_add_distrib, show 2 * r + 1 = (r + 1) + r by omega, Finset.sum_range_add]
      have h1 : (∑ x ∈ Finset.range r, 3 ^ x) + 3 ^ r = ∑ x ∈ Finset.range (r + 1), 3 ^ x := by
        rw [Finset.sum_range_succ]
      have h2 : ∑ j ∈ Finset.range r, 3 ^ (2 * r - j) = ∑ x ∈ Finset.range r, 3 ^ (r + 1 + x) := by
        apply Finset.sum_bij (fun j _ => r - 1 - j)
        · intro j hj; simp only [Finset.mem_range] at hj ⊢; omega
        · intro j1 h1 j2 h2 h; simp only [Finset.mem_range] at h1 h2; omega
        · intro i hi; simp only [Finset.mem_range] at hi; exact ⟨r - 1 - i, by simp only [Finset.mem_range]; omega, by omega⟩
        · intro j hj; simp only [Finset.mem_range] at hj; congr 1; omega
      linarith only [h1, h2]
    have hcombB : ∑ j ∈ Finset.range r, (3 ^ (2 * r - 1 - j) + 3 ^ j) =
        ∑ t ∈ Finset.range (2 * r), 3 ^ t := by
      rw [Finset.sum_add_distrib, show 2 * r = r + r by omega, Finset.sum_range_add, add_comm]
      congr 1
      apply Finset.sum_bij (fun j _ => r - 1 - j)
      · intro j hj; simp only [Finset.mem_range] at hj ⊢; omega
      · intro j1 h1 j2 h2 h; simp only [Finset.mem_range] at h1 h2; omega
      · intro i hi; simp only [Finset.mem_range] at hi; exact ⟨r - 1 - i, by simp only [Finset.mem_range]; omega, by omega⟩
      · intro j hj; simp only [Finset.mem_range] at hj; congr 1; omega
    have hg1 := two_mul_sum_three_pow (2 * r + 1)
    have hg2 := two_mul_sum_three_pow (2 * r)
    have h3p : 3 ^ (2 * r + 1) = 3 * 3 ^ (2 * r) := by rw [pow_succ']
    have hkm1 : k - 1 = 2 * r := by omega
    rw [hkm1]
    have h1le : 1 ≤ 3 ^ (2 * r) := Nat.one_le_pow _ 3 (by omega)
    omega

end OMA.A338486Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a338486.main :=
  OMA.A338486Proof.main_proof
