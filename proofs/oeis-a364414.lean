import OMAStatements.S_oeis_a364414

namespace OMA.A364414Proof

open OMA.S_oeis_a364414

private lemma srsRowLen_spec {j : ℕ} (hj : 1 ≤ j) :
    1 ≤ srsRowLen j ∧
    srsRowLen j * (srsRowLen j + 1) ≤ 2 * j ∧
    2 * j < (srsRowLen j + 1) * (srsRowLen j + 2) := by
  unfold srsRowLen
  set s := Nat.sqrt (8 * j + 1)
  have hs1 : s * s ≤ 8 * j + 1 := Nat.sqrt_le (8 * j + 1)
  have hs2 : 8 * j + 1 < (s + 1) * (s + 1) := Nat.lt_succ_sqrt (8 * j + 1)
  have hs3 : 3 ≤ s := by
    have : 3 * 3 ≤ 8 * j + 1 := by omega
    exact Nat.le_sqrt.mpr this
  set c := (s - 1) / 2
  have hc_ge1 : 1 ≤ c := by omega
  have h2c : 2 * c + 1 ≤ s ∧ s ≤ 2 * c + 2 := by omega
  refine ⟨hc_ge1, ?_, ?_⟩
  · have hmul : (2 * c + 1) * (2 * c + 1) ≤ s * s := Nat.mul_le_mul h2c.1 h2c.1
    nlinarith only [hmul, hs1]
  · have hmul : (s + 1) * (s + 1) ≤ (2 * c + 3) * (2 * c + 3) :=
      Nat.mul_le_mul (by omega) (by omega)
    nlinarith only [hmul, hs2]

private lemma srsRowLen_ge_iff {j k : ℕ} (hj : 1 ≤ j) (hk : 1 ≤ k) :
    k ≤ srsRowLen j ↔ k * (k + 1) ≤ 2 * j := by
  have hspec := srsRowLen_spec hj
  constructor
  · intro hle
    exact le_trans (Nat.mul_le_mul hle (Nat.add_le_add_right hle 1)) hspec.2.1
  · intro hmul
    by_contra hlt
    have hge : srsRowLen j + 1 ≤ k := by omega
    have : (srsRowLen j + 1) * (srsRowLen j + 2) ≤ k * (k + 1) :=
      Nat.mul_le_mul hge (by omega)
    omega

/-- Key identity: for `n >= 2` and `1 <= k <= srsRowLen n`,
`srsLegTail n k - srsLegTail (n - 1) k = a237048 n k`. -/
private lemma srsLegTail_step {n k : ℕ} (hn : 2 ≤ n) (hk1 : 1 ≤ k) (hkc : k ≤ srsRowLen n) :
    ((srsLegTail n k : ℤ) - (srsLegTail (n - 1) k : ℤ)) = a237048 n k := by
  have hspec := srsRowLen_spec (by omega : 1 ≤ n)
  have hmul : k * (k + 1) ≤ 2 * n :=
    le_trans (Nat.mul_le_mul hkc (Nat.add_le_add_right hkc 1)) hspec.2.1
  set N := 2 * n - k * (k + 1)
  have hN_even : N % 2 = 0 := by
    have hkp : (k * (k + 1)) % 2 = 0 := by
      rcases Nat.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
      · have : (t + t) * (t + t + 1) = 2 * (t * (2 * t + 1)) := by ring
        rw [this]; omega
      · have : (2 * t + 1) * (2 * t + 1 + 1) = 2 * ((2 * t + 1) * (t + 1)) := by ring
        rw [this]; omega
    omega
  have hT_n : srsLegTail n k = (N + 2 * k + 1) / (2 * k) := by
    unfold srsLegTail
    rw [if_pos ⟨hk1, hmul⟩]
    congr 1; omega
  have hT_nm1 : srsLegTail (n - 1) k = (N + 2 * k - 1) / (2 * k) := by
    unfold srsLegTail
    by_cases hmul1 : k * (k + 1) ≤ 2 * (n - 1)
    · rw [if_pos ⟨hk1, hmul1⟩]
      congr 1; omega
    · rw [if_neg (by omega)]
      have hN0 : N = 0 := by omega
      rw [hN0, zero_add, Nat.div_eq_of_lt (by omega : 2 * k - 1 < 2 * k)]
  have hdiff_nat : (N + 2 * k + 1) / (2 * k) =
      (N + 2 * k - 1) / (2 * k) + (if (2 * k) ∣ N then 1 else 0) := by
    have hk2 : 0 < 2 * k := by omega
    have hdivmod : N = (2 * k) * (N / (2 * k)) + N % (2 * k) := (Nat.div_add_mod N (2 * k)).symm
    set q := N / (2 * k)
    set r := N % (2 * k)
    have hr_lt : r < 2 * k := Nat.mod_lt N hk2
    have hr_even : r % 2 = 0 := by
      have h2kq : (2 * k * q) % 2 = 0 := by rw [mul_assoc]; omega
      omega
    have h1 : (N + 2 * k + 1) / (2 * k) = q + 1 := by
      have heq : N + 2 * k + 1 = (r + 1) + (2 * k) * (q + 1) := by linarith only [hdivmod]
      rw [heq, Nat.add_mul_div_left _ _ hk2, Nat.div_eq_of_lt (by omega : r + 1 < 2 * k), zero_add]
    by_cases hr0 : r = 0
    · have hdvd : (2 * k) ∣ N := ⟨q, by omega⟩
      have h2 : (N + 2 * k - 1) / (2 * k) = q := by
        have heq : N + 2 * k - 1 = (2 * k - 1) + (2 * k) * q := by omega
        rw [heq, Nat.add_mul_div_left _ _ hk2, Nat.div_eq_of_lt (by omega : 2 * k - 1 < 2 * k), zero_add]
      rw [if_pos hdvd, h1, h2]
    · have hndvd : ¬ (2 * k) ∣ N := by
        intro hdvd; have : N % (2 * k) = 0 := Nat.mod_eq_zero_of_dvd hdvd; omega
      have h2 : (N + 2 * k - 1) / (2 * k) = q + 1 := by
        have hN2k : N + 2 * k = r + (2 * k) * (q + 1) := by linarith only [hdivmod]
        have heq : N + 2 * k - 1 = (r - 1) + (2 * k) * (q + 1) := by omega
        rw [heq, Nat.add_mul_div_left _ _ hk2, Nat.div_eq_of_lt (by omega : r - 1 < 2 * k), zero_add]
      rw [if_neg hndvd, h1, h2, add_zero]
  have hdvd_iff : (2 * k) ∣ N ↔
      (k % 2 = 1 ∧ k ∣ n) ∨ (k % 2 = 0 ∧ k ∣ (n - k / 2)) := by
    by_cases hodd : k % 2 = 1
    · rcases Nat.odd_iff.mpr hodd with ⟨u, rfl⟩
      have hkp : (2 * u + 1) * (2 * u + 1 + 1) = 2 * (2 * u + 1) * (u + 1) := by ring
      constructor
      · rintro ⟨t, ht⟩
        left; refine ⟨by omega, ?_⟩
        have hNadd : N + (2 * u + 1) * (2 * u + 1 + 1) = 2 * n := by omega
        have h2n : 2 * n = 2 * ((2 * u + 1) * (t + (u + 1))) := by linarith only [hNadd, ht, hkp]
        exact ⟨t + (u + 1), by omega⟩
      · rintro (⟨_, ⟨m, hm⟩⟩ | ⟨h0, _⟩)
        · have hmul_m : (2 * u + 1) * (2 * u + 2) ≤ (2 * u + 1) * (2 * m) := by linarith only [hmul, hm]
          have hle2 : 2 * u + 2 ≤ 2 * m := Nat.le_of_mul_le_mul_left hmul_m (by omega)
          have hle : u + 1 ≤ m := by omega
          have hNadd : N + 2 * (2 * u + 1) * (u + 1) = 2 * (2 * u + 1) * m := by
            have h1 : N + (2 * u + 1) * (2 * u + 1 + 1) = 2 * n := by omega
            linarith only [h1, hm, hkp]
          refine ⟨m - (u + 1), ?_⟩
          zify [hle] at hNadd ⊢; linarith only [hNadd]
        · omega
    · have hev : k % 2 = 0 := by omega
      rcases Nat.even_iff.mpr hev with ⟨u, rfl⟩
      have hu1 : 1 ≤ u := by omega
      have hdiv2 : (u + u) / 2 = u := by omega
      have hnu : u ≤ n := by nlinarith only [hmul, hu1]
      have hkp : (u + u) * (u + u + 1) = 2 * (u + u) * u + 2 * u := by ring
      have hNadd : N + 2 * (u + u) * u + 2 * u = 2 * n := by
        have : N + (u + u) * (u + u + 1) = 2 * n := by omega
        linarith only [this, hkp]
      constructor
      · rintro ⟨t, ht⟩
        right; refine ⟨by omega, ?_⟩
        rw [hdiv2]
        have h2sub : 2 * (n - u) = 2 * ((u + u) * (t + u)) := by
          zify [hnu] at hNadd ht ⊢; linarith only [hNadd, ht]
        exact ⟨t + u, by omega⟩
      · rintro (⟨h1, _⟩ | ⟨_, ⟨m, hm⟩⟩)
        · omega
        · rw [hdiv2] at hm
          have h2n : 2 * n = 2 * ((u + u) * m) + 2 * u := by
            zify [hnu] at hm ⊢; linarith only [hm]
          have hmul_m : (u + u) * u ≤ (u + u) * m := by nlinarith only [hNadd, h2n]
          have hle : u ≤ m := Nat.le_of_mul_le_mul_left hmul_m (by omega)
          refine ⟨m - u, ?_⟩
          zify [hle] at hNadd h2n ⊢; linarith only [hNadd, h2n]
  rw [hT_n, hT_nm1, hdiff_nat]
  unfold a237048
  by_cases hdvd : (2 * k) ∣ N
  · rw [if_pos hdvd]
    rcases hdvd_iff.mp hdvd with ⟨hodd, hk⟩ | ⟨hev, h2k⟩
    · rw [if_pos hodd, if_pos hk]; push_cast; ring
    · rw [if_neg (by omega), if_pos h2k]; push_cast; ring
  · rw [if_neg hdvd, add_zero, sub_self]
    by_cases hodd : k % 2 = 1
    · rw [if_pos hodd]
      have hnk : ¬ k ∣ n := fun h => hdvd (hdvd_iff.mpr (Or.inl ⟨hodd, h⟩))
      rw [if_neg hnk]
    · rw [if_neg hodd]
      have hn2 : ¬ k ∣ (n - k / 2) := fun h => hdvd (hdvd_iff.mpr (Or.inr ⟨by omega, h⟩))
      rw [if_neg hn2]

private lemma srsLegTail_anti {n k : ℕ} (hk1 : 1 ≤ k) :
    srsLegTail n (k + 1) ≤ srsLegTail n k := by
  unfold srsLegTail
  by_cases h2 : (k + 1) * (k + 1 + 1) ≤ 2 * n
  · have h1 : k * (k + 1) ≤ 2 * n := by nlinarith only [h2, hk1]
    rw [if_pos ⟨by omega, h2⟩, if_pos ⟨hk1, h1⟩]
    have hnum_le : 2 * (n + 1) - (k + 1) * (k + 1 + 1) + 2 * (k + 1) - 1 ≤
        2 * (n + 1) - k * (k + 1) + 2 * k - 1 := by
      have : k * (k + 1) + 2 * (k + 1) = (k + 1) * (k + 1 + 1) := by ring
      omega
    exact le_trans (Nat.div_le_div_right hnum_le) (Nat.div_le_div_left (by omega) (by omega))
  · rw [if_neg (by omega)]; exact Nat.zero_le _

/-- Formula for `a237591 n k - a237591 (n - 1) k` when `k + 1 <= srsRowLen n`. -/
private lemma a364639_entry {n k : ℕ} (hn : 2 ≤ n) (hk1 : 1 ≤ k) (hkc : k + 1 ≤ srsRowLen n) :
    a237591 n k - a237591 (n - 1) k = a237048 n k - a237048 n (k + 1) := by
  have hspec := srsRowLen_spec (by omega : 1 ≤ n)
  have hkc_nm1 : k ≤ srsRowLen (n - 1) := by
    rw [srsRowLen_ge_iff (by omega) hk1]
    have hmul : (k + 1) * (k + 2) ≤ 2 * n :=
      le_trans (Nat.mul_le_mul hkc (Nat.add_le_add_right hkc 1)) hspec.2.1
    have h1 : k * (k + 1) + 2 * (k + 1) = (k + 1) * (k + 2) := by ring
    omega
  unfold a237591
  rw [if_pos ⟨hk1, by omega⟩, if_pos ⟨hk1, hkc_nm1⟩,
    Nat.cast_sub (srsLegTail_anti hk1), Nat.cast_sub (srsLegTail_anti hk1)]
  have h1 := srsLegTail_step hn hk1 (by omega)
  have h2 := srsLegTail_step hn (by omega : 1 ≤ k + 1) hkc
  linarith only [h1, h2]

/-- For `n >= 2` with `srsRowLen n = 5` (i.e. `15 <= n <= 20`), the 5th entry of `a364639Row n`
is nonnegative. -/
private lemma a364639_fifth_nonneg_of_rowLen_five {n : ℕ} (hn : 2 ≤ n) (hc5 : srsRowLen n = 5) :
    0 ≤ a237591 n 5 - a237591 (n - 1) 5 := by
  have hspec := srsRowLen_spec (by omega : 1 ≤ n)
  rw [hc5] at hspec
  have hT6_n : srsLegTail n 6 = 0 := by unfold srsLegTail; rw [if_neg (by omega)]
  have hT6_nm1 : srsLegTail (n - 1) 6 = 0 := by unfold srsLegTail; rw [if_neg (by omega)]
  have hstep := srsLegTail_step hn (by omega : 1 ≤ 5) (by rw [hc5])
  have ha5_nn : (0 : ℤ) ≤ a237048 n 5 := by unfold a237048; split_ifs <;> omega
  unfold a237591
  rw [if_pos ⟨by omega, by rw [hc5]⟩, hT6_n, Nat.sub_zero]
  by_cases h5m : 5 ≤ srsRowLen (n - 1)
  · rw [if_pos ⟨by omega, h5m⟩, hT6_nm1, Nat.sub_zero]
    linarith only [hstep, ha5_nn]
  · rw [if_neg (by omega)]; omega

theorem main_proof :
    ∀ n : ℕ, 1 ≤ n →
      (isA364414 n ↔ (9 < n ∧ (n % 30 = 3 ∨ n % 30 = 9 ∨ n % 30 = 21 ∨ n % 30 = 27))) ∧
      (isA364414 n ↔ (9 < n ∧ n % 6 = 3 ∧ n % 10 ≠ 5)) ∧
      (isA364414 n →
        6 ≤ srsRowLen n ∧
        srsLegWidth n 1 = 1 ∧ srsLegWidth n 2 = 0 ∧ srsLegWidth n 3 = 1 ∧
        srsLegWidth n 4 = 1 ∧ srsLegWidth n 5 = 1 ∧ srsLegWidth n 6 = 0) := by
  intro n hn
  have hmod_equiv : (9 < n ∧ (n % 30 = 3 ∨ n % 30 = 9 ∨ n % 30 = 21 ∨ n % 30 = 27)) ↔
      (9 < n ∧ n % 6 = 3 ∧ n % 10 ≠ 5) := by omega
  have ha_of_mod : (9 < n ∧ (n % 30 = 3 ∨ n % 30 = 9 ∨ n % 30 = 21 ∨ n % 30 = 27)) →
      a237048 n 1 = 1 ∧ a237048 n 2 = 1 ∧ a237048 n 3 = 1 ∧
      a237048 n 4 = 0 ∧ a237048 n 5 = 0 ∧ a237048 n 6 = 1 := by
    rintro ⟨hn9, hmod⟩
    refine ⟨by simp [a237048], ?_, ?_, ?_, ?_, ?_⟩
    · unfold a237048; simp only [show (2 : ℕ) % 2 ≠ 1 by decide, ↓reduceIte, show (2 : ℕ) / 2 = 1 by decide]
      rw [if_pos (by omega : 2 ∣ n - 1)]
    · unfold a237048; simp only [show (3 : ℕ) % 2 = 1 by decide, ↓reduceIte]
      rw [if_pos (by omega : 3 ∣ n)]
    · unfold a237048; simp only [show (4 : ℕ) % 2 ≠ 1 by decide, ↓reduceIte, show (4 : ℕ) / 2 = 2 by decide]
      rw [if_neg (by omega : ¬ 4 ∣ n - 2)]
    · unfold a237048; simp only [show (5 : ℕ) % 2 = 1 by decide, ↓reduceIte]
      rw [if_neg (by omega : ¬ 5 ∣ n)]
    · unfold a237048; simp only [show (6 : ℕ) % 2 ≠ 1 by decide, ↓reduceIte, show (6 : ℕ) / 2 = 3 by decide]
      rw [if_pos (by omega : 6 ∣ n - 3)]
  have hmain1 : isA364414 n ↔ (9 < n ∧ (n % 30 = 3 ∨ n % 30 = 9 ∨ n % 30 = 21 ∨ n % 30 = 27)) := by
    unfold isA364414
    constructor
    · rintro ⟨hn2, htake⟩
      have hlen_ge5 : 5 ≤ srsRowLen n := by
        have hlen := congrArg List.length htake
        simp only [a364639Row, List.length_take, List.length_map, List.length_range, List.length_cons,
          List.length_nil] at hlen
        omega
      have hlen_ge6 : 6 ≤ srsRowLen n := by
        by_contra hlt
        have hc5 : srsRowLen n = 5 := by omega
        have h5 : a237591 n 5 - a237591 (n - 1) 5 = -1 := by
          have hget := congrArg (fun l => l.getD 4 0) htake
          simp only [a364639Row, List.getD_eq_getElem?_getD] at hget
          rw [List.getElem?_take_of_lt (by omega), List.getElem?_map, List.getElem?_range (by omega)] at hget
          simpa using hget
        have hnn := a364639_fifth_nonneg_of_rowLen_five hn2 hc5
        omega
      have hn_ge21 : 21 ≤ n := by
        have := (srsRowLen_ge_iff (by omega) (by omega : 1 ≤ 6)).mp hlen_ge6
        omega
      have hentry : ∀ i < 5, a237591 n (i + 1) - a237591 (n - 1) (i + 1) = ([0, 0, 1, 0, -1] : List ℤ).getD i 0 := by
        intro i hi
        have hget := congrArg (fun l => l.getD i 0) htake
        simp only [a364639Row, List.getD_eq_getElem?_getD] at hget
        rw [List.getElem?_take_of_lt hi, List.getElem?_map, List.getElem?_range (by omega)] at hget
        simpa [List.getD_eq_getElem?_getD] using hget
      have e1 : a237048 n 1 - a237048 n 2 = 0 := by
        rw [← a364639_entry hn2 (by omega) (by omega)]; simpa using hentry 0 (by omega)
      have e2 : a237048 n 2 - a237048 n 3 = 0 := by
        rw [← a364639_entry hn2 (by omega) (by omega)]; simpa using hentry 1 (by omega)
      have e3 : a237048 n 3 - a237048 n 4 = 1 := by
        rw [← a364639_entry hn2 (by omega) (by omega)]; simpa using hentry 2 (by omega)
      have e4 : a237048 n 4 - a237048 n 5 = 0 := by
        rw [← a364639_entry hn2 (by omega) (by omega)]; simpa using hentry 3 (by omega)
      have ha1 : a237048 n 1 = 1 := by simp [a237048]
      have ha2 : a237048 n 2 = 1 := by omega
      have ha3 : a237048 n 3 = 1 := by omega
      have ha4 : a237048 n 4 = 0 := by omega
      have ha5 : a237048 n 5 = 0 := by omega
      have hodd : (n - 1) % 2 = 0 := by
        unfold a237048 at ha2; simp at ha2; exact ha2
      have h3 : 3 ∣ n := by
        unfold a237048 at ha3; simp at ha3; exact ha3
      have h5 : ¬ 5 ∣ n := by
        unfold a237048 at ha5; simp at ha5; exact ha5
      refine ⟨by omega, ?_⟩
      omega
    · intro hcond
      have ⟨hn9, hmod⟩ := hcond
      have hn21 : 21 ≤ n := by omega
      have hc6 : 6 ≤ srsRowLen n := (srsRowLen_ge_iff (by omega) (by omega : 1 ≤ 6)).mpr (by omega)
      obtain ⟨ha1, ha2, ha3, ha4, ha5, ha6⟩ := ha_of_mod hcond
      refine ⟨by omega, ?_⟩
      apply List.ext_getElem
      · simp [a364639Row]; omega
      · intro i hi1 hi2
        have hi5 : i < 5 := by simpa using hi2
        simp only [a364639Row, List.getElem_take, List.getElem_map, List.getElem_range]
        rw [a364639_entry (by omega) (by omega) (by omega)]
        interval_cases i <;> simp [ha1, ha2, ha3, ha4, ha5, ha6]
  refine ⟨hmain1, hmain1.trans hmod_equiv, ?_⟩
  intro hA
  have hcond := hmain1.mp hA
  have ⟨hn9, hmod⟩ := hcond
  have hn21 : 21 ≤ n := by omega
  have hc6 : 6 ≤ srsRowLen n := (srsRowLen_ge_iff (by omega) (by omega : 1 ≤ 6)).mpr (by omega)
  obtain ⟨ha1, ha2, ha3, ha4, ha5, ha6⟩ := ha_of_mod hcond
  have hstep : ∀ k, srsLegWidth n (k + 1) = srsLegWidth n k +
      (if (k + 1) % 2 = 1 then a237048 n (k + 1) else -a237048 n (k + 1)) := by
    intro k; unfold srsLegWidth
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]; ring
  have hw0 : srsLegWidth n 0 = 0 := by simp [srsLegWidth]
  have hw1 : srsLegWidth n 1 = 1 := by rw [hstep 0, hw0, if_pos (by decide), ha1]; ring
  have hw2 : srsLegWidth n 2 = 0 := by rw [hstep 1, hw1, if_neg (by decide), ha2]; ring
  have hw3 : srsLegWidth n 3 = 1 := by rw [hstep 2, hw2, if_pos (by decide), ha3]; ring
  have hw4 : srsLegWidth n 4 = 1 := by rw [hstep 3, hw3, if_neg (by decide), ha4]; ring
  have hw5 : srsLegWidth n 5 = 1 := by rw [hstep 4, hw4, if_pos (by decide), ha5]; ring
  have hw6 : srsLegWidth n 6 = 0 := by rw [hstep 5, hw5, if_neg (by decide), ha6]; ring
  exact ⟨hc6, hw1, hw2, hw3, hw4, hw5, hw6⟩

end OMA.A364414Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a364414.main :=
  OMA.A364414Proof.main_proof
