import OMAReductions.R_oeis_a092940_R1
-- For 1 <= n <= 100: a(n) = prime(n) exactly when n = 1 or n = 2.
--
-- For n >= 3 the kernel checks a second Goldbach decomposition 2 * p_n = p + q with
-- p > p_n, so the largest such prime exceeds p_n. The n-th prime is pinned down by an
-- exact prime count (`cntP_spec`) with a gcd-against-factorial primality test (`isP_iff`).

namespace A092940Fin
open OMA.S_oeis_a092940

def force {α : Sort u} (n : ℕ) (k : ℕ → α) : α :=
  Nat.rec (motive := fun _ => α) (k 0) (fun m _ => k (m+1)) n

theorem force_eq {α : Sort u} (n : ℕ) (k : ℕ → α) : force n k = k n := by
  cases n <;> rfl

def fct : ℕ → ℕ
  | 0 => 1
  | n+1 => (n+1) * fct n

theorem dvd_fct : ∀ (m q : ℕ), 0 < q → q ≤ m → q ∣ fct m
  | 0, q, h0, h => by omega
  | m+1, q, h0, h => by
    rcases Nat.lt_or_ge q (m+1) with h1 | h1
    · exact Dvd.dvd.mul_left (dvd_fct m q h0 (by omega)) _
    · have : q = m+1 := by omega
      subst this
      exact Dvd.intro _ rfl

theorem le_of_prime_dvd_fct : ∀ (m q : ℕ), q.Prime → q ∣ fct m → q ≤ m
  | 0, q, hq, h => by
    have := Nat.le_of_dvd Nat.one_pos h
    have := hq.two_le
    omega
  | m+1, q, hq, h => by
    rcases (Nat.Prime.dvd_mul hq).mp h with h1 | h1
    · exact Nat.le_of_dvd (Nat.succ_pos m) h1
    · exact (le_of_prime_dvd_fct m q hq h1).trans (Nat.le_succ m)

theorem prime_of_gcd (p B : ℕ) (h1 : 1 < p) (h2 : p < B*B) (h3 : Nat.gcd p (fct (B-1)) = 1) :
    p.Prime := by
  by_contra hnp
  have hq : (p.minFac).Prime := Nat.minFac_prime (by omega)
  have hsq : p.minFac * p.minFac ≤ p := by
    have := Nat.minFac_sq_le_self (by omega : 0 < p) hnp
    nlinarith [this]
  have hlt : p.minFac < B := by
    by_contra hge
    have : B * B ≤ p.minFac * p.minFac := Nat.mul_le_mul (by omega) (by omega)
    omega
  have hd : p.minFac ∣ Nat.gcd p (fct (B-1)) :=
    Nat.dvd_gcd (Nat.minFac_dvd p) (dvd_fct _ _ hq.pos (by omega))
  rw [h3] at hd
  exact hq.one_lt.ne' (Nat.dvd_one.mp hd)

theorem blt_iff (a b : ℕ) : Nat.blt a b = true ↔ a < b := by
  rw [Nat.blt_eq]

theorem beq_iff (a b : ℕ) : Nat.beq a b = true ↔ a = b :=
  ⟨Nat.eq_of_beq_eq_true, fun h => by subst h; exact Nat.beq_refl a⟩

def g (k j : ℕ) : Bool := Nat.beq (Nat.gcd k (fct j)) 1

theorem tier (k B : ℕ) (h1 : 1 < k) (hB : B ≤ k) (h : k < B*B) :
    g k (B-1) = true ↔ k.Prime := by
  unfold g
  rw [beq_iff]
  constructor
  · exact prime_of_gcd k B h1 h
  · intro hk
    apply (Nat.Prime.coprime_iff_not_dvd hk).mpr
    intro hd
    have := le_of_prime_dvd_fct _ _ hk hd
    omega

def isP (k : ℕ) : Bool :=
  bif Nat.blt k 3 then Nat.beq k 2
  else bif Nat.blt k 9 then g k 2
  else bif Nat.blt k 81 then g k 8
  else bif Nat.blt k 5041 then g k 70
  else g k 5040

theorem blt_false {a b : ℕ} (h : ¬ a < b) : Nat.blt a b = false := by
  cases e : Nat.blt a b with
  | false => rfl
  | true => exact absurd ((blt_iff a b).mp e) h

theorem isP_iff (k : ℕ) (hk : k < 25000000) : isP k = true ↔ k.Prime := by
  unfold isP
  by_cases h3 : k < 3
  · rw [(blt_iff _ _).mpr h3, cond_true, beq_iff]
    constructor
    · rintro rfl; exact Nat.prime_two
    · intro hp; have := hp.two_le; omega
  rw [blt_false h3, cond_false]
  by_cases h9 : k < 9
  · rw [(blt_iff _ _).mpr h9, cond_true]
    exact tier k 3 (by omega) (by omega) (by omega)
  rw [blt_false h9, cond_false]
  by_cases h81 : k < 81
  · rw [(blt_iff _ _).mpr h81, cond_true]
    exact tier k 9 (by omega) (by omega) (by omega)
  rw [blt_false h81, cond_false]
  by_cases h5041 : k < 5041
  · rw [(blt_iff _ _).mpr h5041, cond_true]
    exact tier k 71 (by omega) (by omega) (by omega)
  rw [blt_false h5041, cond_false]
  exact tier k 5041 (by omega) (by omega) (by omega)

def cntP : ℕ → ℕ → ℕ → ℕ
  | 0, _, acc => acc
  | f+1, k, acc =>
    force (bif isP k then acc+1 else acc) fun c => force (k+1) fun k' => cntP f k' c

theorem cntP_spec : ∀ (f k acc : ℕ), k + f ≤ 25000000 → acc = Nat.count Nat.Prime k →
    cntP f k acc = Nat.count Nat.Prime (k+f)
  | 0, k, acc, _, h => h
  | f+1, k, acc, hb, h => by
    simp only [cntP, force_eq]
    have e : k + (f+1) = k + 1 + f := by omega
    rw [e]
    apply cntP_spec f (k+1) _ (by omega)
    rw [Nat.count_succ, ← h]
    by_cases hp : k.Prime
    · rw [(isP_iff k (by omega)).mpr hp, cond_true, if_pos hp]
    · have : isP k = false := by
        cases e2 : isP k with
        | false => rfl
        | true => exact absurd ((isP_iff k (by omega)).mp e2) hp
      rw [this, cond_false, if_neg hp, Nat.add_zero]


theorem prime_val (n P : ℕ) (hP : P.Prime) (hc : Nat.count Nat.Prime P = n - 1) : prime n = P := by
  unfold prime
  rw [← hc]
  exact Nat.nth_count hP

def okn (n P p : ℕ) : Bool :=
  Nat.blt (2*P) 25000000 && (isP P && (Nat.beq (cntP P 0 0) (n-1) && (isP p && (isP (2*P-p) &&
    (Nat.blt P p && Nat.blt p (2*P))))))

theorem ne_of_okn {n P p : ℕ} (h : okn n P p = true) : a n ≠ prime n := by
  unfold okn at h
  simp only [Bool.and_eq_true, blt_iff, beq_iff] at h
  obtain ⟨hb, hP, hc, hp, hq, h1, h2⟩ := h
  have hP' : P.Prime := (isP_iff P (by omega)).mp hP
  have hcnt : Nat.count Nat.Prime P = n - 1 := by
    rw [← hc]
    have := cntP_spec P 0 0 (by omega) (by simp)
    rw [Nat.zero_add] at this
    exact this.symm
  have hpv : prime n = P := prime_val n P hP' hcnt
  have hp' : p.Prime := (isP_iff p (by omega)).mp hp
  have hq' : (2*P-p).Prime := (isP_iff _ (by omega)).mp hq
  have hle : p ≤ a n := by
    unfold a
    rw [hpv]
    exact Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h2, hp', hq'⟩)
  rw [hpv]
  omega

theorem a_le (n P : ℕ) (hpv : prime n = P) (h : ∀ p, p < 2*P → p.Prime → (2*P-p).Prime → p ≤ P)
    (hP : P.Prime) (hP0 : 0 < P) (hPP : (2*P-P).Prime) : a n = prime n := by
  rw [hpv]
  unfold a
  rw [hpv]
  apply le_antisymm
  · apply Finset.sup_le
    intro p hp
    rw [Finset.mem_filter, Finset.mem_range] at hp
    exact h p hp.1 hp.2.1 hp.2.2
  · exact Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hP, hPP⟩)

theorem a1 : a 1 = prime 1 := by
  have hpv : prime 1 = 2 := prime_val 1 2 Nat.prime_two (by decide)
  refine a_le 1 2 hpv ?_ Nat.prime_two (by norm_num) (by norm_num)
  intro p hp hpp hq
  interval_cases p <;> first | omega | (exfalso; revert hq; decide) | (exfalso; revert hpp; decide)

theorem a2 : a 2 = prime 2 := by
  have hpv : prime 2 = 3 := prime_val 2 3 Nat.prime_three (by decide)
  refine a_le 2 3 hpv ?_ Nat.prime_three (by norm_num) (by norm_num)
  intro p hp hpp hq
  interval_cases p <;> first | omega | (exfalso; revert hq; decide) | (exfalso; revert hpp; decide)

theorem k3 : okn 3 5 7 = true := by decide +kernel
theorem k4 : okn 4 7 11 = true := by decide +kernel
theorem k5 : okn 5 11 19 = true := by decide +kernel
theorem k6 : okn 6 13 23 = true := by decide +kernel
theorem k7 : okn 7 17 31 = true := by decide +kernel
theorem k8 : okn 8 19 31 = true := by decide +kernel
theorem k9 : okn 9 23 43 = true := by decide +kernel
theorem k10 : okn 10 29 53 = true := by decide +kernel
theorem k11 : okn 11 31 59 = true := by decide +kernel
theorem k12 : okn 12 37 71 = true := by decide +kernel
theorem k13 : okn 13 41 79 = true := by decide +kernel
theorem k14 : okn 14 43 83 = true := by decide +kernel
theorem k15 : okn 15 47 89 = true := by decide +kernel
theorem k16 : okn 16 53 103 = true := by decide +kernel
theorem k17 : okn 17 59 113 = true := by decide +kernel
theorem k18 : okn 18 61 109 = true := by decide +kernel
theorem k19 : okn 19 67 131 = true := by decide +kernel
theorem k20 : okn 20 71 139 = true := by decide +kernel
theorem k21 : okn 21 73 139 = true := by decide +kernel
theorem k22 : okn 22 79 151 = true := by decide +kernel
theorem k23 : okn 23 83 163 = true := by decide +kernel
theorem k24 : okn 24 89 173 = true := by decide +kernel
theorem k25 : okn 25 97 191 = true := by decide +kernel
theorem k26 : okn 26 101 199 = true := by decide +kernel
theorem k27 : okn 27 103 199 = true := by decide +kernel
theorem k28 : okn 28 107 211 = true := by decide +kernel
theorem k29 : okn 29 109 211 = true := by decide +kernel
theorem k30 : okn 30 113 223 = true := by decide +kernel
theorem k31 : okn 31 127 251 = true := by decide +kernel
theorem k32 : okn 32 131 257 = true := by decide +kernel
theorem k33 : okn 33 137 271 = true := by decide +kernel
theorem k34 : okn 34 139 271 = true := by decide +kernel
theorem k35 : okn 35 149 293 = true := by decide +kernel
theorem k36 : okn 36 151 283 = true := by decide +kernel
theorem k37 : okn 37 157 311 = true := by decide +kernel
theorem k38 : okn 38 163 313 = true := by decide +kernel
theorem k39 : okn 39 167 331 = true := by decide +kernel
theorem k40 : okn 40 173 317 = true := by decide +kernel
theorem k41 : okn 41 179 353 = true := by decide +kernel
theorem k42 : okn 42 181 359 = true := by decide +kernel
theorem k43 : okn 43 191 379 = true := by decide +kernel
theorem k44 : okn 44 193 383 = true := by decide +kernel
theorem k45 : okn 45 197 389 = true := by decide +kernel
theorem k46 : okn 46 199 379 = true := by decide +kernel
theorem k47 : okn 47 211 419 = true := by decide +kernel
theorem k48 : okn 48 223 443 = true := by decide +kernel
theorem k49 : okn 49 227 449 = true := by decide +kernel
theorem k50 : okn 50 229 439 = true := by decide +kernel
theorem k51 : okn 51 233 463 = true := by decide +kernel
theorem k52 : okn 52 239 467 = true := by decide +kernel
theorem k53 : okn 53 241 479 = true := by decide +kernel
theorem k54 : okn 54 251 499 = true := by decide +kernel
theorem k55 : okn 55 257 509 = true := by decide +kernel
theorem k56 : okn 56 263 523 = true := by decide +kernel
theorem k57 : okn 57 269 521 = true := by decide +kernel
theorem k58 : okn 58 271 523 = true := by decide +kernel
theorem k59 : okn 59 277 547 = true := by decide +kernel
theorem k60 : okn 60 281 557 = true := by decide +kernel
theorem k61 : okn 61 283 563 = true := by decide +kernel
theorem k62 : okn 62 293 569 = true := by decide +kernel
theorem k63 : okn 63 307 607 = true := by decide +kernel
theorem k64 : okn 64 311 619 = true := by decide +kernel
theorem k65 : okn 65 313 619 = true := by decide +kernel
theorem k66 : okn 66 317 631 = true := by decide +kernel
theorem k67 : okn 67 331 659 = true := by decide +kernel
theorem k68 : okn 68 337 661 = true := by decide +kernel
theorem k69 : okn 69 347 691 = true := by decide +kernel
theorem k70 : okn 70 349 691 = true := by decide +kernel
theorem k71 : okn 71 353 701 = true := by decide +kernel
theorem k72 : okn 72 359 701 = true := by decide +kernel
theorem k73 : okn 73 367 727 = true := by decide +kernel
theorem k74 : okn 74 373 743 = true := by decide +kernel
theorem k75 : okn 75 379 751 = true := by decide +kernel
theorem k76 : okn 76 383 761 = true := by decide +kernel
theorem k77 : okn 77 389 773 = true := by decide +kernel
theorem k78 : okn 78 397 787 = true := by decide +kernel
theorem k79 : okn 79 401 797 = true := by decide +kernel
theorem k80 : okn 80 409 811 = true := by decide +kernel
theorem k81 : okn 81 419 827 = true := by decide +kernel
theorem k82 : okn 82 421 839 = true := by decide +kernel
theorem k83 : okn 83 431 859 = true := by decide +kernel
theorem k84 : okn 84 433 863 = true := by decide +kernel
theorem k85 : okn 85 439 859 = true := by decide +kernel
theorem k86 : okn 86 443 883 = true := by decide +kernel
theorem k87 : okn 87 449 887 = true := by decide +kernel
theorem k88 : okn 88 457 911 = true := by decide +kernel
theorem k89 : okn 89 461 919 = true := by decide +kernel
theorem k90 : okn 90 463 919 = true := by decide +kernel
theorem k91 : okn 91 467 929 = true := by decide +kernel
theorem k92 : okn 92 479 953 = true := by decide +kernel
theorem k93 : okn 93 487 971 = true := by decide +kernel
theorem k94 : okn 94 491 977 = true := by decide +kernel
theorem k95 : okn 95 499 991 = true := by decide +kernel
theorem k96 : okn 96 503 983 = true := by decide +kernel
theorem k97 : okn 97 509 1013 = true := by decide +kernel
theorem k98 : okn 98 521 1039 = true := by decide +kernel
theorem k99 : okn 99 523 1039 = true := by decide +kernel
theorem k100 : okn 100 541 1069 = true := by decide +kernel

end A092940Fin

open A092940Fin in
theorem OMA.solution : OMA.R_oeis_a092940_R1.H1 := by
  intro n h1 h100
  interval_cases n
  · exact ⟨fun _ => Or.inl rfl, fun _ => a1⟩
  · exact ⟨fun _ => Or.inr rfl, fun _ => a2⟩
  · exact ⟨fun h => absurd h (ne_of_okn k3), fun h => by omega⟩
  · exact ⟨fun h => absurd h (ne_of_okn k4), fun h => by omega⟩
  · exact ⟨fun h => absurd h (ne_of_okn k5), fun h => by omega⟩
  · exact ⟨fun h => absurd h (ne_of_okn k6), fun h => by omega⟩
  · exact ⟨fun h => absurd h (ne_of_okn k7), fun h => by omega⟩
  · exact ⟨fun h => absurd h (ne_of_okn k8), fun h => by omega⟩
  · exact ⟨fun h => absurd h (ne_of_okn k9), fun h => by omega⟩
  · exact ⟨fun h => absurd h (ne_of_okn k10), fun h => by omega⟩
  · exact ⟨fun h => absurd h (ne_of_okn k11), fun h => by omega⟩
  · exact ⟨fun h => absurd h (ne_of_okn k12), fun h => by omega⟩
  · exact ⟨fun h => absurd h (ne_of_okn k13), fun h => by omega⟩
  · exact ⟨fun h => absurd h (ne_of_okn k14), fun h => by omega⟩
  · exact ⟨fun h => absurd h (ne_of_okn k15), fun h => by omega⟩
  · exact ⟨fun h => absurd h (ne_of_okn k16), fun h => by omega⟩
  · exact ⟨fun h => absurd h (ne_of_okn k17), fun h => by omega⟩
  · exact ⟨fun h => absurd h (ne_of_okn k18), fun h => by omega⟩
  · exact ⟨fun h => absurd h (ne_of_okn k19), fun h => by omega⟩
  · exact ⟨fun h => absurd h (ne_of_okn k20), fun h => by omega⟩
  · exact ⟨fun h => absurd h (ne_of_okn k21), fun h => by omega⟩
  · exact ⟨fun h => absurd h (ne_of_okn k22), fun h => by omega⟩
  · exact ⟨fun h => absurd h (ne_of_okn k23), fun h => by omega⟩
  · exact ⟨fun h => absurd h (ne_of_okn k24), fun h => by omega⟩
  · exact ⟨fun h => absurd h (ne_of_okn k25), fun h => by omega⟩
  · exact ⟨fun h => absurd h (ne_of_okn k26), fun h => by omega⟩
  · exact ⟨fun h => absurd h (ne_of_okn k27), fun h => by omega⟩
  · exact ⟨fun h => absurd h (ne_of_okn k28), fun h => by omega⟩
  · exact ⟨fun h => absurd h (ne_of_okn k29), fun h => by omega⟩
  · exact ⟨fun h => absurd h (ne_of_okn k30), fun h => by omega⟩
  · exact ⟨fun h => absurd h (ne_of_okn k31), fun h => by omega⟩
  · exact ⟨fun h => absurd h (ne_of_okn k32), fun h => by omega⟩
  · exact ⟨fun h => absurd h (ne_of_okn k33), fun h => by omega⟩
  · exact ⟨fun h => absurd h (ne_of_okn k34), fun h => by omega⟩
  · exact ⟨fun h => absurd h (ne_of_okn k35), fun h => by omega⟩
  · exact ⟨fun h => absurd h (ne_of_okn k36), fun h => by omega⟩
  · exact ⟨fun h => absurd h (ne_of_okn k37), fun h => by omega⟩
  · exact ⟨fun h => absurd h (ne_of_okn k38), fun h => by omega⟩
  · exact ⟨fun h => absurd h (ne_of_okn k39), fun h => by omega⟩
  · exact ⟨fun h => absurd h (ne_of_okn k40), fun h => by omega⟩
  · exact ⟨fun h => absurd h (ne_of_okn k41), fun h => by omega⟩
  · exact ⟨fun h => absurd h (ne_of_okn k42), fun h => by omega⟩
  · exact ⟨fun h => absurd h (ne_of_okn k43), fun h => by omega⟩
  · exact ⟨fun h => absurd h (ne_of_okn k44), fun h => by omega⟩
  · exact ⟨fun h => absurd h (ne_of_okn k45), fun h => by omega⟩
  · exact ⟨fun h => absurd h (ne_of_okn k46), fun h => by omega⟩
  · exact ⟨fun h => absurd h (ne_of_okn k47), fun h => by omega⟩
  · exact ⟨fun h => absurd h (ne_of_okn k48), fun h => by omega⟩
  · exact ⟨fun h => absurd h (ne_of_okn k49), fun h => by omega⟩
  · exact ⟨fun h => absurd h (ne_of_okn k50), fun h => by omega⟩
  · exact ⟨fun h => absurd h (ne_of_okn k51), fun h => by omega⟩
  · exact ⟨fun h => absurd h (ne_of_okn k52), fun h => by omega⟩
  · exact ⟨fun h => absurd h (ne_of_okn k53), fun h => by omega⟩
  · exact ⟨fun h => absurd h (ne_of_okn k54), fun h => by omega⟩
  · exact ⟨fun h => absurd h (ne_of_okn k55), fun h => by omega⟩
  · exact ⟨fun h => absurd h (ne_of_okn k56), fun h => by omega⟩
  · exact ⟨fun h => absurd h (ne_of_okn k57), fun h => by omega⟩
  · exact ⟨fun h => absurd h (ne_of_okn k58), fun h => by omega⟩
  · exact ⟨fun h => absurd h (ne_of_okn k59), fun h => by omega⟩
  · exact ⟨fun h => absurd h (ne_of_okn k60), fun h => by omega⟩
  · exact ⟨fun h => absurd h (ne_of_okn k61), fun h => by omega⟩
  · exact ⟨fun h => absurd h (ne_of_okn k62), fun h => by omega⟩
  · exact ⟨fun h => absurd h (ne_of_okn k63), fun h => by omega⟩
  · exact ⟨fun h => absurd h (ne_of_okn k64), fun h => by omega⟩
  · exact ⟨fun h => absurd h (ne_of_okn k65), fun h => by omega⟩
  · exact ⟨fun h => absurd h (ne_of_okn k66), fun h => by omega⟩
  · exact ⟨fun h => absurd h (ne_of_okn k67), fun h => by omega⟩
  · exact ⟨fun h => absurd h (ne_of_okn k68), fun h => by omega⟩
  · exact ⟨fun h => absurd h (ne_of_okn k69), fun h => by omega⟩
  · exact ⟨fun h => absurd h (ne_of_okn k70), fun h => by omega⟩
  · exact ⟨fun h => absurd h (ne_of_okn k71), fun h => by omega⟩
  · exact ⟨fun h => absurd h (ne_of_okn k72), fun h => by omega⟩
  · exact ⟨fun h => absurd h (ne_of_okn k73), fun h => by omega⟩
  · exact ⟨fun h => absurd h (ne_of_okn k74), fun h => by omega⟩
  · exact ⟨fun h => absurd h (ne_of_okn k75), fun h => by omega⟩
  · exact ⟨fun h => absurd h (ne_of_okn k76), fun h => by omega⟩
  · exact ⟨fun h => absurd h (ne_of_okn k77), fun h => by omega⟩
  · exact ⟨fun h => absurd h (ne_of_okn k78), fun h => by omega⟩
  · exact ⟨fun h => absurd h (ne_of_okn k79), fun h => by omega⟩
  · exact ⟨fun h => absurd h (ne_of_okn k80), fun h => by omega⟩
  · exact ⟨fun h => absurd h (ne_of_okn k81), fun h => by omega⟩
  · exact ⟨fun h => absurd h (ne_of_okn k82), fun h => by omega⟩
  · exact ⟨fun h => absurd h (ne_of_okn k83), fun h => by omega⟩
  · exact ⟨fun h => absurd h (ne_of_okn k84), fun h => by omega⟩
  · exact ⟨fun h => absurd h (ne_of_okn k85), fun h => by omega⟩
  · exact ⟨fun h => absurd h (ne_of_okn k86), fun h => by omega⟩
  · exact ⟨fun h => absurd h (ne_of_okn k87), fun h => by omega⟩
  · exact ⟨fun h => absurd h (ne_of_okn k88), fun h => by omega⟩
  · exact ⟨fun h => absurd h (ne_of_okn k89), fun h => by omega⟩
  · exact ⟨fun h => absurd h (ne_of_okn k90), fun h => by omega⟩
  · exact ⟨fun h => absurd h (ne_of_okn k91), fun h => by omega⟩
  · exact ⟨fun h => absurd h (ne_of_okn k92), fun h => by omega⟩
  · exact ⟨fun h => absurd h (ne_of_okn k93), fun h => by omega⟩
  · exact ⟨fun h => absurd h (ne_of_okn k94), fun h => by omega⟩
  · exact ⟨fun h => absurd h (ne_of_okn k95), fun h => by omega⟩
  · exact ⟨fun h => absurd h (ne_of_okn k96), fun h => by omega⟩
  · exact ⟨fun h => absurd h (ne_of_okn k97), fun h => by omega⟩
  · exact ⟨fun h => absurd h (ne_of_okn k98), fun h => by omega⟩
  · exact ⟨fun h => absurd h (ne_of_okn k99), fun h => by omega⟩
  · exact ⟨fun h => absurd h (ne_of_okn k100), fun h => by omega⟩
