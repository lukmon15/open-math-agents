import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R4_H1_R1

-- Reduction Erdos1052.erdos_1052.R2.H1.R3.H1.R4.H1.R1.H2.R1
-- Credit: @sabinad2016

/-!
Write each eligible prime shift as s+1 = 2^a d with odd d > 1. Distinct
primes sharing d have distinct exponents a. The unitary product bounds a by
one more than the binary exponent of n. Modulo 3, the residue of d fixes the
parity of a unless 3 divides d. If an integer l > 1 divides a, the odd part d
cannot be an l-th power, since then the prime s would be a proper power minus
one with mixed base. This reduces the uniform count to bounds on the number
of odd parts and the size of an explicit, sieved exponent set for each part.
-/
namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R4_H1_R1_H2_R1

open Finset
open scoped Classical

/-- Bound how many different odd parts arise from shifts supported on
the repeated odd factors. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun s => s ≠ 2 ∧ n.factorization s = 1)
    let R := n.primeFactors.filter (fun r => r ≠ 2 ∧ n.factorization r ≠ 1)
    let V := S.filter (fun s => let Q := (s+1).primeFactors.erase 2
                                Q.Nonempty ∧ Q ⊆ R)
    4 ≤ S.card → (V.image (fun s => ordCompl[2] (s + 1))).card ≤ A

/-- For each odd part supported on repeated factors, bound the binary
exponents giving simple prime factors, subject to explicit local sieves. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun s => s ≠ 2 ∧ n.factorization s = 1)
    let R := n.primeFactors.filter (fun r => r ≠ 2 ∧ n.factorization r ≠ 1)
    4 ≤ S.card → ∀ d : ℕ, 1 < d → Odd d → d.primeFactors ⊆ R →
      ((Icc 1 (n.factorization 2 + 1)).filter (fun a =>
        n.factorization (2^a*d - 1) = 1 ∧
        (d % 3 = 1 → a % 2 = 1) ∧ (d % 3 = 2 → a % 2 = 0) ∧
        ∀ l : ℕ, 1 < l → l ∣ a → ¬ ∃ t : ℕ, d = t^l)).card ≤ B

lemma shift_parity {s d a : ℕ} (hp : s.Prime) (hne : s ≠ 3)
    (hs : s + 1 = 2 ^ a * d) :
    (d % 3 = 1 → a % 2 = 1) ∧ (d % 3 = 2 → a % 2 = 0) := by
  have not3 : s % 3 ≠ 0 := by
    intro h
    exact hne ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp).mp
      (Nat.dvd_iff_mod_eq_zero.mpr h)).symm
  have pe (j : ℕ) : 2^(2*j) % 3 = 1 := by
    have hz := (show (2:ℕ)^2 ≡ 1 [MOD 3] from by decide).pow j
    change ((2:ℕ)^2)^j % 3 = 1^j % 3 at hz
    simpa only [← pow_mul, one_pow, Nat.mod_eq_of_lt (by decide : 1 < 3)] using hz
  have po (j : ℕ) : 2^(2*j+1) % 3 = 2 := by
    rw [pow_succ, Nat.mul_mod, pe] <;> decide
  constructor
  · intro hd
    by_contra! no
    have ha : a = 2*(a/2) := by omega
    have h := congrArg (fun x : ℕ => x % 3) hs
    change (s + 1) % 3 = (2 ^ a * d) % 3 at h
    rw [Nat.mul_mod, ha, pe, hd] at h
    omega
  · intro hd
    by_contra! no
    have ha : a = 2*(a/2)+1 := by omega
    have h := congrArg (fun x : ℕ => x % 3) hs
    change (s + 1) % 3 = (2 ^ a * d) % 3 at h
    rw [Nat.mul_mod, ha, po, hd] at h
    omega

lemma shift_primitive {s d a : ℕ} (hp : s.Prime) (hd : 1 < d) (ha : 0 < a)
    (hs : s + 1 = 2^a*d) {l : ℕ} (hl : 1 < l) (div : l ∣ a) :
    ¬ ∃ t : ℕ, d = t^l := by
  rintro ⟨t, dt⟩
  obtain ⟨j, hj⟩ := div
  have jpos : j ≠ 0 := by rintro rfl; simp_all
  have tlarge : 1 < t := by
    by_contra! small
    interval_cases t <;> simp_all [Nat.ne_of_gt (by omega : 0 < l)]
  have reform : s + 1 = (2^j*t)^l := by
    rw [hs, dt, mul_pow, ← pow_mul, hj, Nat.mul_comm l j]
  have prime : ((2^j*t)^l - 1).Prime := by
    rwa [← reform, Nat.add_sub_cancel]
  have base := (Nat.prime_of_pow_sub_one_prime (by omega : l ≠ 1) prime).1
  have hpow : 1 < (2:ℕ)^j := Nat.one_lt_pow jpos (by decide)
  have big : 2*2 ≤ 2^j*t := Nat.mul_le_mul hpow tlarge
  omega

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R4_H1_R1.H2 := by
  classical
  rintro ⟨A, ha⟩ ⟨B, hb⟩
  refine ⟨A*B, ?_⟩
  intro n hn
  let S := n.primeFactors.filter (fun s => s ≠ 2 ∧ n.factorization s = 1)
  let R := n.primeFactors.filter (fun r => r ≠ 2 ∧ n.factorization r ≠ 1)
  let V := S.filter (fun s => let Q := (s+1).primeFactors.erase 2
                              Q.Nonempty ∧ Q ⊆ R)
  let oddPart (s : ℕ) := ordCompl[2] (s+1)
  let exponent (s : ℕ) := (s+1).factorization 2
  let D := V.image oddPart
  change 4 ≤ S.card → V.card ≤ A*B
  intro four
  have sizeD : D.card ≤ A := ha n hn four
  have decomp (s : ℕ) : s+1 = 2^(exponent s)*oddPart s :=
    (Nat.ordProj_mul_ordCompl_eq_self (s+1) 2).symm
  have info {s : ℕ} (h : s ∈ V) :
      1 < oddPart s ∧ Odd (oddPart s) ∧ (oddPart s).primeFactors ⊆ R := by
    obtain ⟨_, ⟨r, hr⟩, sub⟩ := mem_filter.mp h
    obtain ⟨hne, hmem⟩ := mem_erase.mp hr
    have prime := Nat.prime_of_mem_primeFactors hmem
    have dn := Nat.dvd_of_mem_primeFactors hmem
    rw [decomp] at dn
    have rd : r ∣ oddPart s := (prime.dvd_mul.mp dn).resolve_left (fun lhs =>
      hne ((Nat.prime_dvd_prime_iff_eq prime Nat.prime_two).mp (prime.dvd_of_dvd_pow lhs)))
    have pos := Nat.ordCompl_pos 2 (by omega : s+1 ≠ 0)
    have two := Nat.not_dvd_ordCompl Nat.prime_two (by omega : s+1 ≠ 0)
    change 0 < oddPart s at pos
    change ¬ 2 ∣ oddPart s at two
    refine ⟨lt_of_lt_of_le prime.one_lt (Nat.le_of_dvd pos rd),
      Nat.odd_iff.mpr (by omega), ?_⟩
    intro p hp
    have pp := Nat.prime_of_mem_primeFactors hp
    have pd := Nat.dvd_of_mem_primeFactors hp
    have ps := pd.trans (Nat.ordCompl_dvd (s+1) 2)
    exact sub (mem_erase.mpr ⟨fun eq => two (eq ▸ pd),
      Nat.mem_primeFactors.mpr ⟨pp, ps, by omega⟩⟩)
  have bound (d : ℕ) (hd : d ∈ D) : (V.filter (fun s => oddPart s = d)).card ≤ B := by
    obtain ⟨s0, hs0, eq0⟩ := mem_image.mp hd
    have data := info hs0
    rw [eq0] at data
    obtain ⟨dlarge, dod, dsub⟩ := data
    let E := (Icc 1 (n.factorization 2 + 1)).filter (fun a =>
      n.factorization (2^a*d - 1) = 1 ∧
      (d % 3 = 1 → a % 2 = 1) ∧ (d % 3 = 2 → a % 2 = 0) ∧
      ∀ l : ℕ, 1 < l → l ∣ a → ¬ ∃ t : ℕ, d = t^l)
    have eBound : E.card ≤ B := hb n hn four d dlarge dod dsub
    refine le_trans ?_ eBound
    apply card_le_card_of_injOn exponent
    · intro s hs
      obtain ⟨hv, heq⟩ := mem_filter.mp hs
      obtain ⟨hsS, _⟩ := mem_filter.mp hv
      obtain ⟨hsN, hs2, es⟩ := mem_filter.mp hsS
      have prime := Nat.prime_of_mem_primeFactors hsN
      have form := decomp s
      rw [heq] at form
      have odd := prime.odd_of_ne_two hs2
      have dv2 : 2 ∣ s+1 := by obtain ⟨k,hk⟩ := odd; omega
      have low := (Nat.prime_two.dvd_iff_one_le_factorization (by omega : s+1 ≠ 0)).mp dv2
      change 1 ≤ exponent s at low
      have bal := (OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn).2
      rw [OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hn.2.ne'] at bal
      have shift := dvd_prod_of_mem (fun q => 1 + q ^ n.factorization q) hsN
      rw [bal, es, pow_one, Nat.add_comm 1 s] at shift
      have power : 2 ^ exponent s ∣ s+1 := by rw [form]; exact dvd_mul_right _ _
      have high := (Nat.prime_two.pow_dvd_iff_le_factorization
        (Nat.mul_ne_zero (by decide : (2 : ℕ) ≠ 0) hn.2.ne')).mp (power.trans shift)
      rw [Nat.factorization_mul (by decide) hn.2.ne', Finsupp.add_apply,
        Nat.Prime.factorization_self Nat.prime_two] at high
      have s3 : s ≠ 3 := by
        rintro rfl
        have dp : 3 ≤ d := by obtain ⟨k,hk⟩ := dod; omega
        have ap : 2 ≤ 2 ^ exponent 3 := Nat.one_lt_pow (by omega) (by decide)
        have lim := Nat.mul_le_mul ap dp
        omega
      obtain ⟨p1,p2⟩ := shift_parity prime s3 form
      have recover : 2 ^ exponent s * d - 1 = s := by omega
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨low, by omega⟩, by rwa [recover], p1, p2,
        fun _ hl dv => shift_primitive prime dlarge low form hl dv⟩
    · intro x hx y hy eq
      have xd := (mem_filter.mp hx).2
      have yd := (mem_filter.mp hy).2
      have ex := decomp x
      have ey := decomp y
      rw [xd, eq] at ex
      rw [yd] at ey
      omega
  calc V.card = ∑ d ∈ D, (V.filter (fun s => oddPart s = d)).card :=
        card_eq_sum_card_fiberwise (fun _ h => mem_image_of_mem _ h)
       _ ≤ ∑ _d ∈ D, B := sum_le_sum bound
       _ = D.card * B := by simp
       _ ≤ A * B := Nat.mul_le_mul_right _ sizeD

end OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R4_H1_R1_H2_R1
