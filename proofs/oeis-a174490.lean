import OMAStatements.S_oeis_a174490
import Mathlib

namespace OMA.S_oeis_a174490.Proof

open PowerSeries Finset

/-!
## Proof of OEIS A174490 Conjecture

For `expSeries = exp(∑_{m≥1} x^m / (m * 2^(m^2)))`, we prove for all `n ≥ 1` that
`(coeff n expSeries).den = 2^(n^2) * A006519 n`, where `A006519 n = 2^(padicValNat 2 n)`.

The proof has three self-contained parts:
1. Formal power series exponential identities (`E (A + B) = E A * E B`, `E (p • A) = (E A)^p`,
   and the coefficient recurrence `n * c n = ∑_{m=1}^n c(n-m) / 2^(m^2)`).
2. Dwork's lemma for every odd prime `p`: `G = E (p • logSeries - logSeries(X^p))` satisfies
   `coeff n G ∈ p ℤ_(p)` for all `n ≥ 1`, via Euler's theorem `2^(φ(p^r)) ≡ 1 (mod p^r)` and
   `v_p(d!) < d`; Frobenius on truncated polynomials + Fermat's Little Theorem then yields
   `p ∤ (c n).den` for all `n`.
3. Strong induction at `p = 2`: `v_2(c n) = -(n^2 + v_2(n))` for all `n ≥ 1`, because in
   `2^(n^2) * n * c n = 1 + ∑_{m=1}^{n-1} 2^(n^2 - m^2) * c(n - m)`, every `1 ≤ m < n` term
   has strictly positive 2-adic valuation `2*m*(n-m) - v_2(n-m) ≥ 1`.
-/

/-! ### Part 1: Formal Power Series Exponential Identities -/

private noncomputable def E (A : PowerSeries ℚ) : PowerSeries ℚ :=
  (PowerSeries.exp ℚ).subst A

private lemma hasSubst_of_const_zero {A : PowerSeries ℚ} (hA : constantCoeff A = 0) :
    PowerSeries.HasSubst A :=
  PowerSeries.HasSubst.of_constantCoeff_zero hA

private lemma constantCoeff_E {A : PowerSeries ℚ} (hA : constantCoeff A = 0) :
    constantCoeff (E A) = 1 := by
  unfold E
  change MvPowerSeries.constantCoeff ((PowerSeries.exp ℚ).subst A) = 1
  rw [PowerSeries.constantCoeff_subst (hasSubst_of_const_zero hA)]
  rw [finsum_eq_single _ 0]
  · simp [PowerSeries.coeff_exp]
  · intro d hd
    have hpow : MvPowerSeries.constantCoeff (A ^ d) = 0 := by
      rw [map_pow]
      have h0 : MvPowerSeries.constantCoeff A = 0 := hA
      rw [h0, zero_pow hd]
    rw [hpow, smul_zero]

private lemma derivative_E {A : PowerSeries ℚ} (hA : constantCoeff A = 0) :
    d⁄dX ℚ (E A) = E A * d⁄dX ℚ A := by
  unfold E
  rw [PowerSeries.derivative_subst (hasSubst_of_const_zero hA), PowerSeries.derivative_exp]

private lemma eq_of_derivative_eq_mul {U V D : PowerSeries ℚ}
    (h0 : constantCoeff U = constantCoeff V)
    (hU : d⁄dX ℚ U = U * D) (hV : d⁄dX ℚ V = V * D) : U = V := by
  ext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simpa [coeff_zero_eq_constantCoeff] using h0
    | succ k =>
      have h1 := congrArg (coeff k) hU
      have h2 := congrArg (coeff k) hV
      rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mul] at h1 h2
      have hsum : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k, coeff p.1 U * coeff p.2 D =
          ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k, coeff p.1 V * coeff p.2 D := by
        refine Finset.sum_congr rfl fun p hp => ?_
        have hlt : p.1 < k + 1 := by
          have := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
          omega
        rw [ih p.1 hlt]
      have hne : ((k : ℚ) + 1) ≠ 0 := by positivity
      exact mul_right_cancel₀ hne (h1.trans (hsum.trans h2.symm))

private lemma E_zero : E 0 = 1 := by
  apply eq_of_derivative_eq_mul (D := 0)
  · rw [constantCoeff_E (by simp : constantCoeff (0 : PowerSeries ℚ) = 0), map_one]
  · rw [derivative_E (by simp), map_zero, mul_zero]
  · simp

private lemma E_add {A B : PowerSeries ℚ}
    (hA : constantCoeff A = 0) (hB : constantCoeff B = 0) :
    E (A + B) = E A * E B := by
  have hAB : constantCoeff (A + B) = 0 := by simp [hA, hB]
  apply eq_of_derivative_eq_mul (D := d⁄dX ℚ (A + B))
  · simp [constantCoeff_E hAB, constantCoeff_E hA, constantCoeff_E hB]
  · exact derivative_E hAB
  · rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, derivative_E hA, derivative_E hB, map_add]
    ring

private lemma E_nsmul {A : PowerSeries ℚ} (hA : constantCoeff A = 0) (k : ℕ) :
    E ((k : ℚ) • A) = (E A) ^ k := by
  induction k with
  | zero => simp [E_zero]
  | succ k ih =>
    have hsm : ((k + 1 : ℕ) : ℚ) • A = (k : ℚ) • A + A := by
      push_cast; rw [add_smul, one_smul]
    have hk0 : constantCoeff ((k : ℚ) • A) = 0 := by simp [hA]
    rw [hsm, E_add hk0 hA, ih, pow_succ]

private lemma constantCoeff_X_pow {p : ℕ} (hp : 1 ≤ p) :
    constantCoeff ((X : PowerSeries ℚ) ^ p) = 0 := by
  rw [map_pow, constantCoeff_X, zero_pow (by omega)]

private lemma constantCoeff_subst_X_pow {A : PowerSeries ℚ} (hA : constantCoeff A = 0)
    {p : ℕ} (hp : 1 ≤ p) :
    constantCoeff (A.subst ((X : PowerSeries ℚ) ^ p)) = 0 := by
  have hXp : PowerSeries.HasSubst ((X : PowerSeries ℚ) ^ p) :=
    hasSubst_of_const_zero (constantCoeff_X_pow hp)
  change MvPowerSeries.constantCoeff (A.subst ((X : PowerSeries ℚ) ^ p)) = 0
  rw [PowerSeries.constantCoeff_subst hXp]
  apply finsum_eq_zero_of_forall_eq_zero
  intro d
  cases d with
  | zero =>
    simp [coeff_zero_eq_constantCoeff, hA]
  | succ d =>
    have hpow : MvPowerSeries.constantCoeff (((X : PowerSeries ℚ) ^ p) ^ (d + 1)) = 0 := by
      rw [map_pow]
      have h0 : MvPowerSeries.constantCoeff ((X : PowerSeries ℚ) ^ p) = 0 := constantCoeff_X_pow hp
      rw [h0, zero_pow (Nat.succ_ne_zero d)]
    rw [hpow, smul_zero]

private lemma E_subst_X_pow {A : PowerSeries ℚ} (hA : constantCoeff A = 0)
    {p : ℕ} (hp : 1 ≤ p) :
    (E A).subst ((X : PowerSeries ℚ) ^ p) = E (A.subst ((X : PowerSeries ℚ) ^ p)) := by
  unfold E
  have hcomp := @PowerSeries.subst_comp_subst ℚ _ ℚ _ Unit ℚ _ _ _ _ A ((X : PowerSeries ℚ) ^ p) _
    (hasSubst_of_const_zero hA) (hasSubst_of_const_zero (constantCoeff_X_pow hp))
  exact congrFun hcomp (PowerSeries.exp ℚ)

private lemma coeff_pow_eq_zero_of_lt {A : PowerSeries ℚ} (hA : constantCoeff A = 0) :
    ∀ d k : ℕ, k < d → coeff k (A ^ d) = 0 := by
  intro d
  induction d with
  | zero => intro k hk; omega
  | succ d ih =>
    intro k hk
    rw [pow_succ, PowerSeries.coeff_mul]
    apply Finset.sum_eq_zero
    intro p hp
    have hsum : p.1 + p.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    by_cases hp2 : p.2 = 0
    · rw [hp2, coeff_zero_eq_constantCoeff, hA, mul_zero]
    · have hp1 : p.1 < d := by omega
      rw [ih p.1 hp1, zero_mul]

private lemma coeff_E_eq_sum {A : PowerSeries ℚ} (hA : constantCoeff A = 0) (n : ℕ) :
    coeff n (E A) = ∑ d ∈ Finset.range (n + 1), (1 / (d.factorial : ℚ)) * coeff n (A ^ d) := by
  unfold E
  have hsub := PowerSeries.coeff_subst (hasSubst_of_const_zero hA) (PowerSeries.exp ℚ)
    (Finsupp.single () n)
  have hcoeff_eq : ∀ f : PowerSeries ℚ, MvPowerSeries.coeff (Finsupp.single () n) f = coeff n f :=
    fun _ => rfl
  rw [← hcoeff_eq, hsub]
  simp only [hcoeff_eq, PowerSeries.coeff_exp, Algebra.algebraMap_self, RingHom.id_apply,
    smul_eq_mul]
  rw [finsum_eq_sum_of_support_subset _ (s := Finset.range (n + 1))]
  intro d hd
  rw [Function.mem_support] at hd
  rw [Finset.mem_coe, Finset.mem_range]
  by_contra hge
  exact hd (by rw [coeff_pow_eq_zero_of_lt hA d n (by omega), mul_zero])

private lemma coeff_subst_X_pow {A : PowerSeries ℚ} {p : ℕ} (hp : 1 ≤ p) (n : ℕ) :
    coeff n (A.subst ((X : PowerSeries ℚ) ^ p)) =
      if p ∣ n then coeff (n / p) A else 0 := by
  have hXp := hasSubst_of_const_zero (constantCoeff_X_pow hp)
  have hsub := PowerSeries.coeff_subst hXp A (Finsupp.single () n)
  have hcoeff_eq : ∀ f : PowerSeries ℚ, MvPowerSeries.coeff (Finsupp.single () n) f = coeff n f :=
    fun _ => rfl
  rw [← hcoeff_eq, hsub]
  simp only [hcoeff_eq, smul_eq_mul, ← pow_mul, PowerSeries.coeff_X_pow]
  by_cases hd : p ∣ n
  · rw [if_pos hd]
    rcases hd with ⟨k, rfl⟩
    rw [Nat.mul_div_cancel_left k (by omega)]
    rw [finsum_eq_single _ k]
    · simp
    · intro d hdk
      have hne : p * k ≠ p * d := fun h => hdk (mul_left_cancel₀ (by omega) h).symm
      rw [if_neg hne, mul_zero]
  · rw [if_neg hd]
    apply finsum_eq_zero_of_forall_eq_zero
    intro d
    have hne : n ≠ p * d := fun h => hd ⟨d, h⟩
    rw [if_neg hne, mul_zero]

private lemma constantCoeff_logSeries : constantCoeff logSeries = 0 := by
  rw [← coeff_zero_eq_constantCoeff]
  simp [logSeries]

private lemma coeff_derivative_logSeries (k : ℕ) :
    coeff k (d⁄dX ℚ logSeries) = 1 / (2 : ℚ) ^ ((k + 1) ^ 2) := by
  rw [PowerSeries.coeff_derivative]
  simp only [logSeries, PowerSeries.coeff_mk, Nat.succ_ne_zero, ↓reduceIte]
  have hne : ((k : ℚ) + 1) ≠ 0 := by positivity
  push_cast
  field_simp [hne]

private lemma expSeries_eq_E : expSeries = E logSeries := rfl

private lemma constantCoeff_expSeries : constantCoeff expSeries = 1 :=
  constantCoeff_E constantCoeff_logSeries

private lemma expSeries_rec (n : ℕ) (hn : 1 ≤ n) :
    (n : ℚ) * coeff n expSeries =
      ∑ m ∈ Finset.Icc 1 n, coeff (n - m) expSeries / (2 : ℚ) ^ (m ^ 2) := by
  have hderiv : d⁄dX ℚ expSeries = expSeries * d⁄dX ℚ logSeries :=
    derivative_E constantCoeff_logSeries
  have h1 := congrArg (coeff (n - 1)) hderiv
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mul] at h1
  rw [show n - 1 + 1 = n by omega, show ((n - 1 : ℕ) : ℚ) + 1 = (n : ℚ) by
    rw [Nat.cast_sub hn]; push_cast; ring, mul_comm] at h1
  rw [h1]
  have hanti : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (n - 1),
        coeff p.1 expSeries * coeff p.2 (d⁄dX ℚ logSeries) =
      ∑ i ∈ Finset.range n, coeff i expSeries * coeff (n - 1 - i) (d⁄dX ℚ logSeries) := by
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i expSeries * coeff j (d⁄dX ℚ logSeries)) (n - 1),
        show (n - 1).succ = n by omega]
  rw [hanti]
  refine Finset.sum_bij (fun i _ => n - i) ?_ ?_ ?_ ?_
  · intro i hi
    rw [Finset.mem_range] at hi
    rw [Finset.mem_Icc]; omega
  · intro i1 hi1 i2 hi2 h
    rw [Finset.mem_range] at hi1 hi2; omega
  · intro m hm
    rw [Finset.mem_Icc] at hm
    exact ⟨n - m, Finset.mem_range.mpr (by omega), by omega⟩
  · intro i hi
    rw [Finset.mem_range] at hi
    rw [show n - (n - i) = i by omega, coeff_derivative_logSeries,
        show n - 1 - i + 1 = n - i by omega]; ring

/-! ### Part 2: Elementary `p`-Integrality and Dwork's Lemma for Odd Primes `p` -/

private def IsPInt (p : ℕ) (q : ℚ) : Prop := ¬ p ∣ q.den

private def IsPDiv (p : ℕ) (q : ℚ) : Prop := IsPInt p (q / (p : ℚ))

private lemma isPInt_iff_exists {p : ℕ} (_hp : p.Prime) (q : ℚ) :
    IsPInt p q ↔ ∃ (a : ℤ) (b : ℕ), ¬ p ∣ b ∧ q = (a : ℚ) / (b : ℚ) := by
  constructor
  · intro h
    exact ⟨q.num, q.den, h, q.num_div_den.symm⟩
  · rintro ⟨a, b, hb, rfl⟩
    intro hd
    have hbn : b ≠ 0 := fun h0 => hb (by rw [h0]; exact dvd_zero p)
    have hqeq : ((a : ℚ) / (b : ℚ)).num * (b : ℤ) = a * (((a : ℚ) / (b : ℚ)).den : ℤ) := by
      have h1 : (((a : ℚ) / (b : ℚ)).num : ℚ) / (((a : ℚ) / (b : ℚ)).den : ℚ) = (a : ℚ) / (b : ℚ) :=
        Rat.num_div_den _
      have hdne : ((((a : ℚ) / (b : ℚ)).den : ℚ)) ≠ 0 := by positivity
      have hbne : (b : ℚ) ≠ 0 := by exact_mod_cast hbn
      have h2 : (((a : ℚ) / (b : ℚ)).num : ℚ) * (b : ℚ) = (a : ℚ) * (((a : ℚ) / (b : ℚ)).den : ℚ) := by
        field_simp [hdne, hbne] at h1; linarith
      exact_mod_cast h2
    have hcop : Nat.Coprime (((a : ℚ) / (b : ℚ)).num.natAbs) (((a : ℚ) / (b : ℚ)).den) :=
      ((a : ℚ) / (b : ℚ)).reduced
    have hdvd_mul : ((a : ℚ) / (b : ℚ)).den ∣ ((a : ℚ) / (b : ℚ)).num.natAbs * b := by
      have hnat : ((a : ℚ) / (b : ℚ)).num.natAbs * b = a.natAbs * ((a : ℚ) / (b : ℚ)).den := by
        have := congrArg Int.natAbs hqeq
        simpa [Int.natAbs_mul] using this
      exact ⟨a.natAbs, by linarith⟩
    have hden_dvd_b : ((a : ℚ) / (b : ℚ)).den ∣ b := hcop.symm.dvd_of_dvd_mul_left hdvd_mul
    exact hb (dvd_trans hd hden_dvd_b)

private lemma isPDiv_iff_exists {p : ℕ} (hp : p.Prime) (q : ℚ) :
    IsPDiv p q ↔ ∃ (a : ℤ) (b : ℕ), ¬ p ∣ b ∧ q = (p : ℚ) * (a : ℚ) / (b : ℚ) := by
  unfold IsPDiv
  rw [isPInt_iff_exists hp]
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  constructor
  · rintro ⟨a, b, hb, h⟩
    refine ⟨a, b, hb, ?_⟩
    have := congrArg (· * (p : ℚ)) h
    rw [div_mul_cancel₀ _ hp0] at this
    rw [this]; ring
  · rintro ⟨a, b, hb, rfl⟩
    refine ⟨a, b, hb, ?_⟩
    field_simp [hp0]

private lemma isPInt_zero (p : ℕ) (hp : p.Prime) : IsPInt p 0 := by
  unfold IsPInt; simp [hp.not_dvd_one]

private lemma isPInt_one (p : ℕ) (hp : p.Prime) : IsPInt p 1 := by
  unfold IsPInt; simp [hp.not_dvd_one]

private lemma isPInt_natCast (p : ℕ) (hp : p.Prime) (m : ℕ) : IsPInt p (m : ℚ) := by
  unfold IsPInt; simp [hp.not_dvd_one]

private lemma isPInt_intCast (p : ℕ) (hp : p.Prime) (m : ℤ) : IsPInt p (m : ℚ) := by
  unfold IsPInt; simp [hp.not_dvd_one]

private lemma isPInt_add {p : ℕ} (hp : p.Prime) {x y : ℚ}
    (hx : IsPInt p x) (hy : IsPInt p y) : IsPInt p (x + y) := by
  rw [isPInt_iff_exists hp] at hx hy ⊢
  rcases hx with ⟨a1, b1, hb1, rfl⟩
  rcases hy with ⟨a2, b2, hb2, rfl⟩
  have hb1' : (b1 : ℚ) ≠ 0 := by exact_mod_cast (fun h => hb1 (by rw [h]; exact dvd_zero p))
  have hb2' : (b2 : ℚ) ≠ 0 := by exact_mod_cast (fun h => hb2 (by rw [h]; exact dvd_zero p))
  refine ⟨a1 * b2 + a2 * b1, b1 * b2, hp.not_dvd_mul hb1 hb2, ?_⟩
  push_cast; field_simp [hb1', hb2']

private lemma isPInt_neg {p : ℕ} (hp : p.Prime) {x : ℚ} (hx : IsPInt p x) : IsPInt p (-x) := by
  rw [isPInt_iff_exists hp] at hx ⊢
  rcases hx with ⟨a, b, hb, rfl⟩
  exact ⟨-a, b, hb, by push_cast; ring⟩

private lemma isPInt_sub {p : ℕ} (hp : p.Prime) {x y : ℚ}
    (hx : IsPInt p x) (hy : IsPInt p y) : IsPInt p (x - y) := by
  rw [sub_eq_add_neg]; exact isPInt_add hp hx (isPInt_neg hp hy)

private lemma isPInt_mul {p : ℕ} (hp : p.Prime) {x y : ℚ}
    (hx : IsPInt p x) (hy : IsPInt p y) : IsPInt p (x * y) := by
  rw [isPInt_iff_exists hp] at hx hy ⊢
  rcases hx with ⟨a1, b1, hb1, rfl⟩
  rcases hy with ⟨a2, b2, hb2, rfl⟩
  refine ⟨a1 * a2, b1 * b2, hp.not_dvd_mul hb1 hb2, ?_⟩
  push_cast; ring

private lemma isPInt_pow {p : ℕ} (hp : p.Prime) {x : ℚ} (hx : IsPInt p x) (k : ℕ) :
    IsPInt p (x ^ k) := by
  induction k with
  | zero => simpa using isPInt_one p hp
  | succ k ih => rw [pow_succ]; exact isPInt_mul hp ih hx

private lemma isPInt_sum {ι : Type*} {p : ℕ} (hp : p.Prime) (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, IsPInt p (f i)) : IsPInt p (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using isPInt_zero p hp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isPInt_add hp (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma isPDiv_zero {p : ℕ} (hp : p.Prime) : IsPDiv p 0 := by
  unfold IsPDiv; rw [zero_div]; exact isPInt_zero p hp

private lemma isPDiv_isPInt {p : ℕ} (hp : p.Prime) {x : ℚ} (hx : IsPDiv p x) : IsPInt p x := by
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rw [show x = (x / (p : ℚ)) * (p : ℚ) by rw [div_mul_cancel₀ _ hp0]]
  exact isPInt_mul hp hx (isPInt_natCast p hp p)

private lemma isPDiv_add {p : ℕ} (hp : p.Prime) {x y : ℚ}
    (hx : IsPDiv p x) (hy : IsPDiv p y) : IsPDiv p (x + y) := by
  unfold IsPDiv at *; rw [add_div]; exact isPInt_add hp hx hy

private lemma isPDiv_neg {p : ℕ} (hp : p.Prime) {x : ℚ} (hx : IsPDiv p x) : IsPDiv p (-x) := by
  unfold IsPDiv at *; rw [neg_div]; exact isPInt_neg hp hx

private lemma isPDiv_sub {p : ℕ} (hp : p.Prime) {x y : ℚ}
    (hx : IsPDiv p x) (hy : IsPDiv p y) : IsPDiv p (x - y) := by
  rw [sub_eq_add_neg]; exact isPDiv_add hp hx (isPDiv_neg hp hy)

private lemma isPDiv_mul_left {p : ℕ} (hp : p.Prime) {x y : ℚ}
    (hx : IsPInt p x) (hy : IsPDiv p y) : IsPDiv p (x * y) := by
  unfold IsPDiv at *; rw [mul_div_assoc]; exact isPInt_mul hp hx hy

private lemma isPDiv_mul_right {p : ℕ} (hp : p.Prime) {x y : ℚ}
    (hx : IsPDiv p x) (hy : IsPInt p y) : IsPDiv p (x * y) := by
  rw [mul_comm]; exact isPDiv_mul_left hp hy hx

private lemma isPDiv_sum {ι : Type*} {p : ℕ} (hp : p.Prime) (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, IsPDiv p (f i)) : IsPDiv p (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using isPDiv_zero hp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isPDiv_add hp (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma isPInt_of_mul_p_isPDiv {p : ℕ} (hp : p.Prime) {x : ℚ}
    (hx : IsPDiv p ((p : ℚ) * x)) : IsPInt p x := by
  unfold IsPDiv at hx
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rwa [mul_div_cancel_left₀ _ hp0] at hx

private lemma isPDiv_of_nat_dvd {p : ℕ} (hp : p.Prime) {n : ℕ} (hd : p ∣ n) :
    IsPDiv p (n : ℚ) := by
  rcases hd with ⟨k, rfl⟩
  unfold IsPDiv
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rw [Nat.cast_mul, mul_div_cancel_left₀ _ hp0]
  exact isPInt_natCast p hp k

private lemma isPInt_pow_prime_sub_self {p : ℕ} (hp : p.Prime) {q : ℚ} (hq : IsPInt p q) :
    IsPDiv p (q ^ p - q) := by
  have : Fact p.Prime := ⟨hp⟩
  rw [isPInt_iff_exists hp] at hq
  rcases hq with ⟨a, b, hb, rfl⟩
  have hbn : (b : ℚ) ≠ 0 := by exact_mod_cast (fun h => hb (by rw [h]; exact dvd_zero p))
  have hb_zmod : (b : ZMod p) ≠ 0 := by
    intro h0
    exact hb ((ZMod.natCast_eq_zero_iff b p).mp h0)
  have hflt_a : (a : ZMod p) ^ p = (a : ZMod p) := ZMod.pow_card (a : ZMod p)
  have hflt_b : (b : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hb_zmod
  have hdiff_zmod : ((a ^ p - a * (b : ℤ) ^ (p - 1) : ℤ) : ZMod p) = 0 := by
    push_cast
    rw [hflt_a, hflt_b, mul_one, sub_self]
  have hdvd : (p : ℤ) ∣ a ^ p - a * (b : ℤ) ^ (p - 1) :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hdiff_zmod
  rcases hdvd with ⟨t, ht⟩
  rw [isPDiv_iff_exists hp]
  refine ⟨t, b ^ p, fun hd => hb (hp.dvd_of_dvd_pow hd), ?_⟩
  have hbp : (b : ℚ) ^ p = (b : ℚ) * (b : ℚ) ^ (p - 1) := by
    conv_lhs => rw [show p = (p - 1) + 1 by have := hp.two_le; omega, pow_succ']
  have hht : ((a : ℚ) ^ p - (a : ℚ) * (b : ℚ) ^ (p - 1)) = (p : ℚ) * (t : ℚ) := by
    exact_mod_cast ht
  rw [div_pow, Nat.cast_pow]
  have hbp0 : (b : ℚ) ^ p ≠ 0 := pow_ne_zero p hbn
  field_simp [hbn, hbp0]
  rw [hbp] at *
  linear_combination (b : ℚ) * hht

private lemma padicValNat_factorial_lt {p d : ℕ} (hp : p.Prime) (hd : 1 ≤ d) :
    padicValNat p d.factorial < d := by
  have : Fact p.Prime := ⟨hp⟩
  have hlt_pow : ∀ m : ℕ, m < p ^ m := by
    intro m
    induction m with
    | zero => norm_num
    | succ m ih =>
      rw [pow_succ]
      have hp2 : 2 ≤ p := hp.two_le
      nlinarith
  have hlog : Nat.log p d < d :=
    (Nat.log_lt_iff_lt_pow hp.one_lt (by omega)).mpr (hlt_pow d)
  rw [padicValNat_factorial hlog]
  have hsum : ∀ b : ℕ, 1 ≤ b →
      (p - 1) * (∑ i ∈ Finset.Ico 1 b, d / p ^ i) * p ^ (b - 1) ≤ d * (p ^ (b - 1) - 1) := by
    intro b hb1
    induction b with
    | zero => omega
    | succ b ih =>
      cases b with
      | zero => simp
      | succ b =>
        rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ b + 1), Nat.add_sub_cancel]
        have hih := ih (by omega)
        rw [Nat.add_sub_cancel] at hih
        have hdiv : (d / p ^ (b + 1)) * p ^ (b + 1) ≤ d := Nat.div_mul_le_self d (p ^ (b + 1))
        have hpow : (p : ℤ) ^ (b + 1) = (p : ℤ) * (p : ℤ) ^ b := by rw [pow_succ']
        have h1 : 1 ≤ p ^ b := Nat.one_le_pow b p hp.pos
        have h2 : 1 ≤ p ^ (b + 1) := Nat.one_le_pow (b + 1) p hp.pos
        have hp1 : 1 ≤ p := hp.one_le
        set S := ∑ i ∈ Finset.Ico 1 (b + 1), d / p ^ i
        set q := d / p ^ (b + 1)
        zify [h1, h2, hp1] at hih hdiv ⊢
        rw [hpow] at hdiv ⊢
        nlinarith [show (0 : ℤ) ≤ (p : ℤ) - 1 by omega, show (0 : ℤ) ≤ (p : ℤ) by omega]
  have h1 := hsum d hd
  set S := ∑ i ∈ Finset.Ico 1 d, d / p ^ i
  have hpow_pos : 1 ≤ p ^ (d - 1) := Nat.one_le_pow (d - 1) p hp.pos
  have hp1 : 1 ≤ p := hp.one_le
  have hp2 : 2 ≤ p := hp.two_le
  have hS0 : (0 : ℤ) ≤ S := Nat.cast_nonneg _
  zify [hpow_pos, hp1] at h1 ⊢
  have hstep1 : (S : ℤ) * (p : ℤ) ^ (d - 1) ≤ ((p : ℤ) - 1) * (S : ℤ) * (p : ℤ) ^ (d - 1) := by
    have : 1 ≤ (p : ℤ) - 1 := by omega
    have hP : (0 : ℤ) ≤ (p : ℤ) ^ (d - 1) := by positivity
    nlinarith [mul_nonneg hS0 hP]
  nlinarith

private lemma isPDiv_prime_pow_div_factorial {p d : ℕ} (hp : p.Prime) (hd : 1 ≤ d) :
    IsPDiv p ((p : ℚ) ^ d / (d.factorial : ℚ)) := by
  have : Fact p.Prime := ⟨hp⟩
  set v := padicValNat p d.factorial
  have hv_lt : v < d := padicValNat_factorial_lt hp hd
  have hdvd : p ^ v ∣ d.factorial := pow_padicValNat_dvd
  rcases hdvd with ⟨w, hw⟩
  have hndvd_w : ¬ p ∣ w := by
    intro hpw
    have hdvd' : p ^ (v + 1) ∣ d.factorial := by
      rcases hpw with ⟨w', rfl⟩
      exact ⟨w', by rw [hw, pow_succ]; ring⟩
    have hle := (padicValNat_dvd_iff_le (Nat.factorial_ne_zero d)).mp hdvd'
    omega
  rw [isPDiv_iff_exists hp]
  refine ⟨(p : ℤ) ^ (d - 1 - v), w, hndvd_w, ?_⟩
  have hwn : (w : ℚ) ≠ 0 := by exact_mod_cast (fun h => hndvd_w (by rw [h]; exact dvd_zero p))
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rw [hw, Nat.cast_mul, Nat.cast_pow, Int.cast_pow, Int.cast_natCast]
  have hsplit : (p : ℚ) ^ d = (p : ℚ) ^ v * ((p : ℚ) * (p : ℚ) ^ (d - 1 - v)) := by
    rw [← pow_succ', ← pow_add, show v + (d - 1 - v + 1) = d by omega]
  rw [hsplit]
  field_simp [hwn, hp0]

private lemma two_pow_euler_dvd {p r j : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hr : 1 ≤ r) :
    p ^ r ∣ 2 ^ (j ^ 2 * p ^ (2 * r - 2) * (p ^ 2 - 1)) - 1 := by
  have hcop : Nat.Coprime 2 (p ^ r) := by
    refine Nat.Coprime.pow_right r ?_
    exact (hp.coprime_iff_not_dvd.mpr fun h => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)).symm
  have htot : Nat.totient (p ^ r) = p ^ (r - 1) * (p - 1) := by
    rw [Nat.totient_prime_pow hp hr]
  have hdiv_exp : Nat.totient (p ^ r) ∣ j ^ 2 * p ^ (2 * r - 2) * (p ^ 2 - 1) := by
    rw [htot]
    have h1 : p ^ (r - 1) ∣ p ^ (2 * r - 2) := Nat.pow_dvd_pow p (by omega)
    have h2 : p - 1 ∣ p ^ 2 - 1 := by
      refine ⟨p + 1, ?_⟩
      have hp1 : 1 ≤ p := hp.one_le
      have hp2' : 1 ≤ p ^ 2 := Nat.one_le_pow 2 p hp.pos
      zify [hp1, hp2']; ring
    have h3 : p ^ (r - 1) * (p - 1) ∣ p ^ (2 * r - 2) * (p ^ 2 - 1) := mul_dvd_mul h1 h2
    exact dvd_trans h3 ⟨j ^ 2, by ring⟩
  rcases hdiv_exp with ⟨t, ht⟩
  have hmod1 : 2 ^ Nat.totient (p ^ r) ≡ 1 [MOD p ^ r] := Nat.ModEq.pow_totient hcop
  have hmod2 : 2 ^ (j ^ 2 * p ^ (2 * r - 2) * (p ^ 2 - 1)) ≡ 1 [MOD p ^ r] := by
    rw [ht, pow_mul]
    simpa [one_pow] using hmod1.pow t
  have h1le : 1 ≤ 2 ^ (j ^ 2 * p ^ (2 * r - 2) * (p ^ 2 - 1)) := Nat.one_le_pow _ 2 (by norm_num)
  exact (Nat.modEq_iff_dvd' h1le).mp hmod2.symm

private noncomputable def H (p : ℕ) : PowerSeries ℚ :=
  (p : ℚ) • logSeries - logSeries.subst ((X : PowerSeries ℚ) ^ p)

private lemma constantCoeff_H {p : ℕ} (hp : 1 ≤ p) : constantCoeff (H p) = 0 := by
  unfold H
  simp [constantCoeff_logSeries, constantCoeff_subst_X_pow constantCoeff_logSeries hp]

private lemma coeff_H_isPDiv {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (m : ℕ) :
    IsPDiv p (coeff m (H p)) := by
  unfold H
  rw [map_sub, map_smul, coeff_subst_X_pow hp.one_le, smul_eq_mul]
  by_cases hm0 : m = 0
  · subst hm0
    simp [logSeries, isPDiv_zero hp]
  · by_cases hd : p ∣ m
    · rw [if_pos hd]
      rcases hd with ⟨k, rfl⟩
      have hk0 : k ≠ 0 := fun h => hm0 (by simp [h])
      rw [Nat.mul_div_cancel_left k hp.pos]
      simp only [logSeries, PowerSeries.coeff_mk, hm0, hk0, ↓reduceIte]
      have : Fact p.Prime := ⟨hp⟩
      set s := padicValNat p k
      set r := s + 1
      have hdvd_k : p ^ s ∣ k := pow_padicValNat_dvd
      rcases hdvd_k with ⟨j, hj⟩
      have hj_ndvd : ¬ p ∣ j := by
        intro hpj
        rcases hpj with ⟨j', rfl⟩
        have hdvd' : p ^ (s + 1) ∣ k := ⟨j', by rw [hj, pow_succ]; ring⟩
        have hle := (padicValNat_dvd_iff_le hk0).mp hdvd'
        omega
      have hj0 : j ≠ 0 := fun h => hk0 (by rw [hj, h, mul_zero])
      have hexp : (p * k) ^ 2 - k ^ 2 = j ^ 2 * p ^ (2 * r - 2) * (p ^ 2 - 1) := by
        have h1 : k ^ 2 ≤ (p * k) ^ 2 := Nat.pow_le_pow_left (Nat.le_mul_of_pos_left k hp.pos) 2
        have h2 : 1 ≤ p ^ 2 := Nat.one_le_pow 2 p hp.pos
        zify [h1, h2]
        rw [hj, show 2 * r - 2 = 2 * s by omega]
        push_cast
        rw [show ((p : ℤ) ^ (2 * s)) = ((p : ℤ) ^ s) ^ 2 by rw [mul_comm, pow_mul]]
        ring
      have heul : p ^ r ∣ 2 ^ ((p * k) ^ 2 - k ^ 2) - 1 := by
        rw [hexp]; exact two_pow_euler_dvd hp hp2 (by omega)
      rcases heul with ⟨u, hu⟩
      rw [isPDiv_iff_exists hp]
      refine ⟨-(u : ℤ), j * 2 ^ ((p * k) ^ 2),
        hp.not_dvd_mul hj_ndvd (fun h => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h))), ?_⟩
      have hpow_le : k ^ 2 ≤ (p * k) ^ 2 := Nat.pow_le_pow_left (Nat.le_mul_of_pos_left k hp.pos) 2
      have hpow_eq : (2 : ℚ) ^ ((p * k) ^ 2) = (2 : ℚ) ^ (k ^ 2) * (2 : ℚ) ^ ((p * k) ^ 2 - k ^ 2) := by
        rw [← pow_add, Nat.add_sub_of_le hpow_le]
      have h1le : 1 ≤ 2 ^ ((p * k) ^ 2 - k ^ 2) := Nat.one_le_pow _ 2 (by norm_num)
      have hu_q : (2 : ℚ) ^ ((p * k) ^ 2 - k ^ 2) - 1 = (p : ℚ) ^ r * (u : ℚ) := by
        have := congrArg (Nat.cast (R := ℚ)) hu
        rw [Nat.cast_sub h1le, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow] at this
        simpa using this
      have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
      have hps0 : (p : ℚ) ^ s ≠ 0 := pow_ne_zero s hp0
      have hj0_q : (j : ℚ) ≠ 0 := by exact_mod_cast hj0
      have h2k : (2 : ℚ) ^ (k ^ 2) ≠ 0 := by positivity
      have h2diff : (2 : ℚ) ^ ((p * k) ^ 2 - k ^ 2) ≠ 0 := by positivity
      have hk_q : (k : ℚ) = (p : ℚ) ^ s * (j : ℚ) := by exact_mod_cast hj
      have hpr : (p : ℚ) ^ r = (p : ℚ) * (p : ℚ) ^ s := by rw [pow_succ']
      push_cast
      rw [hpow_eq, hk_q]
      field_simp [hp0, hps0, hj0_q, h2k, h2diff]
      linear_combination -hu_q - (u : ℚ) * hpr
    · rw [if_neg hd, sub_zero]
      simp only [logSeries, PowerSeries.coeff_mk, hm0, ↓reduceIte]
      rw [isPDiv_iff_exists hp]
      refine ⟨1, m * 2 ^ (m ^ 2),
        hp.not_dvd_mul hd (fun h => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h))), ?_⟩
      push_cast; ring

private lemma coeff_pow_isPInt {p : ℕ} (hp : p.Prime) {A : PowerSeries ℚ}
    (hA : ∀ n, IsPInt p (coeff n A)) (d : ℕ) : ∀ n, IsPInt p (coeff n (A ^ d)) := by
  induction d with
  | zero =>
    intro n
    rw [pow_zero, PowerSeries.coeff_one]
    split_ifs
    · exact isPInt_one p hp
    · exact isPInt_zero p hp
  | succ d ih =>
    intro n
    rw [pow_succ, PowerSeries.coeff_mul]
    exact isPInt_sum hp _ _ fun q _ => isPInt_mul hp (ih q.1) (hA q.2)

private lemma coeff_G_isPDiv {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {n : ℕ} (hn : 1 ≤ n) :
    IsPDiv p (coeff n (E (H p))) := by
  rw [coeff_E_eq_sum (constantCoeff_H hp.one_le) n]
  set U : PowerSeries ℚ := ((p : ℚ)⁻¹) • H p
  have hU : ∀ m, IsPInt p (coeff m U) := by
    intro m
    show IsPInt p ((p : ℚ)⁻¹ * coeff m (H p))
    rw [inv_mul_eq_div]
    exact coeff_H_isPDiv hp hp2 m
  have hHU : H p = (p : ℚ) • U := by
    ext m
    show coeff m (H p) = (p : ℚ) * ((p : ℚ)⁻¹ * coeff m (H p))
    have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
    field_simp [hp0]
  apply isPDiv_sum hp
  intro d _
  cases d with
  | zero =>
    rw [pow_zero, PowerSeries.coeff_one, if_neg (by omega), mul_zero]
    exact isPDiv_zero hp
  | succ d =>
    rw [hHU, smul_pow, map_smul, smul_eq_mul]
    have hmul : 1 / ((d + 1).factorial : ℚ) * ((p : ℚ) ^ (d + 1) * coeff n (U ^ (d + 1))) =
        ((p : ℚ) ^ (d + 1) / ((d + 1).factorial : ℚ)) * coeff n (U ^ (d + 1)) := by ring
    rw [hmul]
    exact isPDiv_mul_right hp (isPDiv_prime_pow_div_factorial hp (by omega))
      (coeff_pow_isPInt hp hU (d + 1) n)

private lemma frobenius_trunc {p : ℕ} (hp : p.Prime) (f : ℕ → ℚ) :
    ∀ m : ℕ, (∀ k < m, IsPInt p (f k)) →
      ∀ r : ℕ, IsPDiv p (coeff r ((∑ k ∈ Finset.range m, C (f k) * (X : PowerSeries ℚ) ^ k) ^ p -
        ∑ k ∈ Finset.range m, C ((f k) ^ p) * (X : PowerSeries ℚ) ^ (p * k))) := by
  intro m
  induction m with
  | zero =>
    intro _ r
    simp [zero_pow hp.ne_zero, isPDiv_zero hp]
  | succ m ih =>
    intro hf r
    have hfm : ∀ k < m, IsPInt p (f k) := fun k hk => hf k (by omega)
    have hfm' : IsPInt p (f m) := hf m (by omega)
    set S : PowerSeries ℚ := ∑ k ∈ Finset.range m, C (f k) * (X : PowerSeries ℚ) ^ k
    set T : PowerSeries ℚ := C (f m) * (X : PowerSeries ℚ) ^ m
    have hS_int : ∀ j, IsPInt p (coeff j S) := by
      intro j
      rw [map_sum]
      apply isPInt_sum hp
      intro k hk
      rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
      split_ifs
      · rw [mul_one]; exact hfm k (Finset.mem_range.mp hk)
      · rw [mul_zero]; exact isPInt_zero p hp
    have hT_int : ∀ j, IsPInt p (coeff j T) := by
      intro j
      rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
      split_ifs
      · rw [mul_one]; exact hfm'
      · rw [mul_zero]; exact isPInt_zero p hp
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have hTp : T ^ p = C ((f m) ^ p) * (X : PowerSeries ℚ) ^ (p * m) := by
      simp only [T, mul_pow, ← map_pow, ← pow_mul, mul_comm m p]
    have hbin : (S + T) ^ p = S ^ p + T ^ p +
        ∑ j ∈ Finset.Ico 1 p, S ^ j * T ^ (p - j) * (p.choose j : PowerSeries ℚ) := by
      rw [add_pow]
      have hrange : Finset.range (p + 1) = insert 0 (insert p (Finset.Ico 1 p)) := by
        ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
        have := hp.one_lt; omega
      rw [hrange, Finset.sum_insert (by simp; have := hp.one_lt; omega), Finset.sum_insert (by simp)]
      simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
        Nat.sub_self, Nat.choose_self]
      ring
    have hdiff : (S + T) ^ p - ((∑ k ∈ Finset.range m, C (f k ^ p) * X ^ (p * k)) + C (f m ^ p) * X ^ (p * m)) =
        (S ^ p - ∑ k ∈ Finset.range m, C (f k ^ p) * X ^ (p * k)) +
        ∑ j ∈ Finset.Ico 1 p, S ^ j * T ^ (p - j) * (p.choose j : PowerSeries ℚ) := by
      rw [hbin, hTp]; ring
    rw [hdiff, map_add, map_sum]
    refine isPDiv_add hp (ih hfm r) (isPDiv_sum hp _ _ fun j hj => ?_)
    have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
    have hjp : j < p := (Finset.mem_Ico.mp hj).2
    have hcoeff_mul : coeff r (S ^ j * T ^ (p - j) * (p.choose j : PowerSeries ℚ)) =
        coeff r (S ^ j * T ^ (p - j)) * (p.choose j : ℚ) := by
      rw [show (p.choose j : PowerSeries ℚ) = C (p.choose j : ℚ) by rw [map_natCast],
          mul_comm, PowerSeries.coeff_C_mul, mul_comm]
    rw [hcoeff_mul]
    have hprod_int : IsPInt p (coeff r (S ^ j * T ^ (p - j))) := by
      rw [PowerSeries.coeff_mul]
      exact isPInt_sum hp _ _ fun q _ =>
        isPInt_mul hp (coeff_pow_isPInt hp hS_int j q.1) (coeff_pow_isPInt hp hT_int (p - j) q.2)
    have hch_dvd : p ∣ p.choose j := hp.dvd_choose_self (by omega) hjp
    exact isPDiv_mul_left hp hprod_int (isPDiv_of_nat_dvd hp hch_dvd)

private lemma coeff_expSeries_isPInt {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (n : ℕ) :
    IsPInt p (coeff n expSeries) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
      rw [coeff_zero_eq_constantCoeff, constantCoeff_expSeries]
      exact isPInt_one p hp
    | succ m =>
      set n := m + 1
      have hn : 1 ≤ n := by omega
      -- Functional equation: expSeries ^ p = E (H p) * expSeries.subst (X ^ p)
      have hfunc : expSeries ^ p = E (H p) * expSeries.subst ((X : PowerSeries ℚ) ^ p) := by
        rw [expSeries_eq_E, E_subst_X_pow constantCoeff_logSeries hp.one_le,
            ← E_add (constantCoeff_H hp.one_le) (constantCoeff_subst_X_pow constantCoeff_logSeries hp.one_le)]
        have hsum : H p + logSeries.subst ((X : PowerSeries ℚ) ^ p) = (p : ℚ) • logSeries := by
          unfold H; ring
        rw [hsum, E_nsmul constantCoeff_logSeries p]
      -- Truncate expSeries below n: P = ∑_{k < n} c_k X^k, Q = expSeries - P
      set P : PowerSeries ℚ := ∑ k ∈ Finset.range n, C (coeff k expSeries) * (X : PowerSeries ℚ) ^ k
      set Q : PowerSeries ℚ := expSeries - P
      have hP_coeff : ∀ k, coeff k P = if k < n then coeff k expSeries else 0 := by
        intro k
        rw [map_sum]
        by_cases hk : k < n
        · rw [if_pos hk, Finset.sum_eq_single k]
          · simp [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
          · intro b _ hbk
            rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, if_neg (Ne.symm hbk), mul_zero]
          · intro hk'; exact (hk' (Finset.mem_range.mpr hk)).elim
        · rw [if_neg hk]
          apply Finset.sum_eq_zero
          intro b hb
          have hbn : b < n := Finset.mem_range.mp hb
          rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, if_neg (by omega), mul_zero]
      have hQ_lt : ∀ k < n, coeff k Q = 0 := by
        intro k hk; simp [Q, hP_coeff k, hk]
      have hQn : coeff n Q = coeff n expSeries := by
        simp [Q, hP_coeff n]
      have hP0 : constantCoeff P = 1 := by
        rw [← coeff_zero_eq_constantCoeff, hP_coeff 0, if_pos (by omega),
            coeff_zero_eq_constantCoeff, constantCoeff_expSeries]
      -- Show coeff n (Q ^ j) = 0 for all k < j * n
      have hQpow_zero : ∀ j k, k < j * n → coeff k (Q ^ j) = 0 := by
        intro j
        induction j with
        | zero => intro k hk; omega
        | succ j ihj =>
          intro k hk
          rw [pow_succ, PowerSeries.coeff_mul]
          apply Finset.sum_eq_zero
          intro q hq
          have hqs : q.1 + q.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hq
          by_cases hq2 : q.2 < n
          · rw [hQ_lt q.2 hq2, mul_zero]
          · have hq1 : q.1 < j * n := by nlinarith
            rw [ihj q.1 hq1, zero_mul]
      -- Compute coeff n (expSeries ^ p) = coeff n (P ^ p) + p * coeff n expSeries
      have hpow_split : coeff n (expSeries ^ p) = coeff n (P ^ p) + (p : ℚ) * coeff n expSeries := by
        have hexp_eq : expSeries = P + Q := by simp [Q]
        conv_lhs => rw [hexp_eq]
        rw [add_pow, map_sum]
        have hrange : Finset.range (p + 1) = insert p (insert (p - 1) (Finset.range (p - 1))) := by
          ext j; simp only [Finset.mem_range, Finset.mem_insert]
          have := hp.two_le; omega
        rw [hrange, Finset.sum_insert (by simp; have := hp.two_le; omega),
            Finset.sum_insert (by simp)]
        have htail : ∑ j ∈ Finset.range (p - 1), coeff n (P ^ j * Q ^ (p - j) * (p.choose j : PowerSeries ℚ)) = 0 := by
          apply Finset.sum_eq_zero
          intro j hj
          have hjp : j < p - 1 := Finset.mem_range.mp hj
          have hge2 : 2 ≤ p - j := by omega
          rw [show (p.choose j : PowerSeries ℚ) = C (p.choose j : ℚ) by rw [map_natCast],
              mul_comm, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul]
          have hzero : ∑ q ∈ Finset.HasAntidiagonal.antidiagonal n, coeff q.1 (P ^ j) * coeff q.2 (Q ^ (p - j)) = 0 := by
            apply Finset.sum_eq_zero
            intro q hq
            have hqs : q.1 + q.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hq
            have hq2_lt : q.2 < (p - j) * n := by nlinarith
            rw [hQpow_zero (p - j) q.2 hq2_lt, mul_zero]
          rw [hzero, mul_zero]
        rw [htail, add_zero]
        have hterm1 : coeff n (P ^ p * Q ^ (p - p) * (p.choose p : PowerSeries ℚ)) = coeff n (P ^ p) := by
          simp
        have hterm2 : coeff n (P ^ (p - 1) * Q ^ (p - (p - 1)) * (p.choose (p - 1) : PowerSeries ℚ)) =
            (p : ℚ) * coeff n expSeries := by
          have hp1 : p - (p - 1) = 1 := by have := hp.two_le; omega
          have hch : p.choose (p - 1) = p := by
            rw [Nat.choose_symm (by have := hp.two_le; omega), Nat.choose_one_right]
          rw [hp1, pow_one, hch, show (p : PowerSeries ℚ) = C (p : ℚ) by rw [map_natCast],
              mul_comm, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul]
          rw [Finset.sum_eq_single (0, n)]
          · rw [coeff_zero_eq_constantCoeff, map_pow, hP0, one_pow, one_mul, hQn]
          · intro q hq hqne
            have hqs : q.1 + q.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hq
            have hq2_lt : q.2 < n := by
              by_contra hge
              have hq2 : q.2 = n := by omega
              have hq1 : q.1 = 0 := by omega
              exact hqne (Prod.ext hq1 hq2)
            rw [hQ_lt q.2 hq2_lt, mul_zero]
          · intro hmem; exact (hmem (Finset.HasAntidiagonal.mem_antidiagonal.mpr (zero_add n))).elim
        rw [hterm1, hterm2]
      -- Hence p * c_n = coeff n (E (H p) * expSeries(X^p)) - coeff n (P ^ p)
      have hpcn : (p : ℚ) * coeff n expSeries =
          coeff n (E (H p) * expSeries.subst ((X : PowerSeries ℚ) ^ p)) - coeff n (P ^ p) := by
        rw [← hfunc, hpow_split]; ring
      apply isPInt_of_mul_p_isPDiv hp
      rw [hpcn]
      -- Compare both sides with ∑_{k < n} (c_k)^p X^(pk) using Frobenius!
      set FrobSum : PowerSeries ℚ :=
        ∑ k ∈ Finset.range n, C ((coeff k expSeries) ^ p) * (X : PowerSeries ℚ) ^ (p * k)
      have hfrob : IsPDiv p (coeff n (P ^ p - FrobSum)) :=
        frobenius_trunc hp (fun k => coeff k expSeries) n ih n
      have hFrob_coeff : coeff n FrobSum =
          if p ∣ n then (coeff (n / p) expSeries) ^ p else 0 := by
        rw [map_sum]
        by_cases hd : p ∣ n
        · rw [if_pos hd]
          rcases hd with ⟨j, hj⟩
          have hjn : j < n := by
            have hp2' := hp.two_le
            have hjpos : 1 ≤ j := by
              by_contra h0
              have : j = 0 := by omega
              subst this; simp at hj
            nlinarith
          have hj_mem : j ∈ Finset.range n := Finset.mem_range.mpr hjn
          rw [show n / p = j by rw [hj, Nat.mul_div_cancel_left j hp.pos], Finset.sum_eq_single j]
          · rw [hj, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, if_pos rfl, mul_one]
          · intro b _ hbj
            have hne : n ≠ p * b := by
              rw [hj]; exact fun h => hbj (mul_left_cancel₀ hp.ne_zero h).symm
            rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, if_neg hne, mul_zero]
          · intro hj'; exact (hj' hj_mem).elim
        · rw [if_neg hd]
          apply Finset.sum_eq_zero
          intro b _
          have hne : n ≠ p * b := fun h => hd ⟨b, h⟩
          rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, if_neg hne, mul_zero]
      -- Expand coeff n (E (H p) * expSeries.subst (X ^ p))
      have hRHS_split : IsPDiv p (coeff n (E (H p) * expSeries.subst ((X : PowerSeries ℚ) ^ p)) -
          coeff n FrobSum) := by
        rw [PowerSeries.coeff_mul]
        have hdiag : ∑ q ∈ Finset.HasAntidiagonal.antidiagonal n,
              coeff q.1 (E (H p)) * coeff q.2 (expSeries.subst ((X : PowerSeries ℚ) ^ p)) =
            coeff 0 (E (H p)) * coeff n (expSeries.subst ((X : PowerSeries ℚ) ^ p)) +
            ∑ q ∈ (Finset.HasAntidiagonal.antidiagonal n).erase (0, n),
              coeff q.1 (E (H p)) * coeff q.2 (expSeries.subst ((X : PowerSeries ℚ) ^ p)) := by
          have hmem : (0, n) ∈ Finset.HasAntidiagonal.antidiagonal n :=
            Finset.HasAntidiagonal.mem_antidiagonal.mpr (zero_add n)
          exact (Finset.add_sum_erase _ _ hmem).symm
        rw [hdiag, coeff_zero_eq_constantCoeff, constantCoeff_E (constantCoeff_H hp.one_le), one_mul]
        have hrest : IsPDiv p (∑ q ∈ (Finset.HasAntidiagonal.antidiagonal n).erase (0, n),
            coeff q.1 (E (H p)) * coeff q.2 (expSeries.subst ((X : PowerSeries ℚ) ^ p))) := by
          apply isPDiv_sum hp
          intro q hq
          have hq_ne : q ≠ (0, n) := (Finset.mem_erase.mp hq).1
          have hqs : q.1 + q.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_erase.mp hq).2
          have hq1_pos : 1 ≤ q.1 := by
            by_contra h0
            have h1 : q.1 = 0 := by omega
            have h2 : q.2 = n := by omega
            exact hq_ne (Prod.ext h1 h2)
          refine isPDiv_mul_right hp (coeff_G_isPDiv hp hp2 hq1_pos) ?_
          rw [coeff_subst_X_pow hp.one_le]
          split_ifs with hd
          · have hlt : q.2 / p < n := by
              have : q.2 / p ≤ q.2 := Nat.div_le_self _ _
              omega
            exact ih (q.2 / p) hlt
          · exact isPInt_zero p hp
        have hlead : IsPDiv p (coeff n (expSeries.subst ((X : PowerSeries ℚ) ^ p)) - coeff n FrobSum) := by
          rw [coeff_subst_X_pow hp.one_le, hFrob_coeff]
          by_cases hd : p ∣ n
          · rw [if_pos hd, if_pos hd]
            have hlt : n / p < n := Nat.div_lt_self hn hp.one_lt
            have hflt := isPInt_pow_prime_sub_self hp (ih (n / p) hlt)
            simpa [neg_sub] using isPDiv_neg hp hflt
          · rw [if_neg hd, if_neg hd, sub_self]
            exact isPDiv_zero hp
        rw [show coeff n (expSeries.subst ((X : PowerSeries ℚ) ^ p)) +
              (∑ q ∈ (Finset.HasAntidiagonal.antidiagonal n).erase (0, n),
                coeff q.1 (E (H p)) * coeff q.2 (expSeries.subst ((X : PowerSeries ℚ) ^ p))) -
              coeff n FrobSum =
            (coeff n (expSeries.subst ((X : PowerSeries ℚ) ^ p)) - coeff n FrobSum) +
              ∑ q ∈ (Finset.HasAntidiagonal.antidiagonal n).erase (0, n),
                coeff q.1 (E (H p)) * coeff q.2 (expSeries.subst ((X : PowerSeries ℚ) ^ p)) by ring]
        exact isPDiv_add hp hlead hrest
      have hfinal : coeff n (E (H p) * expSeries.subst ((X : PowerSeries ℚ) ^ p)) - coeff n (P ^ p) =
          (coeff n (E (H p) * expSeries.subst ((X : PowerSeries ℚ) ^ p)) - coeff n FrobSum) -
          coeff n (P ^ p - FrobSum) := by
        rw [map_sub]; ring
      rw [hfinal]
      exact isPDiv_sub hp hRHS_split hfrob

/-! ### Part 3: Exact 2-adic Valuation via Strong Induction -/

private lemma padicValNat_two_lt {k : ℕ} (hk : 1 ≤ k) : padicValNat 2 k < k := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h1 : 2 ^ padicValNat 2 k ≤ k := Nat.le_of_dvd (by omega) pow_padicValNat_dvd
  have h2_all : ∀ t : ℕ, t < 2 ^ t := by
    intro t
    induction t with
    | zero => norm_num
    | succ m ih => rw [pow_succ]; omega
  exact (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp (lt_of_le_of_lt h1 (h2_all k))

private lemma coeff_expSeries_two_adic (n : ℕ) (hn : 1 ≤ n) :
    ∃ (a : ℤ) (b : ℕ), ¬ 2 ∣ a.natAbs ∧ ¬ 2 ∣ b ∧
      coeff n expSeries = (a : ℚ) / ((b : ℚ) * (2 : ℚ) ^ (n ^ 2 + padicValNat 2 n)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hrec := expSeries_rec n hn
    -- Multiply recurrence by 2^(n^2):
    -- n * 2^(n^2) * c_n = 1 + ∑_{m ∈ Ico 1 n} 2^(n^2 - m^2) * c(n - m)
    have hIcc : Finset.Icc 1 n = insert n (Finset.Ico 1 n) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hIcc, Finset.sum_insert (by simp), Nat.sub_self, coeff_zero_eq_constantCoeff,
        constantCoeff_expSeries] at hrec
    have hscale : (n : ℚ) * ((2 : ℚ) ^ (n ^ 2) * coeff n expSeries) =
        1 + ∑ m ∈ Finset.Ico 1 n, (2 : ℚ) ^ (n ^ 2 - m ^ 2) * coeff (n - m) expSeries := by
      have h2pos : (2 : ℚ) ^ (n ^ 2) ≠ 0 := by positivity
      calc (n : ℚ) * ((2 : ℚ) ^ (n ^ 2) * coeff n expSeries)
          = (2 : ℚ) ^ (n ^ 2) * ((n : ℚ) * coeff n expSeries) := by ring
        _ = (2 : ℚ) ^ (n ^ 2) * (1 / (2 : ℚ) ^ (n ^ 2) +
              ∑ m ∈ Finset.Ico 1 n, coeff (n - m) expSeries / (2 : ℚ) ^ (m ^ 2)) := by rw [hrec]
        _ = 1 + ∑ m ∈ Finset.Ico 1 n, (2 : ℚ) ^ (n ^ 2) * (coeff (n - m) expSeries / (2 : ℚ) ^ (m ^ 2)) := by
              rw [mul_add, mul_one_div_cancel h2pos, Finset.mul_sum]
        _ = 1 + ∑ m ∈ Finset.Ico 1 n, (2 : ℚ) ^ (n ^ 2 - m ^ 2) * coeff (n - m) expSeries := by
              congr 1
              refine Finset.sum_congr rfl fun m hm => ?_
              have hmn : m < n := (Finset.mem_Ico.mp hm).2
              have hsq : m ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left (by omega) 2
              have hpow : (2 : ℚ) ^ (n ^ 2) = (2 : ℚ) ^ (n ^ 2 - m ^ 2) * (2 : ℚ) ^ (m ^ 2) := by
                rw [← pow_add, Nat.sub_add_cancel hsq]
              have h2m : (2 : ℚ) ^ (m ^ 2) ≠ 0 := by positivity
              rw [hpow]; field_simp [h2m]
    -- Every term in the sum is IsPDiv 2!
    have hsum_even : IsPDiv 2 (∑ m ∈ Finset.Ico 1 n, (2 : ℚ) ^ (n ^ 2 - m ^ 2) * coeff (n - m) expSeries) := by
      apply isPDiv_sum Nat.prime_two
      intro m hm
      have hm1 : 1 ≤ m := (Finset.mem_Ico.mp hm).1
      have hmn : m < n := (Finset.mem_Ico.mp hm).2
      set k := n - m
      have hk1 : 1 ≤ k := by omega
      have hkn : k < n := by omega
      rcases ih k hkn hk1 with ⟨ak, bk, _, hbk, hck⟩
      have hvk_lt : padicValNat 2 k < k := padicValNat_two_lt hk1
      have hexp_ge : k ^ 2 + padicValNat 2 k + 1 ≤ n ^ 2 - m ^ 2 := by
        have hnm : n = k + m := by omega
        have h1 : m ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left (by omega) 2
        have h2 : n ^ 2 - m ^ 2 = k ^ 2 + 2 * k * m := by
          zify [h1]; rw [hnm]; push_cast; ring
        have hkm : k ≤ k * m := Nat.le_mul_of_pos_right k (by omega)
        have hkm2 : 2 * k * m = 2 * (k * m) := by ring
        omega
      rw [hck, isPDiv_iff_exists Nat.prime_two]
      refine ⟨ak * (2 : ℤ) ^ (n ^ 2 - m ^ 2 - (k ^ 2 + padicValNat 2 k + 1)), bk, hbk, ?_⟩
      have hbk0 : (bk : ℚ) ≠ 0 := by exact_mod_cast (fun h => hbk (by rw [h]; exact dvd_zero 2))
      have h2k0 : (2 : ℚ) ^ (k ^ 2 + padicValNat 2 k) ≠ 0 := by positivity
      have hsplit : (2 : ℚ) ^ (n ^ 2 - m ^ 2) =
          (2 : ℚ) ^ (k ^ 2 + padicValNat 2 k) *
            ((2 : ℚ) * (2 : ℚ) ^ (n ^ 2 - m ^ 2 - (k ^ 2 + padicValNat 2 k + 1))) := by
        rw [← pow_succ', ← pow_add, show k ^ 2 + padicValNat 2 k + (n ^ 2 - m ^ 2 - (k ^ 2 + padicValNat 2 k + 1) + 1) = n ^ 2 - m ^ 2 by omega]
      rw [hsplit]
      push_cast
      field_simp [hbk0, h2k0]
    -- Write the sum as 2 * s / t with ¬ 2 ∣ t
    rw [isPDiv_iff_exists Nat.prime_two] at hsum_even
    rcases hsum_even with ⟨s, t, ht_odd, hsum_eq⟩
    -- Write n = 2^v * w with ¬ 2 ∣ w
    set v := padicValNat 2 n
    rcases (pow_padicValNat_dvd : 2 ^ v ∣ n) with ⟨w, hw⟩
    have hw_odd : ¬ 2 ∣ w := by
      intro h2w
      rcases h2w with ⟨w', rfl⟩
      have hdvd' : 2 ^ (v + 1) ∣ n := ⟨w', by rw [hw, pow_succ]; ring⟩
      have hle := (padicValNat_dvd_iff_le (by omega : n ≠ 0)).mp hdvd'
      omega
    refine ⟨(t : ℤ) + 2 * s, w * t, ?_, Nat.prime_two.not_dvd_mul hw_odd ht_odd, ?_⟩
    · -- ¬ 2 ∣ ((t : ℤ) + 2 * s).natAbs
      intro hd
      have hd_int : (2 : ℤ) ∣ (t : ℤ) + 2 * s := Int.natCast_dvd.mpr hd
      have hd_t : (2 : ℤ) ∣ (t : ℤ) := (dvd_add_left (dvd_mul_right 2 s)).mp hd_int
      exact ht_odd (Int.ofNat_dvd.mp hd_t)
    · have ht0 : (t : ℚ) ≠ 0 := by exact_mod_cast (fun h => ht_odd (by rw [h]; exact dvd_zero 2))
      have hw0 : (w : ℚ) ≠ 0 := by exact_mod_cast (fun h => hw_odd (by rw [h]; exact dvd_zero 2))
      have hn0 : (n : ℚ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
      have h2n2 : (2 : ℚ) ^ (n ^ 2) ≠ 0 := by positivity
      have h2v : (2 : ℚ) ^ v ≠ 0 := by positivity
      have hn_q : (n : ℚ) = (2 : ℚ) ^ v * (w : ℚ) := by exact_mod_cast hw
      rw [hsum_eq] at hscale
      push_cast at hscale
      have hrhs : (1 : ℚ) + 2 * (s : ℚ) / (t : ℚ) = ((t : ℚ) + 2 * (s : ℚ)) / (t : ℚ) := by
        field_simp [ht0]
      rw [hrhs] at hscale
      rw [pow_add, Nat.cast_mul, Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat]
      field_simp [ht0, hw0, h2n2, h2v]
      rw [hn_q] at hscale
      have hscale' : ((2 : ℚ) ^ v * (w : ℚ)) * ((2 : ℚ) ^ (n ^ 2) * coeff n expSeries) * (t : ℚ) =
          (t : ℚ) + 2 * (s : ℚ) := by
        have := congrArg (· * (t : ℚ)) hscale
        rwa [div_mul_cancel₀ _ ht0] at this
      linear_combination hscale'

/-! ### Part 4: Combining Odd-Prime Integrality and Exact 2-adic Valuation -/

theorem proof_main : ∀ n : ℕ, 1 ≤ n →
    (coeff n expSeries).den = 2 ^ (n ^ 2) * A006519 n := by
  intro n hn
  set q := coeff n expSeries
  set e := n ^ 2 + padicValNat 2 n
  rcases coeff_expSeries_two_adic n hn with ⟨a, b, ha_odd, hb_odd, hq_eq⟩
  have hbn : b ≠ 0 := fun h => hb_odd (by rw [h]; exact dvd_zero 2)
  have hcross : q.num * ((b * 2 ^ e : ℕ) : ℤ) = a * (q.den : ℤ) := by
    have h1 : (q.num : ℚ) / (q.den : ℚ) = (a : ℚ) / ((b : ℚ) * (2 : ℚ) ^ e) := by
      rw [Rat.num_div_den]; exact hq_eq
    have hd0 : (q.den : ℚ) ≠ 0 := by positivity
    have hb0 : (b : ℚ) ≠ 0 := by exact_mod_cast hbn
    have h2e0 : (2 : ℚ) ^ e ≠ 0 := by positivity
    have h2 : (q.num : ℚ) * ((b : ℚ) * (2 : ℚ) ^ e) = (a : ℚ) * (q.den : ℚ) := by
      field_simp [hd0, hb0, h2e0] at h1; linarith
    exact_mod_cast h2
  have hnat : q.num.natAbs * (b * 2 ^ e) = a.natAbs * q.den := by
    have := congrArg Int.natAbs hcross
    simpa [Int.natAbs_mul] using this
  -- 1. q.den ∣ b * 2 ^ e (using Coprime q.num.natAbs q.den)
  have hden_dvd : q.den ∣ b * 2 ^ e :=
    q.reduced.symm.dvd_of_dvd_mul_left ⟨a.natAbs, by linarith⟩
  -- 2. 2 ^ e ∣ q.den (using ¬ 2 ∣ a.natAbs)
  have h2e_dvd : 2 ^ e ∣ q.den := by
    have hcop : Nat.Coprime (2 ^ e) a.natAbs :=
      ((Nat.prime_two.coprime_iff_not_dvd).mpr ha_odd).pow_left e
    exact hcop.dvd_of_dvd_mul_left ⟨q.num.natAbs * b, by linarith⟩
  -- 3. Every prime factor of q.den is 2 (from Part 2)
  have hno_odd_prime : ∀ p : ℕ, p.Prime → p ∣ q.den → p = 2 := by
    intro p hp hd
    by_contra hp2
    exact coeff_expSeries_isPInt hp hp2 n hd
  -- 4. Therefore q.den ∣ 2 ^ e
  have hden_dvd_2e : q.den ∣ 2 ^ e := by
    have hcop : Nat.Coprime q.den b := by
      rw [Nat.coprime_iff_gcd_eq_one]
      by_contra hne
      have hp := Nat.minFac_prime hne
      have hpdvd : Nat.minFac (Nat.gcd q.den b) ∣ Nat.gcd q.den b := Nat.minFac_dvd _
      have hp_den : Nat.minFac (Nat.gcd q.den b) ∣ q.den := dvd_trans hpdvd (Nat.gcd_dvd_left _ _)
      have hp_b : Nat.minFac (Nat.gcd q.den b) ∣ b := dvd_trans hpdvd (Nat.gcd_dvd_right _ _)
      have hp2 : Nat.minFac (Nat.gcd q.den b) = 2 := hno_odd_prime _ hp hp_den
      exact hb_odd (hp2 ▸ hp_b)
    exact hcop.dvd_of_dvd_mul_left hden_dvd
  have heq : q.den = 2 ^ e := Nat.dvd_antisymm hden_dvd_2e h2e_dvd
  rw [heq, pow_add]; rfl

end OMA.S_oeis_a174490.Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a174490.main :=
  OMA.S_oeis_a174490.Proof.proof_main
