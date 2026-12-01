import FormalConjectures.OEIS.«232616»

/-!
# Prime right exponents in Sun's minus-sign equation

In Sun's Conjecture 1.2, a solution with right exponent `m` gives a solution
with right exponent `m.minFac`. The gap between consecutive powers rules out
any common divisor of the exponents. At each prime dividing `x`, the valuation
of `n` equals that of the right-hand power.

Credit: @BulletproofXXII. The earlier reduction by @Andyi955 separates the two
implications. The even-square subreduction (#60070) uses a related power gap.
-/

namespace OMA.R_OeisA232616_conjecture_2_R2

private theorem twice_le_two_pow (j : ℕ) (hj : 0 < j) : 2 * j ≤ 2 ^ j := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases hzero : j = 0
    · subst j
      decide
    · have h := ih (by omega)
      rw [pow_succ]
      omega

private theorem gap_no_shared_exponent {x z n p : ℕ} (hx : 1 < x)
    (hz : 1 < z) (hn : 1 < n) (hp : 2 ≤ p) (he : x ^ n - n = z ^ p) :
    ¬ p ∣ n := by
  rintro ⟨a, ha⟩
  have haPos : 0 < a := by
    by_contra! h
    have : a = 0 := by omega
    simp [this] at ha
    omega
  have hzPos : 0 < z ^ p := pow_pos (by omega) _
  have hsum : z ^ p + n = (x ^ a) ^ p := by
    rw [← pow_mul, mul_comm a p, ← ha]
    omega
  have hlt : z < x ^ a := by
    by_contra! h
    have := Nat.pow_le_pow_left h p
    omega
  obtain ⟨s, rfl⟩ : ∃ s : ℕ, p = s + 2 := ⟨p - 2, by omega⟩
  have hpow : z ^ (s + 1) < (x ^ a) ^ (s + 1) :=
    Nat.pow_lt_pow_left hlt (by omega)
  have hmul := Nat.mul_lt_mul_of_pos_right hpow (by omega : 0 < z)
  have hsucc : (z + 1) * (x ^ a) ^ (s + 1) ≤ (x ^ a) ^ (s + 2) := by
    rw [show s + 2 = (s + 1) + 1 by omega, pow_succ (x ^ a) (s + 1),
      mul_comm (z + 1)]
    exact Nat.mul_le_mul_left _ (by omega)
  have hgap : z ^ (s + 2) + (x ^ a) ^ (s + 1) < (x ^ a) ^ (s + 2) := by
    calc
      _ = z ^ (s + 1) * z + (x ^ a) ^ (s + 1) := by
        rw [show s + 2 = (s + 1) + 1 by omega, pow_succ z (s + 1)]
      _ < (x ^ a) ^ (s + 1) * z + (x ^ a) ^ (s + 1) := Nat.add_lt_add_right hmul _
      _ = (z + 1) * (x ^ a) ^ (s + 1) := by ring
      _ ≤ _ := hsucc
  have halow : (s + 2) * a ≤ 2 * (a * (s + 1)) := by
    calc
      _ ≤ (2 * (s + 1)) * a := Nat.mul_le_mul_right a (by omega)
      _ = _ := by ring
  have hbound : n ≤ (x ^ a) ^ (s + 1) := by
    calc
      n = (s + 2) * a := ha
      _ ≤ 2 * (a * (s + 1)) := halow
      _ ≤ 2 ^ (a * (s + 1)) := twice_le_two_pow _ (Nat.mul_pos haPos (by omega))
      _ ≤ x ^ (a * (s + 1)) := Nat.pow_le_pow_left (by omega) _
      _ = _ := pow_mul _ _ _
  omega

private theorem common_prime_valuation {x z n p q : ℕ} (hz : 1 < z)
    (hn : 1 < n) (he : x ^ n - n = z ^ p) (hq : q.Prime) (hqx : q ∣ x) :
    n.factorization q = p * z.factorization q := by
  have hzPos : 0 < z ^ p := pow_pos (by omega) _
  have hsum : x ^ n = z ^ p + n := by omega
  let v := n.factorization q
  have hvl : v < n := Nat.factorization_lt q (by omega)
  have hqsum : q ^ (v + 1) ∣ z ^ p + n := hsum ▸
    pow_dvd_pow_of_dvd_of_le hqx (by omega : v + 1 ≤ n)
  have hqn : q ^ v ∣ n := (hq.pow_dvd_iff_le_factorization (by omega)).2 le_rfl
  have hqlow : q ^ v ∣ z ^ p := (Nat.dvd_add_iff_left hqn).2 <|
    (pow_dvd_pow q (Nat.le_succ v)).trans hqsum
  have hqhigh : ¬ q ^ (v + 1) ∣ z ^ p := by
    intro h
    have hq' := (Nat.dvd_add_iff_right h).2 hqsum
    have hv := (hq.pow_dvd_iff_le_factorization (by omega)).1 hq'
    change v + 1 ≤ v at hv
    omega
  have ha := (hq.pow_dvd_iff_le_factorization (ne_of_gt hzPos)).1 hqlow
  have hb := mt (hq.pow_dvd_iff_le_factorization (ne_of_gt hzPos)).2 hqhigh
  have heq : v = (z ^ p).factorization q := by omega
  rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at heq
  exact heq

private theorem prime_base_power {y a z : ℕ} (hy : 1 < y) (ha : 0 < a)
    (hz : z.Prime) (he : y ^ a = z) : y = z ∧ a = 1 := by
  have hdvd : y ∣ z := he ▸ dvd_pow_self y (by omega : a ≠ 0)
  have hey : y = z := (hz.eq_one_or_self_of_dvd y hdvd).resolve_left (by omega)
  refine ⟨hey, ?_⟩
  by_contra! h
  have hgt : y ^ 1 < y ^ a := Nat.pow_lt_pow_right hy (by omega)
  rw [pow_one, he, hey] at hgt
  exact (Nat.lt_irrefl _ hgt)

/-- The square case with odd `n` and a valuation constraint at prime factors of `x`. -/
def H1 : Prop :=
  ∀ (x z n : ℕ), 1 < x → 1 < z → 1 < n → ¬ 2 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ x → n.factorization q = 2 * z.factorization q) →
    x ^ n - n = z ^ 2 → x = 2 ∧ n = 7 ∧ z = 11

/-- The cube case with `3` coprime to `n` and a valuation constraint at prime factors of `x`. -/
def H2 : Prop :=
  ∀ (x z n : ℕ), 1 < x → 1 < z → 1 < n → ¬ 3 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ x → n.factorization q = 3 * z.factorization q) →
    x ^ n - n = z ^ 3 → x = 2 ∧ n = 5 ∧ z = 3

/-- The equation cannot hold with a prime exponent of at least five under the
coprime-exponent and valuation conditions. -/
def H3 : Prop :=
  ∀ (x z n p : ℕ), 1 < x → 1 < z → 1 < n → p.Prime → 5 ≤ p → ¬ p ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ x → n.factorization q = p * z.factorization q) →
    x ^ n - n ≠ z ^ p

theorem main : H1 → H2 → H3 → type_of% @OeisA232616.conjecture_2 := by
  intro square cube large x y n m hx hy hn hm
  constructor
  · intro he
    let p := m.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    obtain ⟨a, ha⟩ : p ∣ m := Nat.minFac_dvd m
    have haPos : 0 < a := by
      by_contra! h
      have : a = 0 := by omega
      simp [this] at ha
      omega
    have hya : 1 < y ^ a := Nat.one_lt_pow (by omega) hy
    have hsub : x ^ n - n = (y ^ a) ^ p := by
      rw [← pow_mul, mul_comm a p, ← ha]
      exact he
    have hcop := gap_no_shared_exponent hx hya hn hp.two_le hsub
    have hpow : ∀ q : ℕ, q.Prime → q ∣ x → n.factorization q = p * (y ^ a).factorization q :=
      fun _ hq hqx => common_prime_valuation hya hn hsub hq hqx
    by_cases h2 : p = 2
    · obtain ⟨hx', hn', hbase⟩ := square x (y ^ a) n hx hya hn (h2 ▸ hcop)
        (h2 ▸ hpow) (h2 ▸ hsub)
      obtain ⟨hy', ha'⟩ := prime_base_power hy haPos (by decide : Nat.Prime 11) hbase
      exact Or.inr ⟨hx', hn', hy', by rw [ha, ha', h2]⟩
    · by_cases h3 : p = 3
      · obtain ⟨hx', hn', hbase⟩ := cube x (y ^ a) n hx hya hn (h3 ▸ hcop)
          (h3 ▸ hpow) (h3 ▸ hsub)
        obtain ⟨hy', ha'⟩ := prime_base_power hy haPos (by decide : Nat.Prime 3) hbase
        exact Or.inl ⟨hx', hn', hy', by rw [ha, ha', h3]⟩
      · have hfive : 5 ≤ p := by
          have ht := hp.two_le
          have h4 : p ≠ 4 := fun h => (by decide : ¬ Nat.Prime 4) (h ▸ hp)
          omega
        exact (large x (y ^ a) n p hx hya hn hp hfive hcop hpow hsub).elim
  · rintro (⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩) <;> decide

end OMA.R_OeisA232616_conjecture_2_R2
