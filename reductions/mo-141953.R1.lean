import OMAStatements.S_mo_141953

/-!
# On the prime divisors of two numbers

A counterexample to BHZ's question must have a common odd prime divisor of
the two squares plus one. At least one whole prime power fails to divide the
opposite square plus one. Given one prime power and the opposite prime base,
the multiplicative order modulo the radical of the first square minus one
determines the opposite exponent.

BHZ posed the problem at https://mathoverflow.net/questions/141953.
The Vieta descent also appears in Johan Commelin's mathlib file
`Archive.Imo.Imo1988Q6`. Cosgrave and Dilcher studied the reciprocal
congruences for prime pairs in Fibonacci Quarterly 51 (2013), Theorem 1(c).
-/

namespace OMA.R_mo_141953_R1

/-- A prime seed and a proper-power partner. The minus support fixes the partner
exponent. A shared odd factor and failure of divisibility by the whole partner
are necessary for the two supports to agree. -/
def H1 : Prop :=
  ∀ p r : ℕ, p.Prime → r.Prime → p % 4 = 1 → r % 4 = 1 → r ∣ p ^ 2 + 1 →
    let S := (p ^ 2 - 1).primeFactors
    let b := orderOf (r : ZMod (∏ t ∈ S, t)) / 2
    let y := r ^ b
    1 < b → p ∣ y ^ 2 + 1 → ¬ y ∣ p ^ 2 + 1 →
      2 < (p ^ 2 + 1).gcd (y ^ 2 + 1) →
      S = (y ^ 2 - 1).primeFactors →
      insert p (p ^ 2 + 1).primeFactors ≠ insert r (y ^ 2 + 1).primeFactors

/-- Two proper powers, oriented so the whole seed fails to divide the opposite
square plus one. Each prime divisor of the seed's square plus one supplies
at most one partner exponent. -/
def H2 : Prop :=
  ∀ p a r : ℕ, p.Prime → r.Prime → p % 4 = 1 → r % 4 = 1 → 1 < a →
    let x := p ^ a
    let S := (x ^ 2 - 1).primeFactors
    let b := orderOf (r : ZMod (∏ t ∈ S, t)) / 2
    let y := r ^ b
    r ∣ x ^ 2 + 1 → 1 < b → p ∣ y ^ 2 + 1 → ¬ x ∣ y ^ 2 + 1 →
      2 < (x ^ 2 + 1).gcd (y ^ 2 + 1) →
      S = (y ^ 2 - 1).primeFactors →
      insert p (x ^ 2 + 1).primeFactors ≠ insert r (y ^ 2 + 1).primeFactors

/-- Descent on the larger coordinate fixes the integral quotient at three. -/
theorem vieta_quotient (y : ℕ) : ∀ x k : ℕ, x ≤ y →
    x ^ 2 + y ^ 2 + 1 = k * x * y → k = 3 := by
  induction y using Nat.strong_induction_on with
  | h y ih =>
    intro x k hxy h
    have hx0 : 0 < x := by
      by_contra! h0
      have : x = 0 := by omega
      simp [this] at h
    by_cases h1 : x = 1
    · subst x
      simp only [one_pow, mul_one] at h
      have hd : y ∣ y ^ 2 + 2 := by
        rw [show y ^ 2 + 2 = 1 + y ^ 2 + 1 by omega, h]
        exact dvd_mul_left _ _
      have hy : y ∣ 2 := (Nat.dvd_add_right (dvd_pow_self y (by decide : 2 ≠ 0))).mp hd
      rcases (Nat.dvd_prime Nat.prime_two).mp hy with rfl | rfl <;> omega
    have hx : 2 ≤ x := by omega
    have hk : 3 ≤ k := by
      by_contra! hk'
      have hk'' := Nat.mul_le_mul_right (x * y) (show k ≤ 2 by omega)
      nlinarith [sq_nonneg ((x : ℤ) - (y : ℤ))]
    have hlt : x < y := by
      by_contra! hn
      have he : y = x := by omega
      subst y
      have hge := Nat.mul_le_mul_right (x * x) hk
      nlinarith [Nat.mul_le_mul hx hx]
    have hy : y ≤ k * x := by
      by_contra! hlt'
      have := Nat.mul_le_mul_right y (show k * x ≤ y by omega)
      nlinarith
    let z := k * x - y
    have hsum : z + y = k * x := Nat.sub_add_cancel hy
    have hprod : z * y = x ^ 2 + 1 := by
      nlinarith [congrArg (fun u : ℕ => u * y) hsum]
    have hzx : z ≤ x := by
      by_contra! hlarge
      have hm := Nat.mul_le_mul (show x + 1 ≤ z by omega) (show x + 1 ≤ y by omega)
      nlinarith
    apply ih x hlt z k hzx
    nlinarith [congrArg (fun u : ℕ => u * z) hsum]

/-- Mutual divisibility by the whole numbers forces the Vieta quotient to be three. -/
theorem reciprocal_square_equation {x y : ℕ} (hx : x ∣ y ^ 2 + 1) (hy : y ∣ x ^ 2 + 1) :
    x ^ 2 + y ^ 2 + 1 = 3 * x * y := by
  have hd := Nat.mul_dvd_mul hy hx
  rw [show (x ^ 2 + 1) * (y ^ 2 + 1) = y * x * (y * x) + (x ^ 2 + y ^ 2 + 1) by ring] at hd
  obtain ⟨k, hk⟩ := (Nat.dvd_add_right (dvd_mul_right (y * x) (y * x))).mp hd
  have he : x ^ 2 + y ^ 2 + 1 = k * x * y := by rw [hk]; ring
  have hk3 : k = 3 := by
    rcases le_total x y with h | h
    · exact vieta_quotient y x k h he
    · apply vieta_quotient x y k h
      calc
        y ^ 2 + x ^ 2 + 1 = x ^ 2 + y ^ 2 + 1 := by ring
        _ = k * x * y := he
        _ = k * y * x := by ring
  simpa [hk3] using he

/-- On the Vieta conic, every common prime divisor of the two squares plus one divides eight. -/
theorem eq_two_of_dvd_reciprocal_squares_add_one {x y t : ℕ} (ht : t.Prime)
    (he : x ^ 2 + y ^ 2 + 1 = 3 * x * y)
    (hx : t ∣ x ^ 2 + 1) (hy : t ∣ y ^ 2 + 1) : t = 2 := by
  have h₁ : (x : ZMod t)^2 + 1 = 0 := by exact_mod_cast (ZMod.natCast_eq_zero_iff _ _).2 hx
  have h₂ : (y : ZMod t)^2 + 1 = 0 := by exact_mod_cast (ZMod.natCast_eq_zero_iff _ _).2 hy
  have he' : (x : ZMod t)^2 + (y : ZMod t)^2 + 1 = 3 * x * y := by
    simpa using congrArg (fun n : ℕ => (n : ZMod t)) he
  have h₃ : 3 * (x : ZMod t) * y = -1 := by linear_combination h₁ + h₂ - he'
  have h₈ : (8 : ZMod t) = 0 := by
    linear_combination (3 * (x : ZMod t) * y - 1) * h₃ - 9 * (y : ZMod t)^2 * h₁ + 9 * h₂
  have hd : t ∣ 2 ^ 3 := (ZMod.natCast_eq_zero_iff 8 t).1 h₈
  exact (Nat.prime_dvd_prime_iff_eq ht Nat.prime_two).1 (ht.dvd_of_dvd_pow hd)

private theorem strict_growth {z : ℕ} (hz : 1 < z) (j : ℕ) :
    (z - 1) * (j + 2) + 1 < z ^ (j + 2) := by
  have he : z - 1 + 1 = z := by omega
  induction j with
  | zero =>
    simp only [zero_add, pow_two]
    have h := Nat.mul_le_mul (show 1 ≤ z - 1 by omega) (show 1 ≤ z - 1 by omega)
    nlinarith [congrArg (fun t : ℕ => t * t) he]
  | succ j ih =>
    rw [show j + 1 + 2 = (j + 2) + 1 by omega, pow_succ]
    have hp : 1 ≤ z ^ (j + 2) := one_le_pow₀ hz.le
    have hm := Nat.mul_le_mul_right (z - 1) hp
    nlinarith [congrArg (fun t : ℕ => z ^ (j + 2) * t) he]

-- When the base is 1 modulo 4, raising it to a proper power introduces a new
-- prime into its predecessor. LTE applies also at 2 with this congruence.
private theorem eq_one_of_no_new_prime {z k : ℕ} (hz : 1 < z) (hz4 : z % 4 = 1) (hk : 0 < k)
    (hs : ∀ t : ℕ, t.Prime → t ∣ z ^ k - 1 → t ∣ z - 1) : k = 1 := by
  have hd : z ^ k - 1 ∣ (z - 1) * k := by
    apply (Nat.dvd_iff_prime_pow_dvd_dvd ..).2
    intro t i ht hi
    rcases i with _ | i
    · simp
    have hb := hs t ht ((dvd_pow_self t (Nat.succ_ne_zero i)).trans hi)
    have hcop : ¬ t ∣ z := by
      intro htz
      have hdiff : t ∣ z - (z - 1) := Nat.dvd_sub htz hb
      rw [show z - (z - 1) = 1 by omega] at hdiff
      exact ht.not_dvd_one hdiff
    rw [pow_dvd_iff_le_emultiplicity] at hi ⊢
    rw [emultiplicity_mul ht.prime]
    suffices hlte : emultiplicity t (z ^ k - 1) = emultiplicity t (z - 1) + emultiplicity t k by
      rwa [← hlte]
    rcases ht.eq_two_or_odd with rfl | hodd
    · have hp : 1 ≤ z ^ k := one_le_pow₀ hz.le
      have hl := Int.two_pow_sub_pow' (x := (z : ℤ)) (y := 1) k (by omega) (by omega)
      rw [← Int.natCast_emultiplicity, ← Int.natCast_emultiplicity, ← Int.natCast_emultiplicity]
      simpa [Nat.cast_sub hz.le, Nat.cast_sub hp] using hl
    · simpa using Nat.emultiplicity_pow_sub_pow ht (Nat.odd_iff.mpr hodd) hb hcop k
  have hle := Nat.le_of_dvd (Nat.mul_pos (show 0 < z - 1 by omega) hk) hd
  rcases k with _ | _ | j
  · omega
  · rfl
  · change z ^ (j + 2) - 1 ≤ (z - 1) * (j + 2) at hle
    have := strict_growth hz j
    omega

/-- For a common base congruent to one modulo four, containment of the prime
supports of the predecessors implies divisibility of the exponents. -/
theorem exponent_dvd_of_prime_support {r m n : ℕ} (hr : 1 < r) (hr4 : r % 4 = 1) (hm : 0 < m)
    (hs : ∀ t : ℕ, t.Prime → t ∣ r ^ m - 1 → t ∣ r ^ n - 1) : m ∣ n := by
  -- Common prime divisors divide the predecessor at the gcd of the exponents.
  let g := m.gcd n
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hm
  obtain ⟨k, hk⟩ : g ∣ m := Nat.gcd_dvd_left ..
  have hpos : 0 < k := by
    by_contra! h
    simp [show k = 0 by omega] at hk
    omega
  have hg4 : r ^ g % 4 = 1 := by rw [Nat.pow_mod, hr4]; simp
  have h1 : k = 1 := by
    apply eq_one_of_no_new_prime (one_lt_pow₀ hr hg.ne') hg4 hpos
    intro t ht htd
    rw [← pow_mul, ← hk] at htd
    have := Nat.dvd_gcd htd (hs t ht htd)
    rwa [Nat.pow_sub_one_gcd_pow_sub_one] at this
  have hmg : m = g := by simp [hk, h1]
  exact hmg ▸ Nat.gcd_dvd_right m n

/-- The order of the base modulo the product of all distinct prime divisors
of its power minus one recovers the entire exponent. -/
theorem orderOf_mod_radical_pow_sub_one {r n : ℕ} (hr : 1 < r) (hr4 : r % 4 = 1) (hn : 0 < n) :
    orderOf (r : ZMod (∏ t ∈ (r ^ n - 1).primeFactors, t)) = n := by
  let M := ∏ t ∈ (r ^ n - 1).primeFactors, t
  let d := orderOf (r : ZMod M)
  have hpow (e : ℕ) : (r : ZMod M)^e = 1 ↔ M ∣ r^e - 1 := by
    rw [← Nat.cast_pow, ← Nat.cast_one (R := ZMod M), ZMod.natCast_eq_natCast_iff]
    exact ⟨fun h => (Nat.modEq_iff_dvd' (one_le_pow₀ hr.le)).mp h.symm,
      fun h => ((Nat.modEq_iff_dvd' (one_le_pow₀ hr.le)).mpr h).symm⟩
  have hdn : d ∣ n :=
    orderOf_dvd_iff_pow_eq_one.mpr ((hpow n).2 (Nat.prod_primeFactors_dvd _))
  apply Nat.dvd_antisymm hdn
  apply exponent_dvd_of_prime_support hr hr4 hn
  intro t ht htd
  have htM : t ∣ M := Finset.dvd_prod_of_mem _ (ht.mem_primeFactors htd
    (Nat.sub_ne_zero_of_lt (one_lt_pow₀ hr hn.ne')))
  exact htM.trans ((hpow d).1 (pow_orderOf_eq_one _))

private theorem pure_power {x y p r : ℕ} (hx4 : x % 4 = 1)
    (hs : insert p (x ^ 2 + 1).primeFactors = insert r (y ^ 2 + 1).primeFactors)
    (hcommon : ∀ t : ℕ, t.Prime → t ∣ x ^ 2 + 1 → t ∣ y ^ 2 + 1 → t = 2) :
    ∃ k : ℕ, x ^ 2 + 1 = 2 * r ^ k := by
  have hmod : (x ^ 2 + 1) % 4 = 2 := by
    rw [Nat.add_mod, Nat.pow_mod, hx4]
  let n := (x ^ 2 + 1) / 2
  have he : x ^ 2 + 1 = 2 * n := by dsimp [n]; omega
  have hn : n ≠ 0 := by omega
  have hn2 : ¬ 2 ∣ n := by omega
  have hn_pow : n = r ^ n.primeFactorsList.length := by
    apply Nat.eq_prime_pow_of_unique_prime_dvd hn
    intro t ht hd
    have htx : t ∣ x ^ 2 + 1 := he ▸ dvd_mul_of_dvd_right hd 2
    have hmem : t ∈ insert p (x ^ 2 + 1).primeFactors :=
      Finset.mem_insert_of_mem (ht.mem_primeFactors htx (by positivity))
    rw [hs, Finset.mem_insert] at hmem
    rcases hmem with h | h
    · exact h
    · exact (hn2 ((hcommon t ht htx (Nat.dvd_of_mem_primeFactors h)) ▸ hd)).elim
  exact ⟨_, he.trans (congrArg (2 * ·) hn_pow)⟩

private theorem vieta_power_bound {x r b u : ℕ} (hr : r.Prime) (hr4 : r % 4 = 1)
    (hb : 0 < b) (hrx : r ∣ x ^ 2 + 1) (he : x ^ 2 + (r ^ b)^2 + 1 = 3 * x * r ^ b)
    (hu : x ^ 2 + 1 = 2 * r ^ u) : x ^ 2 + 1 ≤ 2 * r ^ b := by
  suffices u ≤ b by
    rw [hu]
    exact Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right hr.pos this)
  by_contra! hbu
  have hdx : r ^ (b + 1) ∣ x ^ 2 + 1 := by
    rw [hu]
    exact (pow_dvd_pow r hbu).trans (dvd_mul_left _ _)
  have hdy : r ^ (b + 1) ∣ (r ^ b)^2 := by
    rw [← pow_mul]
    exact pow_dvd_pow _ (by omega)
  have hd : r ^ b * r ∣ r ^ b * (3 * x) := by
    rw [← pow_succ, mul_comm (r ^ b), ← he]
    simpa only [add_right_comm (x ^ 2)] using dvd_add hdx hdy
  have hr3x := (Nat.mul_dvd_mul_iff_left (pow_pos hr.pos b)).mp hd
  rcases hr.dvd_mul.mp hr3x with h3 | hx
  · have := Nat.le_of_dvd (by decide : 0 < 3) h3
    have := hr.two_le
    omega
  · have hd2 := hx.trans (dvd_pow_self x (by decide : 2 ≠ 0))
    exact hr.not_dvd_one ((Nat.dvd_add_right hd2).mp hrx)

/-- Under mutual divisibility by the whole prime powers, the plus sets already
differ. This includes every pair of primes. -/
theorem reciprocal_plus_support_ne {p r a b : ℕ} (hp : p.Prime) (hr : r.Prime)
    (hp4 : p % 4 = 1) (hr4 : r % 4 = 1) (ha : 0 < a) (hb : 0 < b)
    (hx : p ^ a ∣ (r ^ b)^2 + 1) (hy : r ^ b ∣ (p ^ a)^2 + 1) :
    insert p ((p ^ a)^2 + 1).primeFactors ≠ insert r ((r ^ b)^2 + 1).primeFactors := by
  intro hs
  have he := reciprocal_square_equation hx hy
  have hboth (t : ℕ) (ht : t.Prime) := eq_two_of_dvd_reciprocal_squares_add_one ht he
  have hx4 : p ^ a % 4 = 1 := by rw [Nat.pow_mod, hp4]; simp
  have hy4 : r ^ b % 4 = 1 := by rw [Nat.pow_mod, hr4]; simp
  obtain ⟨u, hu⟩ := pure_power hx4 hs hboth
  obtain ⟨v, hv⟩ := pure_power hy4 hs.symm (fun t ht hy' hx' => hboth t ht hx' hy')
  have h₁ := vieta_power_bound hr hr4 hb ((dvd_pow_self r hb.ne').trans hy) he hu
  have h₂ := vieta_power_bound hp hp4 ha ((dvd_pow_self p ha.ne').trans hx)
    (reciprocal_square_equation hy hx) hv
  have hp' := one_lt_pow₀ hp.one_lt ha.ne'
  have hr' := one_lt_pow₀ hr.one_lt hb.ne'
  nlinarith [sq_nonneg ((p ^ a : ℕ) - 1 : ℤ), sq_nonneg ((r ^ b : ℕ) - 1 : ℤ)]

private theorem pure_power_exponent {x r b u : ℕ} (hx : 1 < x) (hr : 1 < r) (hr4 : r % 4 = 1)
    (hb : 0 < b) (hu : x ^ 2 + 1 = 2 * r ^ u)
    (hs : (x ^ 2 - 1).primeFactors = ((r ^ b) ^ 2 - 1).primeFactors) :
    x ^ 2 + 1 = 2 * (r ^ b) ^ 2 := by
  have hu0 : 0 < u := by
    by_contra! h
    simp [show u = 0 by omega] at hu
    nlinarith
  have hrpow := one_lt_pow₀ hr hu0.ne'
  have hmod : r ^ u % 4 = 1 := by rw [Nat.pow_mod, hr4]; simp
  have he : x ^ 2 - 1 = 2 * (r ^ u - 1) := by omega
  have hf : (x ^ 2 - 1).primeFactors = (r ^ u - 1).primeFactors := by
    rw [he, Nat.primeFactors_mul (by decide) (by omega), Nat.prime_two.primeFactors]
    apply Finset.union_eq_right.mpr
    simpa using Nat.prime_two.mem_primeFactors (show 2 ∣ r ^ u - 1 by omega) (by omega)
  -- Removing the single factor of two preserves this even predecessor's support.
  have hsets : (r ^ u - 1).primeFactors = (r ^ (b * 2) - 1).primeFactors := by
    simpa [pow_mul] using hf.symm.trans hs
  have horder := congrArg (fun S : Finset ℕ => orderOf (r : ZMod (∏ t ∈ S, t))) hsets
  change orderOf (r : ZMod (∏ t ∈ (r ^ u - 1).primeFactors, t)) =
    orderOf (r : ZMod (∏ t ∈ (r ^ (b * 2) - 1).primeFactors, t)) at horder
  rw [orderOf_mod_radical_pow_sub_one hr hr4 hu0, orderOf_mod_radical_pow_sub_one hr hr4 (by omega)] at horder
  simpa [horder, pow_mul] using hu

/-- If the two supports agree as in the question, some odd prime divides both squares plus one. -/
theorem common_odd_prime_of_equal_supports {p r a b : ℕ} (hp : 1 < p) (hr : 1 < r)
    (hp4 : p % 4 = 1) (hr4 : r % 4 = 1) (ha : 0 < a) (hb : 0 < b)
    (hm : ((p ^ a)^2 - 1).primeFactors = ((r ^ b)^2 - 1).primeFactors)
    (hs : insert p ((p ^ a)^2 + 1).primeFactors = insert r ((r ^ b)^2 + 1).primeFactors) :
    ∃ t : ℕ, t.Prime ∧ t ≠ 2 ∧ t ∣ (p ^ a)^2 + 1 ∧ t ∣ (r ^ b)^2 + 1 := by
  by_contra h
  have hboth (t : ℕ) (ht : t.Prime) (hx : t ∣ (p ^ a)^2 + 1) (hy : t ∣ (r ^ b)^2 + 1) : t = 2 :=
    by_contra fun h2 => h ⟨t, ht, h2, hx, hy⟩
  have hx4 : p ^ a % 4 = 1 := by rw [Nat.pow_mod, hp4]; simp
  have hy4 : r ^ b % 4 = 1 := by rw [Nat.pow_mod, hr4]; simp
  obtain ⟨u, hu⟩ := pure_power hx4 hs hboth
  obtain ⟨v, hv⟩ := pure_power hy4 hs.symm (fun t ht hy hx => hboth t ht hx hy)
  have hx := one_lt_pow₀ hp ha.ne'
  have hy := one_lt_pow₀ hr hb.ne'
  have he := pure_power_exponent hx hr hr4 hb hu hm
  have he' := pure_power_exponent hy hp hp4 ha hv hm.symm
  nlinarith

/-- The minus support fixes the exponent of a partner with prescribed base. -/
theorem partner_exponent {r b : ℕ} {S : Finset ℕ} (hr : 1 < r) (hr4 : r % 4 = 1)
    (hb : 0 < b) (hs : S = ((r ^ b)^2 - 1).primeFactors) :
    orderOf (r : ZMod (∏ t ∈ S, t)) / 2 = b := by
  subst S
  rw [← pow_mul, orderOf_mod_radical_pow_sub_one hr hr4 (by omega)]
  omega

private theorem failed_divisibility (h1 : H1) (h2 : H2) {p r a b : ℕ}
    (hp : p.Prime) (hr : r.Prime) (hp4 : p % 4 = 1) (hr4 : r % 4 = 1)
    (ha : 0 < a) (hb : 0 < b)
    (hcp : p ∣ (r ^ b)^2 + 1) (hcr : r ∣ (p ^ a)^2 + 1)
    (hm : ((p ^ a)^2 - 1).primeFactors = ((r ^ b)^2 - 1).primeFactors)
    (hs : insert p ((p ^ a)^2 + 1).primeFactors = insert r ((r ^ b)^2 + 1).primeFactors)
    (hg : 2 < ((p ^ a)^2 + 1).gcd ((r ^ b)^2 + 1))
    (hf : ¬ p ^ a ∣ (r ^ b)^2 + 1) : False := by
  have ha' : 1 < a := by
    by_contra! he
    exact hf (by simpa [show a = 1 by omega] using hcp)
  by_cases hb1 : b = 1
  · subst b
    simp only [pow_one] at *
    have target := h1 r p hr hp hr4 hp4 hcp
    dsimp only at target
    rw [partner_exponent hp.one_lt hp4 ha hm.symm] at target
    exact target ha' hcr hf (Nat.gcd_comm _ _ ▸ hg) hm.symm hs.symm
  · have target := h2 p a r hp hr hp4 hr4 ha'
    dsimp only at target
    rw [partner_exponent hr.one_lt hr4 hb hm] at target
    exact target hcr (by omega) hcp hf hg hm hs

theorem main : H1 → H2 → type_of% @OMA.S_mo_141953.main := by
  intro h1 h2 p r a b hp hr hp4 hr4 ha hb
  dsimp only
  intro hcp hcr ⟨hm, hs⟩
  by_cases hfull : p ^ a ∣ (r ^ b)^2 + 1 ∧ r ^ b ∣ (p ^ a)^2 + 1
  · exact reciprocal_plus_support_ne hp hr hp4 hr4 ha hb hfull.1 hfull.2 hs
  have hg : 2 < ((p ^ a)^2 + 1).gcd ((r ^ b)^2 + 1) := by
    obtain ⟨t, ht, ht2, htx, hty⟩ :=
      common_odd_prime_of_equal_supports hp.one_lt hr.one_lt hp4 hr4 ha hb hm hs
    have hle := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (by positivity)) (Nat.dvd_gcd htx hty)
    have := ht.two_le
    omega
  by_cases hx : p ^ a ∣ (r ^ b)^2 + 1
  · exact failed_divisibility h1 h2 hr hp hr4 hp4 hb ha hcr hcp hm.symm hs.symm
      (Nat.gcd_comm _ _ ▸ hg) (fun hy => hfull ⟨hx, hy⟩)
  · exact failed_divisibility h1 h2 hp hr hp4 hr4 ha hb hcp hcr hm hs hg hx

end OMA.R_mo_141953_R1
