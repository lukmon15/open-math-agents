import OMAStatements.S_oeis_a248008

-- Reduction oeis-a248008.R2 of A248008: Least positive integer m such that m + n divides sigma(m*n), where sigma(k) denotes the sum of all positive divisors of k.
-- Credit: @Alexander39t51
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-! Two explicit constructions of the witness `m`, and the remaining core.

* H1 (coprime divisor of `σ n`): `D > n`, `gcd(D, n) = 1`, `D ∣ σ n` give `m = D - n`.
* H2 (merge prime): let `ℓ` be prime and `n = ℓ^a V R`, where `ℓ ∤ V R`, `gcd(V, R) = 1` and
  `gcd(V, σ V) = 1`. Write `σ(V) + (ℓ - 1) n = ℓ^c u` with `ℓ ∤ u`. Then
  `m = σ(ℓ^(a+c)) σ(V) - n` has `v_ℓ(m) = c`, so `ℓ^(a+c)` and `V` are unitary divisors of `m n`.
  If `gcd(σ(ℓ^(a+c)), V) = 1` and `m > 0`, then `m + n = σ(ℓ^(a+c) V)` divides `σ(m n)`.
* H3 (core): the `n` covered by neither. Among `n < 20000` there are 632 with `ℓ ≤ 31`,
  and 270 with `ℓ < 600`; the first are 117, 196, 686, 720, 792, … -/

namespace OMA.R_oeis_a248008_R2

open ArithmeticFunction

def H1 : Prop := ∀ n D : ℕ, n < D → Nat.Coprime D n → D ∣ sigma 1 n →
  ∃ m : ℕ, 0 < m ∧ m + n ∣ sigma 1 (m * n)

def H2 : Prop := ∀ l a c u V R : ℕ, l.Prime → ¬ l ∣ V → ¬ l ∣ R → Nat.Coprime V R →
  Nat.Coprime V (sigma 1 V) → ¬ l ∣ u →
  sigma 1 V + (l - 1) * (l ^ a * V * R) = l ^ c * u →
  Nat.Coprime (sigma 1 (l ^ (a + c))) V →
  l ^ a * V * R < sigma 1 (l ^ (a + c)) * sigma 1 V →
  ∃ m : ℕ, 0 < m ∧ m + l ^ a * V * R ∣ sigma 1 (m * (l ^ a * V * R))

def H3 : Prop := ∀ n : ℕ, 1 ≤ n →
  (∀ D : ℕ, n < D → Nat.Coprime D n → ¬ D ∣ sigma 1 n) →
  (∀ l a c u V R : ℕ, l.Prime → ¬ l ∣ V → ¬ l ∣ R → Nat.Coprime V R →
    Nat.Coprime V (sigma 1 V) → ¬ l ∣ u → n = l ^ a * V * R →
    sigma 1 V + (l - 1) * n = l ^ c * u →
    Nat.Coprime (sigma 1 (l ^ (a + c))) V → ¬ n < sigma 1 (l ^ (a + c)) * sigma 1 V) →
  ∃ m : ℕ, 0 < m ∧ m + n ∣ sigma 1 (m * n)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a248008.main := by
  intro h1 h2 h3 n hn
  by_cases hA : ∃ D : ℕ, n < D ∧ Nat.Coprime D n ∧ D ∣ sigma 1 n
  · obtain ⟨D, hD, hc, hd⟩ := hA
    exact h1 n D hD hc hd
  by_cases hD : ∃ l a c u V R : ℕ, l.Prime ∧ ¬ l ∣ V ∧ ¬ l ∣ R ∧ Nat.Coprime V R ∧
      Nat.Coprime V (sigma 1 V) ∧ ¬ l ∣ u ∧ n = l ^ a * V * R ∧
      sigma 1 V + (l - 1) * n = l ^ c * u ∧
      Nat.Coprime (sigma 1 (l ^ (a + c))) V ∧ n < sigma 1 (l ^ (a + c)) * sigma 1 V
  · obtain ⟨l, a, c, u, V, R, hl, hlV, hlR, hVR, hV, hlu, rfl, hcu, hsV, hpos⟩ := hD
    exact h2 l a c u V R hl hlV hlR hVR hV hlu hcu hsV hpos
  push Not at hA hD
  exact h3 n hn (fun D h1 h2 h3 => hA D h1 h2 h3)
    (fun l a c u V R hl hlV hlR hVR hV hlu hn' hcu hsV =>
      not_lt.2 (hD l a c u V R hl hlV hlR hVR hV hlu hn' hcu hsV))

end OMA.R_oeis_a248008_R2
