import Mathlib

/-!
# question about Sinnott's proof of the Ferrero-Washington Theorem

Source: https://mathoverflow.net/questions/422457 (Adithya Chakravarthy, 13 May 2022)
Credit: @sobrien032

Question (MathOverflow 422457, Adithya Chakravarthy, 13 May 2022):
> Let `μ_{p-1}` denote the `(p-1)`-st roots of unity in the ring `ℤ_p` of `p`-adic integers.
> Suppose that for each root of unity `α ∈ μ_{p-1} ⊆ ℤ_p`, we are given a rational function
> `F_α(T) ∈ ℤ_p[[T]]`. If
> `∑_{α ∈ μ_{p-1}} F_α((1+T)^α - 1) ≡ 0 mod pℤ_p[[T]]`,
> then for all `α ∈ μ_{p-1}`, we have
> `F_α(T) - F_{-α}((1+T)^{-1} - 1) ≡ constant mod pℤ_p[[T]]`.
> The constant on the right hand side is allowed to depend on `α`.
>
> This is purely a theorem in commutative algebra. My question is: is the above lemma known to hold
> true if we remove the assumption that `F_α(T)` are rational functions? That is, does the lemma
> still hold if the `F_α(T)` are arbitrary elements of `ℤ_p[[T]]`?

`main` states the affirmative answer.

Conventions:
* `p` is an odd prime (`[Fact p.Prime]` and `Odd p`). In Sinnott's paper `p` is odd, and the
  displayed conclusion requires `-α ∈ μ_{p-1}` whenever `α ∈ μ_{p-1}` so that `F_{-α}` is indexed
  by `μ_{p-1}`; this holds if and only if `(-1)^(p - 1) = 1` in `ℤ_[p]`, i.e., `p` is odd.
* `μ_{p-1}` is formalized as `Polynomial.nthRootsFinset (p - 1) (1 : ℤ_[p])`. Because `ℤ_[p]` is
  an integral domain and `0 < p - 1`, an element `α : ℤ_[p]` belongs to this `Finset` if and only
  if `α ^ (p - 1) = 1`.
* The family `(F_α)_{α ∈ μ_{p-1}}` is represented by `F : ℤ_[p] → PowerSeries ℤ_[p]`. Because `p`
  is odd, `-α ∈ μ_{p-1}` whenever `α ∈ μ_{p-1}`, so both the hypothesis and the conclusion only
  evaluate `F` on `μ_{p-1}`; quantifying over `ℤ_[p] → PowerSeries ℤ_[p]` is therefore equivalent
  to quantifying over families indexed strictly by `μ_{p-1}`.
* `(1 + T)^a - 1` for `a : ℤ_[p]` is formalized as `PowerSeries.binomialSeries ℤ_[p] a - 1`, using
  Mathlib's `BinomialRing ℤ_[p]` instance (`PadicInt.instBinomialRing`). Its constant coefficient
  is `0`, so `PowerSeries.subst` defines the exact formal power series composition with no junk
  values. At `a = -1`, `PowerSeries.binomialSeries ℤ_[p] (-1 : ℤ_[p])` is the multiplicative
  inverse `(1 + T)^{-1}` in `ℤ_[p][[T]]`.
* Congruence modulo `pℤ_p[[T]]` is membership in the principal ideal
  `Ideal.span {(p : PowerSeries ℤ_[p])}`. Being congruent to a constant (depending on `α`) modulo
  `pℤ_p[[T]]` is `∃ c : ℤ_[p], ... - PowerSeries.C c ∈ Ideal.span {(p : PowerSeries ℤ_[p])}`.
* The conclusion preserves the minus sign `F_α(T) - F_{-α}((1+T)^{-1} - 1)` verbatim from the
  question (noting that Sinnott's lemma for rational functions has `+` rather than `-`, since the
  `α` and `-α` terms enter the sum with the same sign; for arbitrary power series in `ℤ_p[[T]]`,
  the claim fails under either sign for every prime `p ≥ 5`).
* Nothing mathematical was dropped; only the historical/expository context about Sinnott's paper
  and the Ferrero–Washington theorem is omitted.
-/

namespace OMA.S_mo_422457

/-- Generalization of Sinnott's commutative-algebra lemma to arbitrary formal power series in
`ℤ_[p][[T]]`: if `∑_{α ∈ μ_{p-1}} F_α((1 + T)^α - 1) ≡ 0 (mod pℤ_[p][[T]])`, then for every
`α ∈ μ_{p-1}`, `F_α(T) - F_{-α}((1 + T)^{-1} - 1)` is congruent to a constant modulo
`pℤ_[p][[T]]`. -/
theorem main :
    ∀ (p : ℕ) [Fact p.Prime], Odd p →
    ∀ (F : ℤ_[p] → PowerSeries ℤ_[p]),
      (∑ α ∈ Polynomial.nthRootsFinset (p - 1) (1 : ℤ_[p]),
        (F α).subst (PowerSeries.binomialSeries ℤ_[p] α - 1)) ∈
          Ideal.span {(p : PowerSeries ℤ_[p])} →
      ∀ α ∈ Polynomial.nthRootsFinset (p - 1) (1 : ℤ_[p]), ∃ c : ℤ_[p],
        F α - (F (-α)).subst (PowerSeries.binomialSeries ℤ_[p] (-1 : ℤ_[p]) - 1) -
            PowerSeries.C c ∈
          Ideal.span {(p : PowerSeries ℤ_[p])} := by
  sorry

end OMA.S_mo_422457
