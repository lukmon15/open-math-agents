import Mathlib

/-!
# Holomorphic non vanishing modular form

Source: https://mathoverflow.net/questions/470412
Credit: @thomasfredrickson

The question: for which integers `k ≠ 0` is there a holomorphic function `a` on the upper
half-plane that vanishes nowhere and satisfies `a (g z) = j(g, z) ^ k * a z` for every
`g = [[a, b], [c, d]]` in `SL(2, ℤ)` and every `z` in the half-plane, where
`g z = (a z + b) / (c z + d)` and `j(g, z) = c z + d`? The poser observes that `Δ ^ (k / 12)`
works when `12 ∣ k` and reduces the question to `k ∈ {2, 4, 6, 8, 10}`. `main` states the
complete answer: such a function exists if and only if `12 ∣ k`.
The poser notes that the question was solved on Math StackExchange (cross-post
https://math.stackexchange.com/q/4905539). Answered on Math StackExchange by user297024:
https://math.stackexchange.com/a/4911382

Formalization notes:
* The upper half-plane is `{z : ℂ | 0 < z.im}`. A function `a : ℂ → ℂ` is holomorphic on it
  iff it is `DifferentiableOn ℂ` on this open set; its values off the half-plane play no role.
* `g` ranges over `Matrix.SpecialLinearGroup (Fin 2) ℤ`, with `g 0 0 = a`, `g 0 1 = b`,
  `g 1 0 = c`, `g 1 1 = d` cast to `ℂ`. The weight `k` is an integer and `^ k` is `zpow`.
-/

namespace OMA.S_mo_470412

theorem main : ∀ k : ℤ, k ≠ 0 →
    ((∃ a : ℂ → ℂ, DifferentiableOn ℂ a {z : ℂ | 0 < z.im} ∧
        (∀ z : ℂ, 0 < z.im → a z ≠ 0) ∧
        ∀ g : Matrix.SpecialLinearGroup (Fin 2) ℤ, ∀ z : ℂ, 0 < z.im →
          a ((((g 0 0 : ℤ) : ℂ) * z + ((g 0 1 : ℤ) : ℂ)) /
              (((g 1 0 : ℤ) : ℂ) * z + ((g 1 1 : ℤ) : ℂ))) =
            (((g 1 0 : ℤ) : ℂ) * z + ((g 1 1 : ℤ) : ℂ)) ^ k * a z) ↔ 12 ∣ k) := by
  sorry

end OMA.S_mo_470412
