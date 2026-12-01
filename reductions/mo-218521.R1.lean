import OMAStatements.S_mo_218521
import Mathlib

/-!
# Reduction of mo-218521 (nilpotent groups of generalized exponent p)

Write `[x, a] = x⁻¹ a⁻¹ x a`, so `a⁻¹ x a = x [x, a]`. If all commutators are central (nilpotency
class at most 2), commutators are bilinear, so `x^{a_1} ⋯ x^{a_p} = x^p [x, b]` with
`b = a_1 ⋯ a_p`. The hypothesis gives `x^p = [x, b]⁻¹`, which is central, hence
`1 = [x^p, b] = [x, b]^p` and `x^{p^2} = ([x, b]⁻¹)^p = 1`. This is the case `c ≤ 2` of the
known bound "exponent divides `p^c`", and `H1` is this case.

`H2` is the remaining case: nilpotent groups in which some commutator is not central (class at
least 3), where the known bound gives only `p^c` and the source question is open (the asker
settled `p ≤ 7`).
-/

namespace OMA.R_mo_218521_R1

/-- Class at most 2 (all commutators central). -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [Group.IsNilpotent G],
    (∀ x y z : G, x⁻¹ * y⁻¹ * x * y * z = z * (x⁻¹ * y⁻¹ * x * y)) →
    ∀ (p : ℕ) (hp : p.Prime) (a : Fin p → G),
      (∀ x : G, (List.ofFn fun i => (a i)⁻¹ * x * a i).prod = 1) → ∀ x : G, x ^ (p ^ 2) = 1

/-- The open case: some commutator is not central (class at least 3). -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [Group.IsNilpotent G],
    (¬ ∀ x y z : G, x⁻¹ * y⁻¹ * x * y * z = z * (x⁻¹ * y⁻¹ * x * y)) →
    ∀ (p : ℕ) (hp : p.Prime) (a : Fin p → G),
      (∀ x : G, (List.ofFn fun i => (a i)⁻¹ * x * a i).prod = 1) → ∀ x : G, x ^ (p ^ 2) = 1

theorem main : H1 → H2 → type_of% @OMA.S_mo_218521.main := by
  intro h1 h2 G _ _ p hp a ha
  by_cases h : ∀ x y z : G, x⁻¹ * y⁻¹ * x * y * z = z * (x⁻¹ * y⁻¹ * x * y)
  · exact h1 G h p hp a ha
  · exact h2 G h p hp a ha

end OMA.R_mo_218521_R1
