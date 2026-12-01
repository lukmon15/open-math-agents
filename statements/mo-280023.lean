import Mathlib

/-!
# Finiteness of supersingular genus 2 curves

Source: https://mathoverflow.net/questions/280023
-- Credit: @max-otc

Claim (as a yes/no question): for an algebraically closed field `k` of prime characteristic `p`,
is the set of `k`-isomorphism classes of supersingular smooth projective genus 2 curves over `k`
finite? `main` states that it is finite.

Model. Every genus 2 curve is the smooth projective model of `y^2 + h(x) y = f(x)` with
`deg h ≤ 3` and `deg f ≤ 6`, in the weighted projective plane `P(1,3,1)`. So a curve is a pair
`(h, f)` of coefficient vectors `h : Fin 4 → k` and `f : Fin 7 → k`.

* `IsSmooth h f`: no `k`-point of either affine chart (`x`-chart and `z = 1/x`, `w = y/x^3`
  chart) is singular. Since `k` is algebraically closed this is smoothness.
* `IsIso h₁ f₁ h₂ f₂`: a `k`-isomorphism from the curve `(h₂, f₂)` to `(h₁, f₁)`, namely
  `x = (aX+b)/(cX+d)`, `y = (eY + T(X))/(cX+d)^3` with `ad - bc ≠ 0`, `e ≠ 0` and `deg T ≤ 3`.
  These are all the isomorphisms, since the hyperelliptic map is canonical.
* `IsSupersingular p h f`: the Jacobian is supersingular. For genus 2, supersingular is
  equivalent to `p`-rank `0`, because the only Newton polygon of height 4 with no slope `0`
  or `1` is the slope `1/2` one.
  * For `p` odd, complete the square: `y'^2 = g` with `g = f + h^2/4`. The Cartier–Manin matrix is
    `M_{ij} = coeff_{ip-j}(g^((p-1)/2))` for `i, j ∈ {1,2}`. The `p`-rank is `0` iff
    `M * M^(p)` is nilpotent, i.e. `(M * M^(p))^2 = 0` for a `2 × 2` matrix.
  * For `p = 2`, the Deuring–Shafarevich formula gives `p`-rank = (number of distinct roots of the
    binary cubic `h` on `P^1`) `- 1`. So `p`-rank `0` iff `h` has exactly one root on `P^1`.

The finiteness of the set of isomorphism classes is stated as the existence of a finite list of
representatives such that every smooth supersingular curve is isomorphic to one of them.
-/

namespace OMA.S_mo_280023

open Polynomial

variable {k : Type} [Field k]

/-- The polynomial `h(x) = ∑ hᵢ xⁱ` (also used for `T` of degree at most `3`). -/
noncomputable def Hpoly (h : Fin 4 → k) : Polynomial k :=
  ∑ i : Fin 4, C (h i) * X ^ (i : ℕ)

/-- The polynomial `f(x) = ∑ fᵢ xⁱ` of degree at most `6`. -/
noncomputable def Fpoly (f : Fin 7 → k) : Polynomial k :=
  ∑ i : Fin 7, C (f i) * X ^ (i : ℕ)

/-- `(x, y)` is a singular point of the affine curve `y^2 + H y = F`. -/
def IsSingular (H F : Polynomial k) (x y : k) : Prop :=
  y ^ 2 + H.eval x * y = F.eval x ∧
  2 * y + H.eval x = 0 ∧
  (derivative H).eval x * y = (derivative F).eval x

/-- Smoothness of the projective model: both affine charts are smooth. -/
def IsSmooth (h : Fin 4 → k) (f : Fin 7 → k) : Prop :=
  (∀ x y : k, ¬ IsSingular (Hpoly h) (Fpoly f) x y) ∧
  (∀ x y : k, ¬ IsSingular (Hpoly (fun i => h i.rev)) (Fpoly (fun i => f i.rev)) x y)

open Classical in
/-- Supersingularity of the Jacobian (equivalently `p`-rank `0`), in characteristic `p`. -/
noncomputable def IsSupersingular (p : ℕ) (h : Fin 4 → k) (f : Fin 7 → k) : Prop :=
  if p = 2 then
    Nat.card {x : k // (Hpoly h).eval x = 0} + (if h 3 = 0 then 1 else 0) = 1
  else
    let g : Polynomial k := Fpoly f + C (1 / 4 : k) * Hpoly h ^ 2
    let M : Matrix (Fin 2) (Fin 2) k :=
      fun i j => (g ^ ((p - 1) / 2)).coeff (((i : ℕ) + 1) * p - ((j : ℕ) + 1))
    (M * M.map (fun x => x ^ p)) ^ 2 = 0

/-- A `k`-isomorphism from the curve `(h₂, f₂)` to the curve `(h₁, f₁)`:
`x = (aX+b)/(cX+d)`, `y = (eY + T(X))/(cX+d)^3`. -/
def IsIso (h₁ : Fin 4 → k) (f₁ : Fin 7 → k) (h₂ : Fin 4 → k) (f₂ : Fin 7 → k) : Prop :=
  ∃ a b c d e : k, ∃ t : Fin 4 → k, a * d - b * c ≠ 0 ∧ e ≠ 0 ∧
    C e * Hpoly h₂ =
        2 * Hpoly t +
          ∑ i : Fin 4, C (h₁ i) * (C a * X + C b) ^ (i : ℕ) * (C c * X + C d) ^ (3 - (i : ℕ)) ∧
    C e ^ 2 * Fpoly f₂ =
        (∑ i : Fin 7, C (f₁ i) * (C a * X + C b) ^ (i : ℕ) * (C c * X + C d) ^ (6 - (i : ℕ)))
          - Hpoly t ^ 2
          - (∑ i : Fin 4, C (h₁ i) * (C a * X + C b) ^ (i : ℕ) * (C c * X + C d) ^ (3 - (i : ℕ)))
              * Hpoly t

/-- There are finitely many supersingular genus 2 curves over `k` up to `k`-isomorphism. -/
theorem main : ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [IsAlgClosed k],
    ∃ R : Finset ((Fin 4 → k) × (Fin 7 → k)),
      ∀ c : (Fin 4 → k) × (Fin 7 → k),
        IsSmooth c.1 c.2 → IsSupersingular p c.1 c.2 →
          ∃ c' ∈ R, IsIso c'.1 c'.2 c.1 c.2 := by
  sorry

end OMA.S_mo_280023
