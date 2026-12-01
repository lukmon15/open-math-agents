import Mathlib

/-!
# Is every Polish ring topology on ℂ defined by an absolute value?

Source: https://mathoverflow.net/questions/238809 (Uri Bader, CC BY-SA 3.0).
Credit: @jeremyfo

The source: let `K` be the algebraically closed field of characteristic 0 and cardinality of
the continuum (the field `ℂ`, without its usual topology). A ring topology on `K` is a
topology for which the addition and the multiplication are continuous maps `K × K → K`. A
Polish topology is a separable topology defined by a complete metric. An absolute value is a
multiplicative norm, with values in `[0, +∞)`. Is every Polish ring topology on `ℂ` defined by
an absolute value?

`main` states the positive answer. A counterexample is a proof of the negation of `main`.

Reading choices, where the source leaves something implicit:
* A ring topology is given by continuity of addition and multiplication, exactly as in the
  source (`ContinuousAdd` and `ContinuousMul`). Continuity of negation follows, since negation
  is multiplication by `-1`.
* An absolute value is Mathlib's `AbsoluteValue ℂ ℝ`: nonnegative, zero only at `0`,
  multiplicative, and satisfying the triangle inequality.
* The topology defined by an absolute value `v` is the topology of the metric `v (x - y)`: a
  set is open when it contains a `v`-ball around each of its points.

Status, from the answer under the source (not part of the statement): G. Edgar answers no,
with a counterexample built inside a field of Hahn series.
-/

namespace OMA.S_mo_238809

/-- The topology `t` on `ℂ` is defined by the absolute value `v`: a set is `t`-open if and
only if it contains a `v`-ball around each of its points. -/
def IsDefinedBy (t : TopologicalSpace ℂ) (v : AbsoluteValue ℂ ℝ) : Prop :=
  ∀ s : Set ℂ, @IsOpen ℂ t s ↔ ∀ x ∈ s, ∃ r : ℝ, 0 < r ∧ ∀ y : ℂ, v (y - x) < r → y ∈ s

theorem main :
    ∀ t : TopologicalSpace ℂ,
      @ContinuousAdd ℂ t _ → @ContinuousMul ℂ t _ → @PolishSpace ℂ t →
      ∃ v : AbsoluteValue ℂ ℝ, IsDefinedBy t v := by
  sorry

end OMA.S_mo_238809
