/-
Do all fields with internal absolute values arise as ordered fields or like C from them?

Source: https://mathoverflow.net/questions/264952
Credit: @xor2k

The question, quoted (TeX lightly transcribed):
'Let <F,+,.> be a field, let E be a non-zero, strict subring of that field, let <= be a total
order on E that makes <E,+,.,<=> into an ordered ring, and let |.| : F -> E be such that for all
elements x of E, 0 <= x ==> |x| = x; and, for all elements y and z of F, 0 <= |z|,
|y.z| = |y|.|z|, and |y + z| <= |y| + |z|. Does it follow that there exists an element i of F
such that i^2 = -1 and, for all elements z of F, there exist elements a and b of E such that
z = a + b.i and |z|^2 = a^2 + b^2?'

Reading choices.
* `main` is the positive claim exactly as asked, for every field `F` (in `Type`), every subring
  `E` of `F`, every linear order on `E` and every map `abs : F → E` with the listed properties.
* 'ordered ring' is Mathlib's `IsOrderedRing` for the given linear order (addition is monotone
  and multiplication by nonnegative elements is monotone); this is the weakest usual meaning.
* 'non-zero' is automatic for a `Subring` of a field (it contains 1); 'strict' is `E ≠ ⊤`.
* The condition '0 <= x ==> |x| = x' is stated as an equality in `E` between `abs` of the
  underlying element of `F` and `x`.
* The equations 'z = a + b.i' and '|z|^2 = a^2 + b^2' are stated in `F`, with `a`, `b` and
  `abs z` coerced from `E`.

The dump of the page (April 2024) contains no answer; later answers were not available.
-/
import Mathlib

namespace OMA.S_mo_264952

/-- The claim asked about: an internal absolute value on a field `F` with values in a proper
ordered subring `E` forces `F = E(i)` with `i^2 = -1` and `|a + b i|^2 = a^2 + b^2`. -/
theorem main :
    ∀ (F : Type) [Field F] (E : Subring F) [LinearOrder E] [IsOrderedRing E] (abs : F → E),
      E ≠ ⊤ →
      (∀ x : E, 0 ≤ x → abs (x : F) = x) →
      (∀ z : F, 0 ≤ abs z) →
      (∀ y z : F, abs (y * z) = abs y * abs z) →
      (∀ y z : F, abs (y + z) ≤ abs y + abs z) →
      ∃ i : F, i ^ 2 = -1 ∧
        ∀ z : F, ∃ a b : E, z = (a : F) + (b : F) * i ∧ ((abs z : E) : F) ^ 2 = (a : F) ^ 2 + (b : F) ^ 2 := by
  sorry

end OMA.S_mo_264952
