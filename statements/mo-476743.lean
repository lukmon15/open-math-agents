import Mathlib

/-!
# All-orthogonal complex tensors of size 2 × 2 × 2

Source: https://mathoverflow.net/questions/476743
Credit: @harryxo

The source asks for the space of complex tensors whose two slices along each of the
three axes are orthogonal. The three sums in `AllOrthogonal` are its equations.

`main` characterizes the solution space by fixing the four even-parity entries. The
four remaining entries form the kernel of an explicit real-linear map to `ℂ³`. Each
such kernel has real dimension at least two. If the modulus of the `000` entry exceeds
the sum of the other even moduli, one may choose the `111` entry freely and the three
remaining entries are uniquely determined. A disproof would contradict this description.

Formalization notes:
* `Fin 2` renumbers each of the source indices `1, 2` as `0, 1`.
* The even entries are `000, 011, 101, 110`. The odd entries are `001, 010, 100, 111`.
* `sliceMap` lists the conjugates of the three orthogonality sums in the source order.
  Complex conjugation is real-linear, and a complex number vanishes exactly when its
  conjugate vanishes.
-/

namespace OMA.S_mo_476743

abbrev Tensor := Fin 2 → Fin 2 → Fin 2 → ℂ
abbrev Entries (n : ℕ) := Fin n → ℂ

def AllOrthogonal (T : Tensor) : Prop :=
  (∑ i, ∑ j, T i j 0 * star (T i j 1)) = 0 ∧
  (∑ i, ∑ k, T i 0 k * star (T i 1 k)) = 0 ∧
  (∑ j, ∑ k, T 0 j k * star (T 1 j k)) = 0

def evenPart (T : Tensor) : Entries 4 := ![T 0 0 0, T 0 1 1, T 1 0 1, T 1 1 0]

def oddPart (T : Tensor) : Entries 4 := ![T 0 0 1, T 0 1 0, T 1 0 0, T 1 1 1]

def assemble (e o : Entries 4) : Tensor :=
  ![![![e 0, o 0], ![o 1, e 1]], ![![o 2, e 2], ![e 3, o 3]]]

def completeOdd (u : Entries 3) (w : ℂ) : Entries 4 := ![u 0, u 1, u 2, w]

noncomputable def sliceMap (e : Entries 4) : Entries 4 →ₗ[ℝ] Entries 3 where
  toFun o := ![
    star (e 0) * o 0 + e 1 * star (o 1) + e 2 * star (o 2) + star (e 3) * o 3,
    star (e 0) * o 1 + e 1 * star (o 0) + e 3 * star (o 2) + star (e 2) * o 3,
    star (e 0) * o 2 + e 2 * star (o 0) + e 3 * star (o 1) + star (e 1) * o 3]
  map_add' := by
    intro u v
    funext i
    fin_cases i <;> simp [mul_add] <;> ring
  map_smul' := by
    intro c u
    funext i
    fin_cases i <;> simp [Complex.real_smul, mul_add, add_mul] <;> ring

theorem main :
    (∀ T : Tensor, assemble (evenPart T) (oddPart T) = T) ∧
    (∀ e o : Entries 4, AllOrthogonal (assemble e o) ↔ o ∈ (sliceMap e).ker) ∧
    (∀ e : Entries 4, 2 ≤ Module.finrank ℝ (sliceMap e).ker) ∧
    (∀ e : Entries 4, ‖e 1‖ + ‖e 2‖ + ‖e 3‖ < ‖e 0‖ →
      ∀ w : ℂ, ∃! u : Entries 3, AllOrthogonal (assemble e (completeOdd u w))) := by
  sorry

end OMA.S_mo_476743
