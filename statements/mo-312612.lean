import Mathlib

/-!
# Covering F_3^n by at most n (3/2)^n translates of {0,1}^n, for 2 <= n <= 20

Source: https://mathoverflow.net/questions/312612
Credit: @zarnab222-dev

This states the case 2 <= n <= 20 of the asker's claim. The question asks how many translates
of {0,1}^n are needed to cover F_3^n and states: By random methods, I can show that one can find
n x (3/2)^n translates of {0,1}^n that cover F_3^n. Here a set T of translation vectors covers
F_3^n when every x in (ZMod 3)^n has some t in T with x - t in {0,1}^n coordinatewise, and the
claim is that some covering T has at most n (3/2)^n elements. The range starts at n = 2 because
for n = 1 the bound 3/2 is below the two translates that are needed; it stops at n = 20, where
the explicit construction used for the proof stops meeting the bound.
-/

namespace OMA.S_mo_312612

/-- `T` covers `(ZMod 3)^n` by translates `t + {0,1}^n`, `t ∈ T`. -/
def Covers (n : ℕ) (T : Finset (Fin n → ZMod 3)) : Prop :=
  ∀ x : Fin n → ZMod 3, ∃ t ∈ T, ∀ i, x i - t i = 0 ∨ x i - t i = 1

theorem main : ∀ n ∈ Finset.Icc 2 20,
    ∃ T : Finset (Fin n → ZMod 3), Covers n T ∧ (T.card : ℝ) ≤ n * (3 / 2 : ℝ) ^ n := by
  sorry

end OMA.S_mo_312612
