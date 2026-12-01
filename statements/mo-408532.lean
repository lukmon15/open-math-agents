import Mathlib

/-! Does a compact Hausdorff semitopological semigroup with zero have a
nonzero idempotent minimal among the nonzero idempotents, if no left or
right ideal of more than two elements has square equal to {0}?

Source: https://mathoverflow.net/questions/408532
-/

namespace OMA.S_mo_408532

open Set

theorem main :
    ∀ (S : Type) [SemigroupWithZero S] [TopologicalSpace S] [T2Space S] [CompactSpace S],
      (∀ a : S, Continuous (fun b : S => a * b) ∧ Continuous (fun b : S => b * a)) →
      (∀ I : Set S,
        ((∀ a b : S, b ∈ I → a * b ∈ I) ∨ (∀ a b : S, a ∈ I → a * b ∈ I)) →
        image2 (· * ·) I I = {0} → I.encard ≤ 2) →
      ∃ e : S, e ≠ 0 ∧ e * e = e ∧
        ∀ f : S, f ≠ 0 → f * f = f → e * f = f → f * e = f → f = e := by sorry

end OMA.S_mo_408532
