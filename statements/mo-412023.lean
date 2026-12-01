import Mathlib

/-!
# Derived-subgroup membership in an abelian group
The question asks about deciding membership in derived subgroups. For an
abelian group every derived subgroup at positive index is trivial, so
membership is exactly equality with the identity.

Source: https://mathoverflow.net/questions/412023
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_412023

theorem main : ∀ (G : Type*) [CommGroup G] (k : ℕ), 1 ≤ k → ∀ x : G,
    x ∈ derivedSeries G k ↔ x = 1 := by sorry

end OMA.S_mo_412023