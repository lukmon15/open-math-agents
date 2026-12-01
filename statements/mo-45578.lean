import Mathlib

/-!
# Is a proper monomorphism of schemes necessarily a closed immersion?

Source: https://mathoverflow.net/questions/45578

Quoted ask: Is a proper monomorphism of schemes necessarily a closed immersion?

No asks are left out.

The question had no accepted answer when read on 2026-11-29. Both the answer and
the proof supplied by this submission are its own and are not taken from the source.

Credit: @Aryan-Poonacha
-/
namespace OMA.S_mo_45578

open CategoryTheory AlgebraicGeometry

universe u

theorem main : ∀ {X Y : Scheme.{u}} (f : X ⟶ Y) [IsProper f] [Mono f],
    IsClosedImmersion f := by
  sorry

end OMA.S_mo_45578
