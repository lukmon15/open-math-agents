import LiftOverlap

/-! Recover an isomorphism of the sign graphs from an uncolored isomorphism of
their lifts. The isomorphism need not preserve the covering projection. -/

namespace GraphIsoResearch.LiftOverlap

variable {N : ℕ} {G H : SimpleGraph (Fin N)}

def liftIso (f : G ≃g H) : lift G ≃g lift H where
  toEquiv := f.toEquiv.prodCongr (Equiv.refl Bool)
  map_rel_iff' := by
    intro x y
    change (f x.1 ≠ f y.1 ∧ (x.2 ≠ y.2 ↔ H.Adj (f x.1) (f y.1))) ↔ _
    simp [lift, f.injective.eq_iff, f.map_rel_iff]

variable [DecidableRel G.Adj] [DecidableRel H.Adj]

theorem lift_iso_iff {d : ℕ} (gBound : ∀ u, G.degree u ≤ d)
    (hBound : ∀ u, H.degree u ≤ d) (large : 4 * d + 2 < N) :
    Nonempty (lift G ≃g lift H) ↔ Nonempty (G ≃g H) := by
  refine ⟨?_, fun ⟨f⟩ => ⟨liftIso f⟩⟩
  rintro ⟨f⟩
  let p (i : Fin N) := (f (i, false)).1
  have sheet (i j : Fin N) : (f (i, false)).2 = (f (j, false)).2 := by
    apply (same_sheet_iff H hBound large _ _).2
    rw [overlap_card_congr f, f.injective.eq_iff]
    exact (same_sheet_iff G gBound large (i, false) (j, false)).1 rfl
  have inj : Function.Injective p := by
    intro i j h
    exact congrArg Prod.fst (f.injective (Prod.ext h (sheet i j)))
  let e := Equiv.ofBijective p (Finite.injective_iff_bijective.mp inj)
  refine ⟨{ toEquiv := e, map_rel_iff' := ?_ }⟩
  intro i j
  change H.Adj (p i) (p j) ↔ G.Adj i j
  by_cases hij : i = j
  · subst j
    simp
  have hp : p i ≠ p j := fun h => hij (inj h)
  have h := f.map_rel_iff (a := (i, false)) (b := (j, false))
  change (p i ≠ p j ∧ ((f (i, false)).2 ≠ (f (j, false)).2 ↔ H.Adj (p i) (p j))) ↔
    (i ≠ j ∧ (false ≠ false ↔ G.Adj i j)) at h
  exact not_iff_not.mp (by simpa [hp, hij, sheet i j] using h)

end GraphIsoResearch.LiftOverlap
