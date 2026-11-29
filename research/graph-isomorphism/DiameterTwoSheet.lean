import DiameterTwoSwitch
import SwitchedFiberRecovery

namespace GraphIsoResearch.DiameterTwoSheet

open DiameterTwoSwitch

/-- The complement of one sheet recovers a blown-up copy of the sign graph
with a within-fiber matching determined by the sheet. -/
def sheet {n : ℕ} (S : SimpleGraph (Fin n)) (b : Bool) : SimpleGraph (Clone n) :=
  (switched S).comap fun x => (x,b)

theorem compl_sheet {n : ℕ} (S : SimpleGraph (Fin n)) (b : Bool) :
    (sheet S b)ᶜ = TwinMatching.decorated S (partner b) (partner_involutive b) (partner_ne b) := by
  ext x y
  obtain ⟨i,s⟩ := x
  obtain ⟨j,t⟩ := y
  change ((i,s) ≠ (j,t) ∧ ¬(((((i,s) : Clone n) = (j,t)) ∧ b ≠ b) ∨
    ((((i,s) : Clone n) ≠ (j,t)) ∧ (b ≠ b ↔ S.Adj i j) ∧
      ¬removed ((i,s),b) ((j,t),b)))) ↔ _
  change _ ↔ S.Adj i j ∨ (i=j ∧ partner b s=t)
  by_cases hij : i=j
  · subst j
    have hf := partner_ne b s
    simp [removed, deletedBase]
    grind
  · simp [hij, removed, deletedBase]

theorem third (b : Bool) (s : Tag) : ∃ t : Tag, t ≠ s ∧ t ≠ partner b s :=
  ⟨partner (!b) s, partner_ne _ _, partner_distinct (by cases b <;> decide) s⟩

theorem recover {n m : ℕ} {S : SimpleGraph (Fin n)} {T : SimpleGraph (Fin m)}
    {a b : Bool} (f : sheet S a ≃g sheet T b) : Nonempty (S ≃g T) := by
  let fc : (sheet S a)ᶜ ≃g (sheet T b)ᶜ :=
    { toEquiv := f.toEquiv
      map_rel_iff' := by
        intro x y
        change (f x ≠ f y ∧ ¬ (sheet T b).Adj (f x) (f y)) ↔ _
        exact and_congr (not_congr f.injective.eq_iff) (not_congr f.map_rel_iff) }
  rw [compl_sheet, compl_sheet] at fc
  exact SwitchedFiberRecovery.recover _ _ _ _ _ _ (third a) (third b) fc

end GraphIsoResearch.DiameterTwoSheet
