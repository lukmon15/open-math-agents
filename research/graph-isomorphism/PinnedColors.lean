import Mathlib.Combinatorics.SimpleGraph.Maps

/-! Convert partial vertex correspondences into source-specific colors. -/
namespace GraphIsoResearch.PinnedColors
variable {n : ℕ}
abbrev Pins (n : ℕ) := List (Fin n × Fin n)

def Consistent (ps : Pins n) : Prop :=
  ∀ p ∈ ps, ∀ q ∈ ps, (p.1 = q.1 ↔ p.2 = q.2)

instance (ps : Pins n) : Decidable (Consistent ps) := by
  unfold Consistent
  infer_instance

def leftColor (ps : Pins n) (x : Fin n) : Fin (n+1) :=
  if ps.any (fun p => p.1 == x) then x.succ else 0

def rightColor (ps : Pins n) (y : Fin n) : Fin (n+1) :=
  match ps.find? (fun p => p.2 == y) with
  | none => 0
  | some p => p.1.succ

def Extends (ps : Pins n) {G H : SimpleGraph (Fin n)} (f : G ≃g H) : Prop :=
  ∀ p ∈ ps, f p.1 = p.2

def ColorPreserving (ps : Pins n) {G H : SimpleGraph (Fin n)} (f : G ≃g H) : Prop :=
  ∀ x, leftColor ps x = rightColor ps (f x)

lemma source_present (ps : Pins n) (x : Fin n) :
    ps.any (fun p => p.1 == x) = true ↔ ∃ y, (x,y) ∈ ps := by
  simp only [List.any_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨⟨a,b⟩, hm, rfl⟩
    exact ⟨b, hm⟩
  · rintro ⟨y, hm⟩
    exact ⟨(x,y), hm, rfl⟩

lemma find_target_some (ps : Pins n) (y : Fin n) (p : Fin n × Fin n)
    (h : ps.find? (fun q => q.2 == y) = some p) : p ∈ ps ∧ p.2 = y := by
  exact ⟨List.mem_of_find?_eq_some h, by simpa using (List.find?_some h)⟩

lemma find_target_none (ps : Pins n) (y : Fin n)
    (h : ps.find? (fun q => q.2 == y) = none) : ∀ x, (x,y) ∉ ps := by
  intro x hx
  have := (List.find?_eq_none.mp h) (x,y) hx
  simp at this

lemma right_of_pin (ps : Pins n) (hc : Consistent ps) (x y : Fin n) (hp : (x,y) ∈ ps) :
    rightColor ps y = x.succ := by
  unfold rightColor
  cases hf : ps.find? (fun q => q.2 == y) with
  | none => exact ((find_target_none ps y hf x) hp).elim
  | some p =>
    obtain ⟨hm, ht⟩ := find_target_some ps y p hf
    have : p.1 = x := (hc p hm (x,y) hp).mpr ht
    simp [this]

theorem extends_iff (ps : Pins n) (G H : SimpleGraph (Fin n)) :
    (∃ f : G ≃g H, Extends ps f) ↔
      Consistent ps ∧ ∃ f : G ≃g H, ColorPreserving ps f := by
  constructor
  · rintro ⟨f, hf⟩
    have hc : Consistent ps := by
      intro p hp q hq
      constructor
      · intro he
        rw [← hf p hp, ← hf q hq, he]
      · intro he
        apply f.injective
        simpa [hf p hp, hf q hq] using he
    refine ⟨hc, f, ?_⟩
    intro x
    by_cases hx : ∃ y, (x,y) ∈ ps
    · obtain ⟨y, hy⟩ := hx
      have hxy : f x = y := hf (x,y) hy
      simp [leftColor, (source_present ps x).mpr ⟨y,hy⟩, hxy, right_of_pin ps hc x y hy]
    · have hnone : ps.find? (fun q => q.2 == f x) = none := by
        apply List.find?_eq_none.mpr
        intro p hp
        have he : f p.1 = p.2 := hf p hp
        have : p.2 ≠ f x := by
          intro heq
          have : p.1 = x := f.injective (he.trans heq)
          apply hx
          exact ⟨p.2, by simpa [← this] using hp⟩
        simpa using this
      simp [leftColor, hx, rightColor, hnone]
  · rintro ⟨hc, f, hf⟩
    refine ⟨f, ?_⟩
    intro p hp
    have hl : leftColor ps p.1 = p.1.succ := by
      simp [leftColor, (source_present ps p.1).mpr ⟨p.2, by simpa using hp⟩]
    have hr := (hf p.1).symm.trans hl
    unfold rightColor at hr
    cases hfind : ps.find? (fun q => q.2 == f p.1) with
    | none =>
      simp only [hfind] at hr
      exact (Fin.succ_ne_zero p.1 hr.symm).elim
    | some q =>
      have hq := find_target_some ps (f p.1) q hfind
      have he : q.1 = p.1 := by simpa [hfind] using hr
      exact hq.2.symm.trans ((hc q hq.1 p hp).mp he)

end GraphIsoResearch.PinnedColors
