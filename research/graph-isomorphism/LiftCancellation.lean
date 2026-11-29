import Cone
import Mathlib.Combinatorics.SimpleGraph.Sum
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic

/-! Cancel isolated padding from a cone over a nonempty graph. -/
namespace GraphIsoResearch.LiftCancellation

variable {V W : Type*}

def paddedCone (G : SimpleGraph V) (m : ℕ) : SimpleGraph (Option V ⊕ Fin m) :=
  GraphCone.cone G ⊕g (⊥ : SimpleGraph (Fin m))

lemma cone_has_neighbor [Nonempty V] (G : SimpleGraph V) (v : Option V) :
    ∃ w, (GraphCone.cone G).Adj v w := by
  cases v with
  | none =>
    obtain ⟨x⟩ := ‹Nonempty V›
    exact ⟨some x, trivial⟩
  | some x => exact ⟨none, trivial⟩

private lemma image_cone [Nonempty V] {G : SimpleGraph V} {H : SimpleGraph W} {m k : ℕ}
    (f : paddedCone G m ≃g paddedCone H k) (v : Option V) :
    ∃ w : Option W, f (.inl v) = .inl w := by
  obtain ⟨u, hu⟩ := cone_has_neighbor G v
  have ha : (paddedCone H k).Adj (f (.inl v)) (f (.inl u)) := f.map_rel_iff.mpr hu
  cases hv : f (.inl v) with
  | inl w => exact ⟨w, rfl⟩
  | inr w =>
    rw [hv] at ha
    cases hfu : f (.inl u) <;> rw [hfu] at ha <;> cases ha

noncomputable def restrictCone [Nonempty V] [Nonempty W] {G : SimpleGraph V} {H : SimpleGraph W}
    {m k : ℕ} (f : paddedCone G m ≃g paddedCone H k) : GraphCone.cone G ≃g GraphCone.cone H where
  toEquiv := {
    toFun := fun v => (image_cone f v).choose
    invFun := fun w => (image_cone f.symm w).choose
    left_inv := by
      intro v
      apply Sum.inl.inj (β := Fin m)
      rw [← (image_cone f.symm _).choose_spec, ← (image_cone f v).choose_spec]
      simp
    right_inv := by
      intro w
      apply Sum.inl.inj (β := Fin k)
      rw [← (image_cone f _).choose_spec, ← (image_cone f.symm w).choose_spec]
      simp }
  map_rel_iff' := by
    intro x y
    have hx := (image_cone f x).choose_spec
    have hy := (image_cone f y).choose_spec
    have h := f.map_rel_iff (a := .inl x) (b := .inl y)
    rw [hx, hy] at h
    exact h

theorem cancel [Nonempty V] [Nonempty W] (G : SimpleGraph V) (H : SimpleGraph W) (m k : ℕ) :
    Nonempty (paddedCone G m ≃g paddedCone H k) → Nonempty (G ≃g H) := by
  rintro ⟨f⟩
  exact ⟨GraphCone.unconeIso (restrictCone f)⟩

theorem iso_iff [Nonempty V] [Nonempty W] (G : SimpleGraph V) (H : SimpleGraph W) (m : ℕ) :
    Nonempty (paddedCone G m ≃g paddedCone H m) ↔ Nonempty (G ≃g H) := by
  constructor
  · exact cancel G H m m
  · rintro ⟨f⟩
    exact ⟨SimpleGraph.Iso.sumCongr (GraphCone.coneIso f) (show (⊥ : SimpleGraph (Fin m)) ≃g ⊥ from SimpleGraph.Iso.refl)⟩

def indexEquiv (n : ℕ) : Option (Fin (n+1)) ⊕ Fin (3*(n+1)+2) ≃ Fin (4*(n+1)+3) :=
  (((finSuccEquiv (n+1)).symm.sumCongr (Equiv.refl _)).trans finSumFinEquiv).trans
    (Equiv.cast (congrArg Fin (by omega)))

def signGraph {n : ℕ} (G : SimpleGraph (Fin (n+1))) : SimpleGraph (Fin (4*(n+1)+3)) :=
  (paddedCone G (3*(n+1)+2)).comap (indexEquiv n).symm

def signIso {n : ℕ} (G : SimpleGraph (Fin (n+1))) :
    signGraph G ≃g paddedCone G (3*(n+1)+2) :=
  SimpleGraph.Iso.comap (indexEquiv n).symm _

theorem sign_iso_iff {n : ℕ} (G H : SimpleGraph (Fin (n+1))) :
    Nonempty (signGraph G ≃g signGraph H) ↔ Nonempty (G ≃g H) := by
  constructor
  · rintro ⟨f⟩
    apply cancel G H (3*(n+1)+2) (3*(n+1)+2)
    exact ⟨(signIso G).symm.trans (f.trans (signIso H))⟩
  · rintro ⟨f⟩
    obtain ⟨g⟩ := (iso_iff G H (3*(n+1)+2)).mpr ⟨f⟩
    exact ⟨(signIso G).trans (g.trans (signIso H).symm)⟩

theorem sign_has_edge {n : ℕ} (G : SimpleGraph (Fin (n+1))) :
    ∃ x y, (signGraph G).Adj x y := by
  let e := signIso G
  refine ⟨e.symm (.inl none), e.symm (.inl (some 0)), ?_⟩
  apply e.symm.map_rel_iff.mpr
  trivial

open scoped Classical in
lemma iso_degree {A B : Type*} [Fintype A] [Fintype B]
    (G : SimpleGraph A) (H : SimpleGraph B) (f : G ≃g H) (x : A) :
    G.degree x = H.degree (f x) := by
  classical
  rw [← SimpleGraph.card_neighborSet_eq_degree, ← SimpleGraph.card_neighborSet_eq_degree]
  apply Fintype.card_congr
  exact f.toEquiv.subtypeEquiv (fun y => f.map_rel_iff.symm)

open scoped Classical in
lemma padded_degree_le {n : ℕ} (G : SimpleGraph (Fin (n+1))) (m : ℕ)
    (v : Option (Fin (n+1)) ⊕ Fin m) : (paddedCone G m).degree v ≤ n+1 := by
  classical
  cases v with
  | inr x =>
    have hi : (paddedCone G m).IsIsolated (.inr x) := by
      intro y
      cases y <;> simp [paddedCone]
    simp [hi]
  | inl x =>
    let j : (GraphCone.cone G).neighborSet x → (paddedCone G m).neighborSet (.inl x) :=
      fun v => ⟨.inl v.1, v.2⟩
    have hj : Function.Surjective j := by
      rintro ⟨y, hy⟩
      cases y with
      | inl y => exact ⟨⟨y,hy⟩, rfl⟩
      | inr y => cases hy
    have hc := Fintype.card_le_of_surjective j hj
    rw [SimpleGraph.card_neighborSet_eq_degree, SimpleGraph.card_neighborSet_eq_degree] at hc
    have hlt := (GraphCone.cone G).degree_lt_card_verts x
    simp only [Fintype.card_option, Fintype.card_fin] at hlt
    omega

open scoped Classical in
theorem sign_degree_le {n : ℕ} (G : SimpleGraph (Fin (n+1)))
    (v : Fin (4*(n+1)+3)) : (signGraph G).degree v ≤ n+1 := by
  classical
  rw [iso_degree (signGraph G) (paddedCone G _) (signIso G) v]
  exact padded_degree_le G _ _

instance coneAdjDecidable {A : Type*} (G : SimpleGraph A) [DecidableRel G.Adj] :
    DecidableRel (GraphCone.cone G).Adj := by
  intro x y
  cases x <;> cases y <;> simp [GraphCone.cone] <;> infer_instance

instance paddedConeAdjDecidable (G : SimpleGraph V) [DecidableRel G.Adj] (m : ℕ) :
    DecidableRel (paddedCone G m).Adj := by
  intro x y
  cases x <;> cases y <;> simp [paddedCone] <;> infer_instance

instance signGraphAdjDecidable {n : ℕ} (G : SimpleGraph (Fin (n+1))) [DecidableRel G.Adj] :
    DecidableRel (signGraph G).Adj := by
  intro x y
  exact inferInstanceAs (Decidable ((paddedCone G (3*(n+1)+2)).Adj ((indexEquiv n).symm x) ((indexEquiv n).symm y)))

end GraphIsoResearch.LiftCancellation
