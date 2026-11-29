import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Sum

/-! Graph joins preserve and, with a degree gap, reflect isomorphism of the two factors. -/

namespace GraphIsoResearch.SpectralJoin

variable {A B A' B' : Type*}

/-- Join two graphs by adding all edges between their vertex sets. -/
def join (G : SimpleGraph A) (K : SimpleGraph B) : SimpleGraph (A ⊕ B) where
  Adj u v := match u, v with
    | .inl a, .inl a' => G.Adj a a'
    | .inr b, .inr b' => K.Adj b b'
    | _, _ => True
  symm.symm := by
    rintro (a | b) (a' | b') h
    · exact h.symm
    · trivial
    · trivial
    · exact h.symm
  loopless.irrefl := by
    rintro (a | b)
    · exact G.loopless.irrefl a
    · exact K.loopless.irrefl b

instance (G : SimpleGraph A) (K : SimpleGraph B) [DecidableRel G.Adj] [DecidableRel K.Adj] :
    DecidableRel (join G K).Adj
  | .inl a, .inl a' => inferInstanceAs (Decidable (G.Adj a a'))
  | .inr b, .inr b' => inferInstanceAs (Decidable (K.Adj b b'))
  | .inl _, .inr _ | .inr _, .inl _ => isTrue trivial

@[simp] theorem join_inl (G : SimpleGraph A) (K : SimpleGraph B) (a a' : A) :
    (join G K).Adj (.inl a) (.inl a') ↔ G.Adj a a' := Iff.rfl

@[simp] theorem join_inr (G : SimpleGraph A) (K : SimpleGraph B) (b b' : B) :
    (join G K).Adj (.inr b) (.inr b') ↔ K.Adj b b' := Iff.rfl

/-- Factor isomorphisms combine to give an isomorphism of joins. -/
def joinIso {G : SimpleGraph A} {H : SimpleGraph A'} {K : SimpleGraph B} {L : SimpleGraph B'}
    (f : G ≃g H) (g : K ≃g L) : join G K ≃g join H L where
  toEquiv := f.toEquiv.sumCongr g.toEquiv
  map_rel_iff' := by
    rintro (a | b) (a' | b')
    · exact f.map_rel_iff
    · rfl
    · rfl
    · exact g.map_rel_iff

private def leftNeighbors (G : SimpleGraph A) (K : SimpleGraph B) (a : A) :
    (join G K).neighborSet (.inl a) ≃ G.neighborSet a ⊕ B where
  toFun
    | ⟨.inl x, h⟩ => .inl ⟨x, h⟩
    | ⟨.inr y, _⟩ => .inr y
  invFun
    | .inl ⟨x, h⟩ => ⟨.inl x, h⟩
    | .inr y => ⟨.inr y, trivial⟩
  left_inv := by rintro ⟨x | y, h⟩ <;> rfl
  right_inv := by rintro (⟨x, h⟩ | y) <;> rfl

private def rightNeighbors (G : SimpleGraph A) (K : SimpleGraph B) (b : B) :
    (join G K).neighborSet (.inr b) ≃ A ⊕ K.neighborSet b where
  toFun
    | ⟨.inl x, _⟩ => .inl x
    | ⟨.inr y, h⟩ => .inr ⟨y, h⟩
  invFun
    | .inl x => ⟨.inl x, trivial⟩
    | .inr ⟨y, h⟩ => ⟨.inr y, h⟩
  left_inv := by rintro ⟨x | y, h⟩ <;> rfl
  right_inv := by rintro (x | ⟨y, h⟩) <;> rfl

theorem degree_inl [Fintype A] [Fintype B] (G : SimpleGraph A) (K : SimpleGraph B)
    [DecidableRel G.Adj] [DecidableRel K.Adj] (a : A) :
    (join G K).degree (.inl a) = G.degree a + Fintype.card B := by
  rw [← SimpleGraph.card_neighborSet_eq_degree, Fintype.card_congr (leftNeighbors G K a),
    Fintype.card_sum, SimpleGraph.card_neighborSet_eq_degree]

theorem degree_inr [Fintype A] [Fintype B] (G : SimpleGraph A) (K : SimpleGraph B)
    [DecidableRel G.Adj] [DecidableRel K.Adj] (b : B) :
    (join G K).degree (.inr b) = Fintype.card A + K.degree b := by
  rw [← SimpleGraph.card_neighborSet_eq_degree, Fintype.card_congr (rightNeighbors G K b),
    Fintype.card_sum, SimpleGraph.card_neighborSet_eq_degree]

section Reflection

variable [Fintype A] [Fintype B] [Fintype A'] [Fintype B']
variable {G : SimpleGraph A} {K : SimpleGraph B} {H : SimpleGraph A'} {L : SimpleGraph B'}
variable [DecidableRel G.Adj] [DecidableRel K.Adj] [DecidableRel H.Adj] [DecidableRel L.Adj]

/-- Every left vertex has larger degree in the join than every right vertex. -/
def DegreeGap (G : SimpleGraph A) (K : SimpleGraph B)
    [DecidableRel G.Adj] [DecidableRel K.Adj] : Prop :=
  ∀ a b, (join G K).degree (.inr b) < (join G K).degree (.inl a)

private theorem mapsLeft (f : join G K ≃g join H L) (size : Fintype.card A = Fintype.card A')
    (gap : DegreeGap G K) (gap' : DegreeGap H L) (a : A) :
    ∃ a' : A', f (.inl a) = .inl a' := by
  classical
  cases h : f (.inl a) with
  | inl a' => exact ⟨a', rfl⟩
  | inr b' =>
    exfalso
    have preimages (x : A') : ∃ y : A, f.symm (.inl x) = .inl y := by
      cases hp : f.symm (.inl x) with
      | inl y => exact ⟨y, rfl⟩
      | inr z =>
        have p := f.symm.degree_eq (.inl x)
        have q := f.degree_eq (.inl a)
        rw [hp] at p
        rw [h] at q
        exfalso
        exact (Nat.lt_asymm (gap a z)) ((q.symm.trans_lt (gap' x b')).trans_eq p.symm)
    let g (x : A') := Classical.choose (preimages x)
    have hg (x : A') : f.symm (.inl x) = .inl (g x) :=
      Classical.choose_spec (preimages x)
    have ginj : Function.Injective g := by
      intro x y hxy
      exact Sum.inl.inj (f.symm.injective (by rw [hg x, hg y, hxy]))
    obtain ⟨x, hx⟩ := ((Fintype.bijective_iff_injective_and_card g).2 ⟨ginj, size.symm⟩).2 a
    have hf := congrArg f ((hg x).trans (congrArg Sum.inl hx))
    simp [h] at hf

private theorem mapsRight (f : join G K ≃g join H L) (size : Fintype.card A = Fintype.card A')
    (gap : DegreeGap G K) (gap' : DegreeGap H L) (b : B) :
    ∃ b' : B', f (.inr b) = .inr b' := by
  cases h : f (.inr b) with
  | inr b' => exact ⟨b', rfl⟩
  | inl a' =>
    obtain ⟨a, ha⟩ := mapsLeft f.symm size.symm gap' gap a'
    have hb := congrArg f.symm h
    simp [ha] at hb

/-- Restriction of a join isomorphism to the left factors. -/
noncomputable def leftIso (f : join G K ≃g join H L) (size : Fintype.card A = Fintype.card A')
    (gap : DegreeGap G K) (gap' : DegreeGap H L) : G ≃g H := by
  classical
  let g a := Classical.choose (mapsLeft f size gap gap' a)
  have hg a : f (.inl a) = .inl (g a) := Classical.choose_spec (mapsLeft f size gap gap' a)
  have inj : Function.Injective g := fun a b h =>
    Sum.inl.inj (f.injective (by rw [hg a, hg b, h]))
  refine ⟨Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).2 ⟨inj, size⟩), ?_⟩
  intro a b
  have h := f.map_rel_iff (a := Sum.inl a) (b := Sum.inl b)
  change H.Adj (g a) (g b) ↔ G.Adj a b
  simpa only [hg, join_inl] using h

/-- Restriction of a join isomorphism to the right factors. -/
noncomputable def rightIso (f : join G K ≃g join H L) (size : Fintype.card A = Fintype.card A')
    (gap : DegreeGap G K) (gap' : DegreeGap H L) : K ≃g L := by
  classical
  let g b := Classical.choose (mapsRight f size gap gap' b)
  have hg b : f (.inr b) = .inr (g b) := Classical.choose_spec (mapsRight f size gap gap' b)
  have inj : Function.Injective g := fun a b h =>
    Sum.inr.inj (f.injective (by rw [hg a, hg b, h]))
  have surj : Function.Surjective g := by
    intro b'
    obtain ⟨b, hb⟩ := mapsRight f.symm size.symm gap' gap b'
    have h := congrArg f hb
    rw [hg b] at h
    exact ⟨b, by simpa using h.symm⟩
  refine ⟨Equiv.ofBijective g ⟨inj, surj⟩, ?_⟩
  intro a b
  have h := f.map_rel_iff (a := Sum.inr a) (b := Sum.inr b)
  change L.Adj (g a) (g b) ↔ K.Adj a b
  simpa only [hg, join_inr] using h

theorem leftIso_apply (f : join G K ≃g join H L) (size : Fintype.card A = Fintype.card A')
    (gap : DegreeGap G K) (gap' : DegreeGap H L) (a : A) :
    f (.inl a) = .inl (leftIso f size gap gap' a) :=
  Classical.choose_spec (mapsLeft f size gap gap' a)

theorem rightIso_apply (f : join G K ≃g join H L) (size : Fintype.card A = Fintype.card A')
    (gap : DegreeGap G K) (gap' : DegreeGap H L) (b : B) :
    f (.inr b) = .inr (rightIso f size gap gap' b) :=
  Classical.choose_spec (mapsRight f size gap gap' b)

theorem join_iso_iff (size : Fintype.card A = Fintype.card A')
    (gap : DegreeGap G K) (gap' : DegreeGap H L) :
    Nonempty (join G K ≃g join H L) ↔ Nonempty (G ≃g H) ∧ Nonempty (K ≃g L) := by
  constructor
  · rintro ⟨f⟩
    exact ⟨⟨leftIso f size gap gap'⟩, ⟨rightIso f size gap gap'⟩⟩
  · rintro ⟨⟨f⟩, ⟨g⟩⟩
    exact ⟨joinIso f g⟩

end Reflection

end GraphIsoResearch.SpectralJoin
