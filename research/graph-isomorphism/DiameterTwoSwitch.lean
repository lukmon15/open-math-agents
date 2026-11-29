import LiftGeometry

namespace GraphIsoResearch.DiameterTwoSwitch

abbrev Tag := Bool × Bool
abbrev Clone (n : ℕ) := Fin n × Tag
abbrev Vertex (n : ℕ) := Clone n × Bool

/-- Each sheet has a different matching on the four tags. -/
def partner (s : Bool) (t : Tag) : Tag :=
  if s then (!t.1, t.2) else (t.1, !t.2)

theorem partner_involutive (s : Bool) (t : Tag) : partner s (partner s t) = t := by
  obtain ⟨a, b⟩ := t
  cases s <;> cases a <;> cases b <;> rfl

theorem partner_ne (s : Bool) (t : Tag) : partner s t ≠ t := by
  obtain ⟨a, b⟩ := t
  cases s <;> cases a <;> cases b <;> decide

theorem partner_distinct {a b : Bool} (h : a ≠ b) (t : Tag) :
    partner a t ≠ partner b t := by
  obtain ⟨x, y⟩ := t
  cases a <;> cases b <;> cases x <;> cases y <;> simp_all [partner]

variable {n : ℕ}

def deletedBase (u : Vertex n) : Clone n :=
  (u.1.1, partner u.2 u.1.2)

def removed (u v : Vertex n) : Prop :=
  u.2 = v.2 ∧ deletedBase u = v.1

theorem removed_symm {u v : Vertex n} (h : removed u v) : removed v u := by
  obtain ⟨⟨i, t⟩, a⟩ := u
  obtain ⟨⟨j, r⟩, b⟩ := v
  obtain ⟨hab, hbase⟩ := h
  change a = b at hab
  change (i, partner a t) = (j, r) at hbase
  obtain ⟨hij, htr⟩ := Prod.mk.inj hbase
  subst b
  subst j
  subst r
  exact ⟨rfl, Prod.ext rfl (partner_involutive a t)⟩

/-- Add each mate edge to the complete signed lift of the cloned base and
delete each within-sheet matching edge. -/
def switched (S : SimpleGraph (Fin n)) : SimpleGraph (Vertex n) where
  Adj u v := (u.1 = v.1 ∧ u.2 ≠ v.2) ∨
    (u.1 ≠ v.1 ∧ (u.2 ≠ v.2 ↔ S.Adj u.1.1 v.1.1) ∧ ¬ removed u v)
  symm := ⟨by
    intro u v h
    rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂, h₃⟩
    · exact Or.inl ⟨h₁.symm, h₂.symm⟩
    · exact Or.inr ⟨h₁.symm, ne_comm.trans (h₂.trans (S.adj_comm _ _)),
        fun h => h₃ (removed_symm h)⟩⟩
  loopless := ⟨fun _ h => h.elim (fun h => h.2 rfl) (fun h => h.1 rfl)⟩

variable (S : SimpleGraph (Fin n))

instance [DecidableRel S.Adj] : DecidableRel (switched S).Adj := fun u v => by
  change Decidable ((u.1 = v.1 ∧ u.2 ≠ v.2) ∨
    (u.1 ≠ v.1 ∧ (u.2 ≠ v.2 ↔ S.Adj u.1.1 v.1.1) ∧
      ¬ (u.2 = v.2 ∧ deletedBase u = v.1)))
  infer_instance

theorem deletedBase_ne (u : Vertex n) : deletedBase u ≠ u.1 :=
  fun h => partner_ne u.2 u.1.2 (congrArg Prod.snd h)

theorem neighbor_not_deleted {u v : Vertex n} (h : (switched S).Adj u v) :
    v.1 ≠ deletedBase u := by
  intro hv
  rcases h with ⟨he, _⟩ | ⟨_, he, hr⟩
  · exact deletedBase_ne u (hv.symm.trans he.symm)
  · have hi : v.1.1 = u.1.1 := by rw [hv]; rfl
    have hs : u.2 = v.2 := by
      by_contra hn
      have hh := he.mp hn
      rw [hi] at hh
      exact S.loopless.irrefl _ hh
    exact hr ⟨hs, hv.symm⟩

private theorem bool_eq_of_ne_iff {a b c : Bool} (h : (a ≠ b) ↔ (a ≠ c)) :
    b = c := by
  cases a <;> cases b <;> cases c <;> simp_all

theorem neighbor_base_injective {u v w : Vertex n}
    (hv : (switched S).Adj u v) (hw : (switched S).Adj u w) (h : v.1 = w.1) : v = w := by
  refine Prod.ext h (bool_eq_of_ne_iff (a := u.2) ?_)
  rcases hv with ⟨hv, ha⟩ | ⟨hv, ha, _⟩ <;>
    rcases hw with ⟨hw, hb⟩ | ⟨hw, hb, _⟩
  · exact iff_of_true ha hb
  · exact (hw (hv.trans h)).elim
  · exact (hv (hw.trans h.symm)).elim
  · rw [← h] at hb
    exact ha.trans hb.symm

variable [DecidableRel S.Adj]

/-- The switched lift has degree half its order minus one. -/
theorem degree (u : Vertex n) : (switched S).degree u = 4 * n - 1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  calc
    ((switched S).neighborFinset u).card =
        ((Finset.univ : Finset (Clone n)).erase (deletedBase u)).card := by
      apply Finset.card_bij (fun v _ => v.1)
      · intro v hv
        exact Finset.mem_erase.mpr
          ⟨neighbor_not_deleted S ((SimpleGraph.mem_neighborFinset _ _ _).mp hv),
            Finset.mem_univ _⟩
      · intro v hv w hw h
        exact neighbor_base_injective S ((SimpleGraph.mem_neighborFinset _ _ _).mp hv)
          ((SimpleGraph.mem_neighborFinset _ _ _).mp hw) h
      · intro x hx
        have hxd := (Finset.mem_erase.mp hx).1
        by_cases hxu : u.1 = x
        · refine ⟨(x, !u.2), (SimpleGraph.mem_neighborFinset _ _ _).mpr ?_, rfl⟩
          exact Or.inl ⟨hxu, by change u.2 ≠ !u.2; cases u.2 <;> decide⟩
        · refine ⟨(x, if S.Adj u.1.1 x.1 then !u.2 else u.2),
            (SimpleGraph.mem_neighborFinset _ _ _).mpr ?_, rfl⟩
          exact Or.inr ⟨hxu, by by_cases h : S.Adj u.1.1 x.1 <;>
            cases u.2 <;> simp [h], fun h => hxd h.2.symm⟩
    _ = 4 * n - 1 := by simp [Fintype.card_prod, Nat.mul_comm]

omit [DecidableRel S.Adj] in
theorem opposite_sheet_walk {u v : Vertex n} (hs : u.2 ≠ v.2) :
    ∃ p : (switched S).Walk u v, p.length ≤ 2 := by
  obtain ⟨x, a⟩ := u
  obtain ⟨y, b⟩ := v
  change a ≠ b at hs
  by_cases hxy : x = y
  · exact ⟨(show (switched S).Adj (x, a) (y, b) from Or.inl ⟨hxy, hs⟩).toWalk,
      by simp⟩
  by_cases hsign : S.Adj x.1 y.1
  · exact ⟨(show (switched S).Adj (x, a) (y, b) from
      Or.inr ⟨hxy, iff_of_true hs hsign, fun h => hs h.1⟩).toWalk, by simp⟩
  by_cases hr : removed (x, a) (y, a)
  · have hr' : ¬ removed (x, b) (y, b) := by
      intro h
      exact partner_distinct hs x.2 ((congrArg Prod.snd hr.2).trans
        (congrArg Prod.snd h.2).symm)
    have hmate : (switched S).Adj (x, a) (x, b) := Or.inl ⟨rfl, hs⟩
    have hh : (switched S).Adj (x, b) (y, b) :=
      Or.inr ⟨hxy, iff_of_false (not_not_intro rfl) hsign, hr'⟩
    exact ⟨.cons hmate hh.toWalk, le_rfl⟩
  · have hh : (switched S).Adj (x, a) (y, a) :=
      Or.inr ⟨hxy, iff_of_false (not_not_intro rfl) hsign, hr⟩
    have hmate : (switched S).Adj (y, a) (y, b) := Or.inl ⟨rfl, hs⟩
    exact ⟨.cons hh hmate.toWalk, le_rfl⟩

theorem same_sheet_bound {d : ℕ} (bound : ∀ v, S.degree v ≤ d)
    (x y : Clone n) (a : Bool) :
    4 * n ≤ (LiftOverlap.overlap (switched S) (x, a) (y, a)).card + (8 * d + 4) := by
  let X : Finset (Clone n) := (S.neighborFinset x.1).product Finset.univ
  let Y : Finset (Clone n) := (S.neighborFinset y.1).product Finset.univ
  let D : Finset (Clone n) := {x, y, deletedBase (x, a), deletedBase (y, a)}
  let bad := (X ∪ Y) ∪ D
  let good := Finset.univ \ bad
  have hx : X.card ≤ 4 * d := by
    dsimp [X]
    rw [Finset.card_product, SimpleGraph.card_neighborFinset_eq_degree]
    have ht : (Finset.univ : Finset Tag).card = 4 := by decide
    rw [ht]
    have h := bound x.1
    omega
  have hy : Y.card ≤ 4 * d := by
    dsimp [Y]
    rw [Finset.card_product, SimpleGraph.card_neighborFinset_eq_degree]
    have ht : (Finset.univ : Finset Tag).card = 4 := by decide
    rw [ht]
    have h := bound y.1
    omega
  have hD : D.card ≤ 4 := by
    have h1 := Finset.card_insert_le x ({y, deletedBase (x, a), deletedBase (y, a)} :
      Finset (Clone n))
    have h2 := Finset.card_insert_le y ({deletedBase (x, a), deletedBase (y, a)} :
      Finset (Clone n))
    have h3 := Finset.card_insert_le (deletedBase (x, a)) ({deletedBase (y, a)} :
      Finset (Clone n))
    rw [Finset.card_singleton] at h3
    dsimp [D]
    omega
  have hbad : bad.card ≤ 8 * d + 4 := by
    have h1 := Finset.card_union_le X Y
    have h2 := Finset.card_union_le (X ∪ Y) D
    dsimp [bad]
    omega
  have hsum : good.card + bad.card = 4 * n := by
    calc
      good.card + bad.card = (Finset.univ : Finset (Clone n)).card :=
        Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _)
      _ = 4 * n := by simp [Fintype.card_prod, Nat.mul_comm]
  have hgood : good.card ≤ (LiftOverlap.overlap (switched S) (x, a) (y, a)).card := by
    apply Finset.card_le_card_of_injOn (fun z => (z, a))
    · intro z hz
      have hzb : z ∉ bad := (Finset.mem_sdiff.mp hz).2
      have hn : z ∉ X ∧ z ∉ Y ∧ z ∉ D := by
        simpa [bad, not_or, and_assoc] using hzb
      have hnD : z ≠ x ∧ z ≠ y ∧ z ≠ deletedBase (x, a) ∧
          z ≠ deletedBase (y, a) := by
        simpa [D, not_or, and_assoc] using hn.2.2
      have hxs : ¬ S.Adj x.1 z.1 := by
        intro h
        exact hn.1 (Finset.mem_product.mpr
          ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr h, Finset.mem_univ _⟩)
      have hys : ¬ S.Adj y.1 z.1 := by
        intro h
        exact hn.2.1 (Finset.mem_product.mpr
          ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr h, Finset.mem_univ _⟩)
      exact (LiftOverlap.mem_overlap _).mpr
        ⟨Or.inr ⟨hnD.1.symm, iff_of_false (not_not_intro rfl) hxs,
          fun h => hnD.2.2.1 h.2.symm⟩,
        Or.inr ⟨hnD.2.1.symm, iff_of_false (not_not_intro rfl) hys,
          fun h => hnD.2.2.2 h.2.symm⟩⟩
    · intro z _ w _ h
      exact congrArg Prod.fst h
  omega

/-- The switched graph has a walk of length at most two between every pair. -/
theorem walk_length_le_two {d : ℕ} (bound : ∀ v, S.degree v ≤ d)
    (large : 8 * d + 4 < 4 * n) (u v : Vertex n) :
    ∃ p : (switched S).Walk u v, p.length ≤ 2 := by
  obtain ⟨x, a⟩ := u
  obtain ⟨y, b⟩ := v
  by_cases h : a = b
  · subst b
    have hl := same_sheet_bound S bound x y a
    have hp : 0 < (LiftOverlap.overlap (switched S) (x, a) (y, a)).card := by omega
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hp
    obtain ⟨hu, hv⟩ := (LiftOverlap.mem_overlap _).mp hw
    exact ⟨.cons hu hv.symm.toWalk, le_rfl⟩
  · exact opposite_sheet_walk S h

omit [DecidableRel S.Adj] in
theorem deleted_nonadj (u : Vertex n) :
    ¬ (switched S).Adj u (deletedBase u, u.2) := by
  intro h
  rcases h with ⟨_, h⟩ | ⟨_, _, h⟩
  · exact h rfl
  · exact h ⟨rfl, rfl⟩

omit [DecidableRel S.Adj] in
theorem deleted_walk_length_ge_two (u : Vertex n)
    (p : (switched S).Walk u (deletedBase u, u.2)) : 2 ≤ p.length := by
  by_contra h
  have hs : p.length = 0 ∨ p.length = 1 := by omega
  rcases hs with h0 | h1
  · exact deletedBase_ne u (congrArg Prod.fst (p.eq_of_length_eq_zero h0)).symm
  · exact deleted_nonadj S u (p.adj_of_length_eq_one h1)

omit [DecidableRel S.Adj] in
/-- An isomorphism of the sign graphs lifts while fixing tags and sheets. -/
def mapIso {m : ℕ} {T : SimpleGraph (Fin m)} (e : S ≃g T) :
    switched S ≃g switched T where
  toEquiv := (e.toEquiv.prodCongr (Equiv.refl Tag)).prodCongr (Equiv.refl Bool)
  map_rel_iff' := by
    rintro ⟨⟨x, t⟩, a⟩ ⟨⟨y, r⟩, b⟩
    change ((e x, t) = (e y, r) ∧ a ≠ b) ∨
      ((e x, t) ≠ (e y, r) ∧ (a ≠ b ↔ T.Adj (e x) (e y)) ∧
        ¬ (a = b ∧ (e x, partner a t) = (e y, r))) ↔
      ((x, t) = (y, r) ∧ a ≠ b) ∨
      ((x, t) ≠ (y, r) ∧ (a ≠ b ↔ S.Adj x y) ∧
        ¬ (a = b ∧ (x, partner a t) = (y, r)))
    rw [e.map_adj_iff]
    simp only [ne_eq, Prod.mk.injEq, e.injective.eq_iff]

end GraphIsoResearch.DiameterTwoSwitch
