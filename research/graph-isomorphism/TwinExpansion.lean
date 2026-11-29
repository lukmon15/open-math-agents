import TrueTwinQuotient

/-! Expand a looped relation with distinguishable rows by positive multiplicities. -/
namespace GraphIsoResearch.TwinExpansion

open TrueTwinQuotient

variable {C : Type*} (rel : C → C → Prop) (sym : ∀ {a b}, rel a b → rel b a) (w : C → ℕ)

abbrev Vertex := Σ c, Fin (w c)

def graph : SimpleGraph (Vertex w) where
  Adj u v := u ≠ v ∧ rel u.1 v.1
  symm.symm := fun _ _ h => ⟨h.1.symm,sym h.2⟩
  loopless.irrefl := fun _ h => h.1 rfl

instance [DecidableEq C] [DecidableRel rel] : DecidableRel (graph rel sym w).Adj :=
  fun u v => inferInstanceAs (Decidable (u ≠ v ∧ rel u.1 v.1))

variable (refl : ∀ a, rel a a) (sep : ∀ a b, (∀ c, rel a c ↔ rel b c) → a = b)
variable (pos : ∀ c, 0 < w c)

def base (a : C) : Vertex w := ⟨a,0, pos a⟩

include refl in
theorem closed (u v : Vertex w) :
    (u = v ∨ (graph rel sym w).Adj u v) ↔ rel u.1 v.1 := by
  by_cases h : u = v
  · subst v; exact iff_of_true (Or.inl rfl) (refl _)
  · simp [graph,h]

include refl sep pos in
theorem twins_iff (u v : Vertex w) :
    TwinMatching.Twins (graph rel sym w) u v ↔ u.1 = v.1 := by
  constructor
  · intro h
    apply sep
    intro c
    simpa only [closed rel sym w refl,base] using h (base w pos c)
  · intro h z
    simp only [closed rel sym w refl,h]

variable [Fintype C] [DecidableEq C] [DecidableRel rel]

def cell (a : C) : RowClass (graph rel sym w) := rowClass _ (base w pos a)

include refl sep in
noncomputable def cells : C ≃ RowClass (graph rel sym w) := by
  apply Equiv.ofBijective (cell rel sym w pos)
  constructor
  · intro a b h
    exact (twins_iff rel sym w refl sep pos _ _).mp ((rowClass_eq_iff _ _ _).mp h)
  · intro c
    obtain ⟨u,_,hu⟩ := Finset.mem_image.mp c.property
    refine ⟨u.1,?_⟩
    have h : cell rel sym w pos u.1 = rowClass (graph rel sym w) u :=
      (rowClass_eq_iff _ _ _).mpr ((twins_iff rel sym w refl sep pos _ _).mpr rfl)
    exact h.trans (Subtype.ext hu)

include refl sep in
theorem weight_cell (a : C) :
    weight (graph rel sym w) (cell rel sym w pos a) = w a := by
  classical
  rw [weight_eq_card]
  let F := {v : Vertex w // rowClass (graph rel sym w) v = cell rel sym w pos a}
  have part (v : Vertex w) :
      rowClass (graph rel sym w) v = cell rel sym w pos a ↔ v.1 = a :=
    (rowClass_eq_iff _ _ _).trans (twins_iff rel sym w refl sep pos _ _)
  let f : Fin (w a) → F := fun i => ⟨⟨a,i⟩,(part _).mpr rfl⟩
  have inj : Function.Injective f := by
    intro x y h
    exact Fin.ext (congrArg (fun z : F => z.1.2.val) h)
  have surj : Function.Surjective f := by
    rintro ⟨⟨c,i⟩,hc⟩
    have eq : c = a := (part _).mp hc
    subst c
    exact ⟨i,rfl⟩
  simpa only [Fintype.card_fin] using (Fintype.card_congr (Equiv.ofBijective f ⟨inj,surj⟩)).symm

include refl in
theorem linked_cell (a b : C) :
    linked (graph rel sym w) (cell rel sym w pos a) (cell rel sym w pos b) ↔ rel a b :=
  (linked_rows _ _ _).trans (closed rel sym w refl _ _)

end GraphIsoResearch.TwinExpansion
