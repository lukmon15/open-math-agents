import TwinMatching
import SeparatorTwins
import Mathlib.Tactic

namespace GraphIsoResearch.TrueTwinQuotient
open TwinMatching

variable {V W : Type*}

def twinSetoid (G : SimpleGraph V) : Setoid V where
  r := Twins G
  iseqv := ⟨fun _ _ => Iff.rfl, fun h z => (h z).symm,
    fun h k z => (h z).trans (k z)⟩

abbrev Class (G : SimpleGraph V) := Quotient (twinSetoid G)

def classOf (G : SimpleGraph V) (v : V) : Class G := Quotient.mk _ v

noncomputable def representative (G : SimpleGraph V) (c : Class G) : V := Quotient.out c

theorem class_representative (G : SimpleGraph V) (c : Class G) :
    classOf G (representative G c) = c := Quotient.out_eq c

theorem class_eq_iff (G : SimpleGraph V) (x y : V) :
    classOf G x = classOf G y ↔ Twins G x y :=
  by
    change Quotient.mk (twinSetoid G) x = Quotient.mk (twinSetoid G) y ↔ _
    exact ⟨Quotient.exact, fun h => Quotient.sound h⟩

/-- Different twin classes are adjacent exactly when any representatives are. -/
def quotientGraph (G : SimpleGraph V) : SimpleGraph (Class G) where
  Adj a b := a ≠ b ∧ G.Adj (representative G a) (representative G b)
  symm.symm := by intro a b h; exact ⟨h.1.symm,h.2.symm⟩
  loopless.irrefl := by intro a h; exact h.1 rfl

theorem same_class_adj (G : SimpleGraph V) (x y : V)
    (h : classOf G x = classOf G y) (hne : x ≠ y) : G.Adj x y := by
  have twins := (class_eq_iff G x y).mp h
  have self : y = y ∨ G.Adj y y := Or.inl rfl
  rcases (twins y).mpr self with eq | edge
  · exact (hne eq).elim
  · exact edge

theorem adj_left_twin (G : SimpleGraph V) (x x' y : V)
    (t : Twins G x x') (different : classOf G x ≠ classOf G y) :
    G.Adj x y ↔ G.Adj x' y := by
  have hxy : x ≠ y := fun h => different (by rw [h])
  have hx'y : x' ≠ y := by
    intro h
    apply different
    calc
      classOf G x = classOf G x' := (class_eq_iff G x x').mpr t
      _ = classOf G y := by rw [h]
  simpa [hxy, hx'y] using t y

theorem quotient_adj_iff (G : SimpleGraph V) (x y : V)
    (different : classOf G x ≠ classOf G y) :
    (quotientGraph G).Adj (classOf G x) (classOf G y) ↔ G.Adj x y := by
  have hx : Twins G x (representative G (classOf G x)) :=
    (class_eq_iff G _ _).mp (class_representative G _).symm
  have hy : Twins G y (representative G (classOf G y)) :=
    (class_eq_iff G _ _).mp (class_representative G _).symm
  have first := adj_left_twin G x (representative G (classOf G x)) y hx different
  have second := adj_left_twin G y (representative G (classOf G y))
    (representative G (classOf G x)) hy (by simpa [class_representative] using different.symm)
  change (_ ∧ G.Adj (representative G (classOf G x)) (representative G (classOf G y))) ↔ _
  rw [and_iff_right different]
  have hsecond : G.Adj (representative G (classOf G x)) (representative G (classOf G y)) ↔
      G.Adj (representative G (classOf G x)) y := by
    simpa only [G.adj_comm] using second.symm
  exact hsecond.trans first.symm

section Rows
variable [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def RowClass := ↥(Finset.univ.image (SeparatorTwins.row G))

instance : Fintype (RowClass G) :=
  inferInstanceAs (Fintype ↥(Finset.univ.image (SeparatorTwins.row G)))

instance : DecidableEq (RowClass G) :=
  inferInstanceAs (DecidableEq ↥(Finset.univ.image (SeparatorTwins.row G)))

def rowClass (v : V) : RowClass G :=
  ⟨SeparatorTwins.row G v, Finset.mem_image.mpr ⟨v, Finset.mem_univ _, rfl⟩⟩

theorem row_eq_twins (x y : V) :
    SeparatorTwins.row G x = SeparatorTwins.row G y ↔ Twins G x y := by
  simp only [Finset.ext_iff, SeparatorTwins.row, Finset.mem_insert, SimpleGraph.mem_neighborFinset]
  simp only [Twins, eq_comm]

/-- The actual finite, executable closed-neighborhood rows are the twin quotient. -/
noncomputable def quotientRows : Class G ≃ RowClass G where
  toFun := Quotient.lift (rowClass G) (by
    intro x y h
    apply Subtype.ext
    exact (row_eq_twins G x y).mpr h)
  invFun c := classOf G ((Finset.mem_image.mp c.property).choose)
  left_inv := by
    intro q
    induction q using Quotient.inductionOn with
    | _ x =>
      apply (class_eq_iff G _ _).mpr
      apply (row_eq_twins G _ _).mp
      exact (Finset.mem_image.mp (rowClass G x).property).choose_spec.2
  right_inv := by
    intro c
    apply Subtype.ext
    exact (Finset.mem_image.mp c.property).choose_spec.2

@[simp] theorem quotientRows_classOf (x : V) : quotientRows G (classOf G x) = rowClass G x := rfl

/-- Each row-class multiplicity is a finite, directly computable count. -/
def weight (c : RowClass G) : ℕ :=
  (Finset.univ.filter (fun v => SeparatorTwins.row G v = c.val)).card

/-- Looped adjacency on row classes, expressed only through the input graph. -/
def linked (a b : RowClass G) : Prop :=
  ∃ v : V, SeparatorTwins.row G v = b.val ∧ v ∈ a.val

instance : DecidableRel (linked G) := by
  unfold linked
  infer_instance

theorem rowClass_eq_iff (x y : V) : rowClass G x = rowClass G y ↔ Twins G x y := by
  rw [← row_eq_twins G x y]
  exact Subtype.ext_iff

theorem linked_rows (x y : V) : linked G (rowClass G x) (rowClass G y) ↔ x = y ∨ G.Adj x y := by
  constructor
  · rintro ⟨z,hrow,hmem⟩
    have t : Twins G z y := (row_eq_twins G z y).mp hrow
    change z ∈ SeparatorTwins.row G x at hmem
    have hzx : z = x ∨ G.Adj z x := by
      simpa [SeparatorTwins.row, eq_comm, G.adj_comm] using hmem
    have hyx := (t x).mp hzx
    simpa only [eq_comm, G.adj_comm] using hyx
  · intro h
    refine ⟨y,rfl,?_⟩
    change y ∈ SeparatorTwins.row G x
    simpa [SeparatorTwins.row, eq_comm] using h

open scoped Classical in
theorem weight_eq_card (c : RowClass G) :
    weight G c = Fintype.card {v : V // rowClass G v = c} := by
  rw [Fintype.card_subtype]
  unfold weight
  congr 1
  ext v
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  change (rowClass G v).val = c.val ↔ rowClass G v = c
  exact Subtype.ext_iff.symm

variable [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj]

/-- Weight- and link-preserving row-class maps lift to graph isomorphisms. -/
noncomputable def liftRows (e : RowClass G ≃ RowClass H)
    (sizes : ∀ c, weight G c = weight H (e c))
    (links : ∀ a b, linked G a b ↔ linked H (e a) (e b)) : G ≃g H := by
  classical
  let fibers (c : RowClass G) : {v : V // rowClass G v = c} ≃
      {w : W // rowClass H w = e c} := Fintype.equivOfCardEq (by
        rw [← weight_eq_card G, ← weight_eq_card H]
        exact sizes c)
  let f : V ≃ W := (Equiv.sigmaFiberEquiv (rowClass G)).symm.trans
    ((Equiv.sigmaCongr e fibers).trans (Equiv.sigmaFiberEquiv (rowClass H)))
  have maps (v : V) : rowClass H (f v) = e (rowClass G v) := by
    exact (fibers (rowClass G v) ⟨v,rfl⟩).property
  refine ⟨f, ?_⟩
  intro x y
  by_cases same : x = y
  · subst y
    simp
  by_cases cell : rowClass G x = rowClass G y
  · have hG : G.Adj x y := by
      apply same_class_adj G x y _ same
      exact (class_eq_iff G x y).mpr ((rowClass_eq_iff G x y).mp cell)
    have hcell : rowClass H (f x) = rowClass H (f y) := by rw [maps, maps, cell]
    have hH : H.Adj (f x) (f y) := by
      apply same_class_adj H (f x) (f y) _ (fun h => same (f.injective h))
      exact (class_eq_iff H _ _).mpr ((rowClass_eq_iff H _ _).mp hcell)
    exact iff_of_true hH hG
  · have hlink := links (rowClass G x) (rowClass G y)
    rw [← maps x, ← maps y, linked_rows, linked_rows] at hlink
    have hfne : f x ≠ f y := fun h => same (f.injective h)
    simpa [same, hfne] using hlink.symm

/-- Every graph isomorphism induces an equivalence of its true-twin rows. -/
noncomputable def inducedRows (f : G ≃g H) : RowClass G ≃ RowClass H :=
  (quotientRows G).symm.trans ((Quotient.congr f.toEquiv
    (fun x y => (twins_iso G H f x y).symm)).trans (quotientRows H))

@[simp] theorem inducedRows_apply (f : G ≃g H) (x : V) :
    inducedRows G H f (rowClass G x) = rowClass H (f x) := by
  rw [← quotientRows_classOf G x]
  change quotientRows H ((Quotient.congr f.toEquiv (fun x y => (twins_iso G H f x y).symm))
    ((quotientRows G).symm (quotientRows G (classOf G x)))) = _
  rw [Equiv.symm_apply_apply]
  rfl

noncomputable def inducedFiber (f : G ≃g H) (c : RowClass G) :
    {v : V // rowClass G v = c} ≃ {w : W // rowClass H w = inducedRows G H f c} where
  toFun x := ⟨f x.val, by rw [← inducedRows_apply, x.property]⟩
  invFun y := ⟨f.symm y.val, by
    apply (inducedRows G H f).injective
    rw [inducedRows_apply, RelIso.apply_symm_apply]
    exact y.property⟩
  left_inv x := Subtype.ext (f.symm_apply_apply x.val)
  right_inv y := Subtype.ext (f.apply_symm_apply y.val)

open scoped Classical in
theorem inducedRows_weight (f : G ≃g H) (c : RowClass G) :
    weight G c = weight H (inducedRows G H f c) := by
  rw [weight_eq_card, weight_eq_card]
  exact Fintype.card_congr (inducedFiber G H f c)

theorem inducedRows_linked (f : G ≃g H) (a b : RowClass G) :
    linked G a b ↔ linked H (inducedRows G H f a) (inducedRows G H f b) := by
  obtain ⟨x,_,hx⟩ := Finset.mem_image.mp a.property
  obtain ⟨y,_,hy⟩ := Finset.mem_image.mp b.property
  have ha : rowClass G x = a := Subtype.ext hx
  have hb : rowClass G y = b := Subtype.ext hy
  rw [← ha, ← hb, inducedRows_apply, inducedRows_apply, linked_rows, linked_rows]
  simp only [f.injective.eq_iff, f.map_rel_iff]

/-- Finite graphs are isomorphic exactly when their distinct closed rows can
be matched preserving both multiplicities and the looped row-link relation. -/
theorem row_iso_iff : Nonempty (G ≃g H) ↔
    ∃ e : RowClass G ≃ RowClass H,
      (∀ c, weight G c = weight H (e c)) ∧
      (∀ a b, linked G a b ↔ linked H (e a) (e b)) := by
  constructor
  · rintro ⟨f⟩
    exact ⟨inducedRows G H f, inducedRows_weight G H f, inducedRows_linked G H f⟩
  · rintro ⟨e,sz,ln⟩
    exact ⟨liftRows G H e sz ln⟩

end Rows
end GraphIsoResearch.TrueTwinQuotient
