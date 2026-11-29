import LiftCancellation
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Sum
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Tactic

namespace GraphIsoResearch.SparseExteriorPadding

variable {V W : Type*}

def tripleCone (G : SimpleGraph V) : SimpleGraph (Option (Option (Option V))) :=
  GraphCone.cone (GraphCone.cone (GraphCone.cone G))

def matching (t : ℕ) : SimpleGraph (Fin t × Bool) where
  Adj a b := a.1 = b.1 ∧ a.2 ≠ b.2
  symm.symm := by intro a b h; exact ⟨h.1.symm,h.2.symm⟩
  loopless.irrefl := by intro a h; exact h.2 rfl

def padded (G : SimpleGraph V) (t : ℕ) : SimpleGraph (Option (Option (Option V)) ⊕ (Fin t × Bool)) :=
  tripleCone G ⊕g matching t

/-- Every vertex of a triple cone has two distinct neighbors, including when
its original vertex type is empty. -/
theorem core_two_neighbors (G : SimpleGraph V) (x : Option (Option (Option V))) :
    ∃ a b, a ≠ b ∧ (tripleCone G).Adj x a ∧ (tripleCone G).Adj x b := by
  cases x with
  | none => exact ⟨some none, some (some none), by (intro h; cases h), trivial, trivial⟩
  | some x =>
    cases x with
    | none => exact ⟨none, some (some none), by (intro h; cases h), trivial, trivial⟩
    | some x =>
      exact ⟨none, some none, by (intro h; cases h), trivial, trivial⟩

/-- Every matching vertex has exactly one neighbor. -/
theorem matching_unique (t : ℕ) (x : Fin t × Bool) :
    ∃! y, (matching t).Adj x y := by
  refine ⟨(x.1,!x.2), ⟨rfl, by cases x.2 <;> simp⟩, ?_⟩
  intro y hy
  apply Prod.ext
  · exact hy.1.symm
  · have hn := hy.2
    cases hx : x.2 <;> cases hy : y.2 <;> simp_all

private lemma image_core {G : SimpleGraph V} {H : SimpleGraph W} {m k : ℕ}
    (f : padded G m ≃g padded H k) (x : Option (Option (Option V))) :
    ∃ y : Option (Option (Option W)), f (.inl x) = .inl y := by
  obtain ⟨a,b,hab,ha,hb⟩ := core_two_neighbors G x
  have ha' : (padded H k).Adj (f (.inl x)) (f (.inl a)) := f.map_rel_iff.mpr ha
  have hb' : (padded H k).Adj (f (.inl x)) (f (.inl b)) := f.map_rel_iff.mpr hb
  cases hx : f (.inl x) with
  | inl y => exact ⟨y,rfl⟩
  | inr y =>
    rw [hx] at ha' hb'
    cases hfa : f (.inl a) with
    | inl z => rw [hfa] at ha'; cases ha'
    | inr za =>
      cases hfb : f (.inl b) with
      | inl z => rw [hfb] at hb'; cases hb'
      | inr zb =>
        rw [hfa] at ha'
        rw [hfb] at hb'
        obtain ⟨_,_,unique⟩ := matching_unique k y
        have eq : za = zb := (unique za ha').trans (unique zb hb').symm
        have : f (.inl a) = f (.inl b) := by rw [hfa,hfb,eq]
        exact (hab (Sum.inl.inj (f.injective this))).elim

/-- Any padded isomorphism restricts to the unique two-neighbor core, even
if the numbers of matching components differ. -/
noncomputable def restrictCore {G : SimpleGraph V} {H : SimpleGraph W} {m k : ℕ}
    (f : padded G m ≃g padded H k) : tripleCone G ≃g tripleCone H where
  toEquiv := {
    toFun := fun v => (image_core f v).choose
    invFun := fun w => (image_core f.symm w).choose
    left_inv := by
      intro v
      apply Sum.inl.inj (β := Fin m × Bool)
      rw [← (image_core f.symm _).choose_spec, ← (image_core f v).choose_spec]
      simp
    right_inv := by
      intro w
      apply Sum.inl.inj (β := Fin k × Bool)
      rw [← (image_core f _).choose_spec, ← (image_core f.symm w).choose_spec]
      simp }
  map_rel_iff' := by
    intro x y
    have hx := (image_core f x).choose_spec
    have hy := (image_core f y).choose_spec
    have h := f.map_rel_iff (a := .inl x) (b := .inl y)
    rw [hx, hy] at h
    exact h

theorem cancel {G : SimpleGraph V} {H : SimpleGraph W} {m k : ℕ}
    (f : padded G m ≃g padded H k) : Nonempty (G ≃g H) := by
  let e := restrictCore f
  exact ⟨GraphCone.unconeIso (GraphCone.unconeIso (GraphCone.unconeIso e))⟩

theorem iso_iff (G : SimpleGraph V) (H : SimpleGraph W) (t : ℕ) :
    Nonempty (padded G t ≃g padded H t) ↔ Nonempty (G ≃g H) := by
  constructor
  · rintro ⟨f⟩
    exact cancel f
  · rintro ⟨f⟩
    refine ⟨SimpleGraph.Iso.sumCongr ?_ (SimpleGraph.Iso.refl)⟩
    exact GraphCone.coneIso (GraphCone.coneIso (GraphCone.coneIso f))

instance matchingDecidable (t : ℕ) : DecidableRel (matching t).Adj := by
  intro x y
  exact inferInstanceAs (Decidable (x.1 = y.1 ∧ x.2 ≠ y.2))

instance tripleConeDecidable (G : SimpleGraph V) [DecidableRel G.Adj] :
    DecidableRel (tripleCone G).Adj := by
  change DecidableRel (GraphCone.cone (GraphCone.cone (GraphCone.cone G))).Adj
  infer_instance

instance sumDecidable (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel H.Adj] :
    DecidableRel (G ⊕g H).Adj := by
  intro x y
  cases x <;> cases y <;> simp <;> infer_instance

instance paddedDecidable (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℕ) :
    DecidableRel (padded G t).Adj := by
  intro x y
  cases x <;> cases y <;> simp [padded] <;> infer_instance

section Finite
variable [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
variable (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel H.Adj]

private theorem sum_degree_left (x : V) : (G ⊕g H).degree (.inl x) = G.degree x := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  symm
  apply Finset.card_bij (fun y _ => Sum.inl y)
  · intro y hy
    exact ((G ⊕g H).mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp hy)
  · intro a ha b hb hab
    exact Sum.inl.inj hab
  · intro z hz
    have h := ((G ⊕g H).mem_neighborFinset _ _).mp hz
    cases z with
    | inl z => exact ⟨z, (G.mem_neighborFinset _ _).mpr h, rfl⟩
    | inr z => cases h

private theorem sum_degree_right (x : W) : (G ⊕g H).degree (.inr x) = H.degree x := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  symm
  apply Finset.card_bij (fun y _ => Sum.inr y)
  · intro y hy
    exact ((G ⊕g H).mem_neighborFinset _ _).mpr ((H.mem_neighborFinset _ _).mp hy)
  · intro a ha b hb hab
    exact Sum.inr.inj hab
  · intro z hz
    have h := ((G ⊕g H).mem_neighborFinset _ _).mp hz
    cases z with
    | inl z => cases h
    | inr z => exact ⟨z, (H.mem_neighborFinset _ _).mpr h, rfl⟩

/-- Disjoint graph union adds edge counts. -/
theorem sum_edges : (G ⊕g H).edgeFinset.card = G.edgeFinset.card + H.edgeFinset.card := by
  classical
  have a := (G ⊕g H).sum_degrees_eq_twice_card_edges
  rw [Fintype.sum_sum_type] at a
  have hl : (∑ x : V, (G ⊕g H).degree (.inl x)) = ∑ x : V, G.degree x :=
    Finset.sum_congr rfl (fun x _ => sum_degree_left G H x)
  have hr : (∑ x : W, (G ⊕g H).degree (.inr x)) = ∑ x : W, H.degree x :=
    Finset.sum_congr rfl (fun x _ => sum_degree_right G H x)
  simp_rw [← SimpleGraph.card_neighborSet_eq_degree] at a hl hr
  simp_rw [← Nat.card_eq_fintype_card] at a hl hr
  rw [hl, hr] at a
  have hg := G.sum_degrees_eq_twice_card_edges
  have hh := H.sum_degrees_eq_twice_card_edges
  simp_rw [← SimpleGraph.card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card] at hg hh
  rw [hg, hh] at a
  omega

private theorem matching_degree (t : ℕ) (x : Fin t × Bool) : (matching t).degree x = 1 := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  apply Finset.card_eq_one.mpr
  obtain ⟨y, hy, unique⟩ := matching_unique t x
  refine ⟨y, ?_⟩
  ext z
  simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
  constructor
  · exact unique z
  · rintro rfl; exact hy

theorem matching_edges (t : ℕ) : (matching t).edgeFinset.card = t := by
  classical
  have h := (matching t).sum_degrees_eq_twice_card_edges
  have hs : (∑ x : Fin t × Bool, (matching t).degree x) = 2 * t := by
    simp [matching_degree, Fintype.card_prod, Nat.mul_comm]
  simp_rw [← SimpleGraph.card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card] at h hs
  rw [hs] at h
  omega

/-- The cone adds exactly one edge per old vertex. -/
theorem cone_edges : (GraphCone.cone G).edgeFinset.card = G.edgeFinset.card + Fintype.card V := by
  classical
  have hd0 : (GraphCone.cone G).degree none = Fintype.card V := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have he : (GraphCone.cone G).neighborFinset none = Finset.univ.image some := by
      ext z
      rw [(GraphCone.cone G).mem_neighborFinset none z]
      cases z <;> simp [GraphCone.cone]
    rw [he, Finset.card_image_of_injective _ (Option.some_injective _), Finset.card_univ]
  have hd1 (v : V) : (GraphCone.cone G).degree (some v) = G.degree v + 1 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    have he : (GraphCone.cone G).neighborFinset (some v) = insert none ((G.neighborFinset v).image some) := by
      ext z
      rw [(GraphCone.cone G).mem_neighborFinset (some v) z]
      cases z <;> simp [GraphCone.cone, eq_comm]
    have hn : none ∉ (G.neighborFinset v).image some := by simp
    rw [he, Finset.card_insert_of_notMem hn, Finset.card_image_of_injective _ (Option.some_injective _)]
  have h := (GraphCone.cone G).sum_degrees_eq_twice_card_edges
  rw [Fintype.sum_option] at h
  simp_rw [← SimpleGraph.card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card] at h
  have h0 : Nat.card ((GraphCone.cone G).neighborSet none) = Fintype.card V := by
    calc
      _ = (GraphCone.cone G).degree none := by rw [Nat.card_eq_fintype_card, SimpleGraph.card_neighborSet_eq_degree]
      _ = _ := hd0
  have h1 (v : V) : Nat.card ((GraphCone.cone G).neighborSet (some v)) =
      Nat.card (G.neighborSet v) + 1 := by
    calc
      _ = (GraphCone.cone G).degree (some v) := by rw [Nat.card_eq_fintype_card, SimpleGraph.card_neighborSet_eq_degree]
      _ = G.degree v + 1 := hd1 v
      _ = _ := by rw [Nat.card_eq_fintype_card, SimpleGraph.card_neighborSet_eq_degree]
  rw [h0] at h
  simp_rw [h1] at h
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h
  change Fintype.card V + ((∑ x : V, Nat.card (G.neighborSet x)) + Fintype.card V) =
    2 * (GraphCone.cone G).edgeFinset.card at h
  have hg := G.sum_degrees_eq_twice_card_edges
  simp_rw [← SimpleGraph.card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card] at hg
  rw [hg] at h
  omega

/-- The exact number of isolated K₂ components needed to normalize E+1=V. -/
def excess (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  G.edgeFinset.card + 2 * Fintype.card V + 1

def encode (G : SimpleGraph V) [DecidableRel G.Adj] := padded G (excess G)

instance encodeDecidable (G : SimpleGraph V) [DecidableRel G.Adj] : DecidableRel (encode G).Adj := by
  change DecidableRel (padded G (excess G)).Adj
  infer_instance

theorem triple_edges : (tripleCone G).edgeFinset.card =
    G.edgeFinset.card + 3 * Fintype.card V + 3 := by
  change (GraphCone.cone (GraphCone.cone (GraphCone.cone G))).edgeFinset.card = _
  rw [cone_edges, cone_edges, cone_edges]
  simp only [Fintype.card_option]
  omega

theorem excess_eq_core : excess G =
    (tripleCone G).edgeFinset.card + 1 - Fintype.card (Option (Option (Option V))) := by
  rw [excess, triple_edges]
  simp only [Fintype.card_option]
  omega

omit [DecidableEq V] in
theorem excess_ge_three [Nonempty V] : 3 ≤ excess G := by
  have h : 0 < Fintype.card V := Fintype.card_pos
  dsimp [excess]
  omega

theorem encode_edges : (encode G).edgeFinset.card + 1 =
    Fintype.card (Option (Option (Option V)) ⊕ (Fin (excess G) × Bool)) := by
  change ((tripleCone G) ⊕g matching (excess G)).edgeFinset.card + 1 = _
  rw [sum_edges, matching_edges, triple_edges]
  conv_rhs => rw [← Nat.card_eq_fintype_card, Nat.card_sum, Nat.card_prod]
  simp only [Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_fin,
    Fintype.card_bool, excess]
  omega

omit [DecidableEq V] in
/-- Every padded vertex has a neighbor. -/
theorem padded_has_neighbor (x : Option (Option (Option V)) ⊕ (Fin (excess G) × Bool)) :
    ∃ y, (encode G).Adj x y := by
  cases x with
  | inl x =>
    obtain ⟨a,b,hne,ha,hb⟩ := core_two_neighbors G x
    exact ⟨.inl a, ha⟩
  | inr x =>
    obtain ⟨y,hy,_⟩ := matching_unique (excess G) x
    exact ⟨.inr y, hy⟩

omit [DecidableEq V] in
theorem encode_degree_pos (x : Option (Option (Option V)) ⊕ (Fin (excess G) × Bool)) :
    0 < (encode G).degree x :=
  ((encode G).degree_pos_iff_exists_adj x).mpr (padded_has_neighbor G x)

omit [DecidableEq V] in
/-- Each matching component is an isolated edge; distinct indices give
disjoint components. -/
theorem isolated_matching_edge (i : Fin (excess G)) :
    (encode G).Adj (.inr (i,false)) (.inr (i,true)) ∧
    (∀ z, (encode G).Adj (.inr (i,false)) z → z = .inr (i,true)) ∧
    (∀ z, (encode G).Adj (.inr (i,true)) z → z = .inr (i,false)) := by
  refine ⟨⟨rfl, by simp⟩, ?_, ?_⟩
  · intro z hz
    cases z with
    | inl z => cases hz
    | inr z =>
      rcases z with ⟨j,b⟩
      cases b <;> simp_all [encode, padded, matching]
  · intro z hz
    cases z with
    | inl z => cases hz
    | inr z =>
      rcases z with ⟨j,b⟩
      cases b <;> simp_all [encode, padded, matching]

omit [DecidableEq V] [DecidableEq W] in
theorem encode_iso_iff (H : SimpleGraph W) [DecidableRel H.Adj] :
    Nonempty (encode G ≃g encode H) ↔ Nonempty (G ≃g H) := by
  constructor
  · rintro ⟨f⟩
    exact cancel f
  · rintro ⟨f⟩
    have hs : Fintype.card V = Fintype.card W := Fintype.card_congr f.toEquiv
    have he : G.edgeFinset.card = H.edgeFinset.card := f.card_edgeFinset_eq
    have ht : excess G = excess H := by simp only [excess, hs, he]
    unfold encode
    rw [← ht]
    exact (iso_iff G H (excess G)).mpr ⟨f⟩

end Finite

end GraphIsoResearch.SparseExteriorPadding
