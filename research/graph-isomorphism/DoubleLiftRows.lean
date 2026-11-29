import DoubleLiftConnectivity
import LiftAntipodes
import TrueTwinQuotient

namespace GraphIsoResearch.DoubleLiftRows

open OMA.S_wpc_graph_isomorphism_in_p
open CompleteLift LiftOverlap LiftGeometry LiftCancellation LiftAntipodes
open DoubleLiftConnectivity
open scoped Classical

/-- A signed complete lift with sufficiently small sign degree has distinct
open neighborhoods at all vertices. -/
theorem lift_open_distinct {N d : ℕ} (S : SimpleGraph (Fin N)) [DecidableRel S.Adj]
    (bound : ∀ u, S.degree u ≤ d) (large : 2*d+1 < N)
    (x y : Fin N × Bool) (rows : ∀ w, (lift S).Adj x w ↔ (lift S).Adj y w) :
    x = y := by
  obtain ⟨u,a⟩ := x
  obtain ⟨v,b⟩ := y
  by_cases eq : a = b
  · subst b
    by_contra h
    have huv : u ≠ v := fun e => h (Prod.ext e rfl)
    have no : ¬ (lift S).Adj (u,a) (v,a) := fun adj => (rows (v,a)).mp adj |>.ne rfl
    have sign : S.Adj u v := by
      by_contra hn
      exact no ⟨huv, iff_of_false (not_not_intro rfl) hn⟩
    have flipBit : a ≠ !a := by cases a <;> decide
    have cross : (lift S).Adj (u,a) (v,!a) := ⟨huv,iff_of_true flipBit sign⟩
    exact ((rows (v,!a)).mp cross).1 rfl
  · have overlap_eq : overlap (lift S) (u,a) (v,b) = (lift S).neighborFinset (u,a) := by
      ext z
      rw [mem_overlap, SimpleGraph.mem_neighborFinset]
      exact ⟨And.left, fun h => ⟨h, (rows z).mp h⟩⟩
    have h := opposite_sheet_bound S bound u v eq
    rw [overlap_eq, SimpleGraph.card_neighborFinset_eq_degree, lift_degree S] at h
    omega

/-- The first query already has distinct open neighborhoods, on its official
numbered vertex type. -/
theorem query_open_distinct (g : FiniteGraph)
    (x y : Fin (query g).n)
    (rows : ∀ z, (query g).graph.Adj x z ↔ (query g).graph.Adj y z) : x = y := by
  classical
  let e : (query g).graph ≃g embed g.graph := SimpleGraph.Iso.comap _ _
  let S := signGraph (inputCone g.graph)
  have sb (w : Fin (4*(g.n+1)+3)) : S.degree w ≤ g.n+1 := by
    convert! sign_degree_le (inputCone g.graph) w using 1
    congr 1
    exact Subsingleton.elim _ _
  apply e.injective
  refine lift_open_distinct S sb (by omega) _ _ ?_
  intro z
  obtain ⟨w,rfl⟩ := e.surjective z
  exact e.map_rel_iff.trans ((rows w).trans e.map_rel_iff.symm)

private theorem opposite_closed_distinct {N : ℕ} (S : SimpleGraph (Fin N)) [DecidableRel S.Adj]
    (p : Fin N) (isolated : S.IsIsolated p)
    (x y : Fin N × Bool)
    (rows : closedNeighbors (lift S) x = closedNeighbors (lift S) y) : x.2 = y.2 := by
  have member (z : Fin N × Bool) :
      (p,x.2) ∈ closedNeighbors (lift S) z ↔ z.2 = x.2 := by
    rw [← closed_isolated_sheet S p isolated x.2 z,
      mem_closedNeighbors, mem_closedNeighbors]
    exact or_congr eq_comm ((lift S).adj_comm _ _)
  exact ((member y).mp (rows ▸ (member x).mpr rfl)).symm

/-- For each first-query vertex, both of its distinct lifts in the second query
supply different closed neighborhoods. -/
theorem lifted_core_rows_injective (g : FiniteGraph)
    (e : (queryTwice g).graph ≃g embed (query g).graph) :
    Function.Injective (fun z : Fin (query g).n × Bool =>
      SeparatorTwins.row (queryTwice g).graph (e.symm (signCore (query g) z.1,z.2))) := by
  classical
  let F := query g
  let S := signGraph (inputCone F.graph)
  let c := signCore F
  let p := padRoot F.n
  intro x y eq
  change SeparatorTwins.row (queryTwice g).graph (e.symm (c x.1,x.2)) =
    SeparatorTwins.row (queryTwice g).graph (e.symm (c y.1,y.2)) at eq
  have hl : closedNeighbors (lift S) (c x.1,x.2) =
      closedNeighbors (lift S) (c y.1,y.2) := by
    ext w
    rw [mem_closedNeighbors, mem_closedNeighbors]
    have mem (z : Fin F.n × Bool) :
        (w = (c z.1,z.2) ∨ (lift S).Adj (c z.1,z.2) w) ↔
          e.symm w ∈ SeparatorTwins.row (queryTwice g).graph (e.symm (c z.1,z.2)) := by
      rw [SeparatorTwins.row, Finset.mem_insert, SimpleGraph.mem_neighborFinset]
      exact or_congr e.symm.injective.eq_iff.symm e.symm.map_rel_iff.symm
    exact (mem x).trans ((by rw [eq] : _ ↔ _).trans (mem y).symm)
  have hs := opposite_closed_distinct S p (padRoot_isolated (inputCone F.graph)) _ _ hl
  change x.2 = y.2 at hs
  obtain ⟨x,s⟩ := x
  obtain ⟨y,t⟩ := y
  change s = t at hs
  subst t
  have same := (same_sheet_twins_iff S (c x) (c y) s).mp hl
  refine Prod.ext ?_ rfl
  apply query_open_distinct g
  intro z
  exact c.map_rel_iff.symm.trans ((same (c z)).trans c.map_rel_iff)

/-- This is the class count used by the closed-row search, with the usual
decidable relations on each finite input chosen by classical decidability. -/
noncomputable def rowCount (g : FiniteGraph) : ℕ := by
  classical
  exact (Finset.univ.image (SeparatorTwins.row (queryTwice g).graph)).card

theorem row_count_ge (g : FiniteGraph) : 16*g.n+28 ≤ rowCount g := by
  classical
  let e : (queryTwice g).graph ≃g embed (query g).graph := SimpleGraph.Iso.comap _ _
  let f (z : Fin (query g).n × Bool) :=
    SeparatorTwins.row (queryTwice g).graph (e.symm (signCore (query g) z.1,z.2))
  have hinj : Function.Injective f := lifted_core_rows_injective g e
  unfold rowCount
  have hc := Finset.card_le_card_of_injOn f (s := Finset.univ)
    (t := Finset.univ.image (SeparatorTwins.row (queryTwice g).graph))
    (fun z _ => Finset.mem_image.mpr ⟨e.symm (signCore (query g) z.1,z.2),Finset.mem_univ _,rfl⟩)
    hinj.injOn
  rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
    (query_promise g).1] at hc
  omega

theorem no_constant_row_bound (K : ℕ) : ∃ g : FiniteGraph, K < rowCount g := by
  let g : FiniteGraph := ⟨K,⊥⟩
  have h := row_count_ge g
  exact ⟨g,by change 16*K+28 ≤ rowCount g at h; omega⟩

/-- Adding a universal vertex preserves distinct open neighborhoods. -/
theorem cone_open_distinct {V : Type*} (G : SimpleGraph V)
    (distinct : ∀ x y, (∀ z, G.Adj x z ↔ G.Adj y z) → x = y)
    (a b : Option V)
    (rows : ∀ w, (GraphCone.cone G).Adj a w ↔ (GraphCone.cone G).Adj b w) : a = b := by
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some b => exact ((rows none).mpr trivial).elim
  | some a =>
    cases b with
    | none => exact ((rows none).mp trivial).elim
    | some b => exact congrArg some (distinct a b (fun w => rows (some w)))

private theorem inputCone_open_distinct (g : FiniteGraph)
    (a b : Fin ((query g).n+1))
    (rows : ∀ w, (inputCone (query g).graph).Adj a w ↔ (inputCone (query g).graph).Adj b w) :
    a = b := by
  let e := finSuccEquiv (query g).n
  apply e.injective
  apply cone_open_distinct (query g).graph (query_open_distinct g) (e a) (e b)
  intro w
  obtain ⟨u,rfl⟩ := e.surjective w
  exact rows u

/-- The option tag is `none` precisely for padding vertices. -/
def baseKey {U A : Type*} : U ⊕ A → Option U :=
  Sum.elim some (fun _ => none)

private theorem padded_open_rows {V : Type*} [Nonempty V]
    (G : SimpleGraph V)
    (distinct : ∀ x y, (∀ z, G.Adj x z ↔ G.Adj y z) → x = y) (m : ℕ)
    (a b : Option V ⊕ Fin m) :
    (∀ z, (paddedCone G m).Adj a z ↔ (paddedCone G m).Adj b z) ↔ baseKey a = baseKey b := by
  constructor
  · intro h
    rcases a with x | x <;> rcases b with y | y
    · exact congrArg some (cone_open_distinct G distinct x y (fun w => h (.inl w)))
    · obtain ⟨w,hw⟩ := cone_has_neighbor G x
      have impossible := (h (.inl w)).mp hw
      cases impossible
    · obtain ⟨w,hw⟩ := cone_has_neighbor G y
      have impossible := (h (.inl w)).mpr hw
      cases impossible
    · rfl
  · intro h z
    rcases a with x | x <;> rcases b with y | y
    · have hxy : x = y := Option.some.inj h
      subst y
      rfl
    · cases h
    · cases h
    · cases z <;> rfl

/-- Under relabeling, equality of the closed-neighborhood rows is invariant. -/
private theorem rows_congr {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) (x y : V) :
    SeparatorTwins.row G x = SeparatorTwins.row G y ↔
      closedNeighbors H (e x) = closedNeighbors H (e y) := by
  have mem (u z : V) :
      z ∈ SeparatorTwins.row G u ↔ e z ∈ closedNeighbors H (e u) := by
    rw [SeparatorTwins.row, Finset.mem_insert, SimpleGraph.mem_neighborFinset, mem_closedNeighbors]
    exact or_congr e.injective.eq_iff.symm e.map_rel_iff.symm
  constructor
  · intro h
    ext w
    obtain ⟨z,rfl⟩ := e.surjective w
    rw [← mem x z, ← mem y z, h]
  · intro h
    ext z
    rw [mem x z, mem y z, h]

private theorem closed_eq_iff_sign {N : ℕ} (S : SimpleGraph (Fin N)) [DecidableRel S.Adj]
    (p : Fin N) (isolated : S.IsIsolated p) (u v : Fin N × Bool) :
    closedNeighbors (lift S) u = closedNeighbors (lift S) v ↔
      u.2 = v.2 ∧ ∀ z, S.Adj u.1 z ↔ S.Adj v.1 z := by
  constructor
  · intro h
    have hs := opposite_closed_distinct S p isolated u v h
    refine ⟨hs,?_⟩
    obtain ⟨a,s⟩ := u
    obtain ⟨b,t⟩ := v
    change s = t at hs
    subst t
    exact (same_sheet_twins_iff S a b s).mp h
  · rintro ⟨hs,hr⟩
    obtain ⟨a,s⟩ := u
    obtain ⟨b,t⟩ := v
    change s = t at hs
    subst t
    exact (same_sheet_twins_iff S a b s).mpr hr

abbrev Padding (g : FiniteGraph) := Fin (3*((query g).n+1)+2)
abbrev ConeCore (g : FiniteGraph) := Option (Fin ((query g).n+1))
abbrev Coordinates (g : FiniteGraph) := (ConeCore g ⊕ Padding g) × Bool
abbrev RowKey (g : FiniteGraph) := Option (ConeCore g) × Bool

/-- Coordinates keep both cone vertices, the original first query, and the padding. -/
def coordinates (g : FiniteGraph) : Fin (queryTwice g).n ≃ Coordinates g :=
  (enumerate (query g).n).symm.trans
    ((indexEquiv (query g).n).symm.prodCongr (Equiv.refl Bool))

private def coordinateKey (g : FiniteGraph) (z : Coordinates g) : RowKey g :=
  (baseKey z.1,z.2)

/-- Distinct core vertices have distinct keys. All padding shares one key
in each sheet. -/
def rowKey (g : FiniteGraph) (x : Fin (queryTwice g).n) : RowKey g :=
  coordinateKey g (coordinates g x)

private theorem sign_rows_iff_key (g : FiniteGraph) (a b : Fin (4*((query g).n+1)+3)) :
    (∀ z, (signGraph (inputCone (query g).graph)).Adj a z ↔
      (signGraph (inputCone (query g).graph)).Adj b z) ↔
      baseKey ((indexEquiv (query g).n).symm a) =
        baseKey ((indexEquiv (query g).n).symm b) := by
  let F := query g
  let G := inputCone F.graph
  let e := signIso G
  change (∀ z, (signGraph G).Adj a z ↔ (signGraph G).Adj b z) ↔
    baseKey (e a) = baseKey (e b)
  rw [← padded_open_rows G (inputCone_open_distinct g) _ (e a) (e b)]
  constructor
  · intro legacy w
    obtain ⟨z,rfl⟩ := e.surjective w
    exact e.map_rel_iff.trans ((legacy z).trans e.map_rel_iff.symm)
  · intro legacy z
    exact e.map_rel_iff.symm.trans ((legacy (e z)).trans e.map_rel_iff)

/-- Exact classification of the actual closed rows by their core/padding
and sheet coordinates. -/
theorem rows_eq_iff_key (g : FiniteGraph) (x y : Fin (queryTwice g).n) :
    SeparatorTwins.row (queryTwice g).graph x = SeparatorTwins.row (queryTwice g).graph y ↔
      rowKey g x = rowKey g y := by
  classical
  let F := query g
  let S := signGraph (inputCone F.graph)
  let e : (queryTwice g).graph ≃g lift S := SimpleGraph.Iso.comap _ _
  rw [rows_congr e, closed_eq_iff_sign S (padRoot F.n) (padRoot_isolated (inputCone F.graph)),
    sign_rows_iff_key]
  change _ ↔ (baseKey ((indexEquiv F.n).symm (e x).1),(e x).2) =
    (baseKey ((indexEquiv F.n).symm (e y).1),(e y).2)
  rw [Prod.mk.injEq]
  exact and_comm

/-- Choose the named core vertex or the first padding vertex for a row. -/
def represent (g : FiniteGraph) (k : RowKey g) : Fin (queryTwice g).n :=
  (coordinates g).symm (match k.1 with
    | some c => (Sum.inl c,k.2)
    | none => (Sum.inr ⟨0,by omega⟩,k.2))

theorem key_represent (g : FiniteGraph) (k : RowKey g) : rowKey g (represent g k) = k := by
  obtain ⟨a,s⟩ := k
  unfold rowKey represent
  rw [Equiv.apply_symm_apply]
  cases a <;> rfl

open TrueTwinQuotient

/-- The row quotient has one class for each core vertex on each sheet and
one additional padding class on each sheet. -/
noncomputable def classes (g : FiniteGraph) :
    RowKey g ≃ RowClass (queryTwice g).graph := by
  let f (k : RowKey g) := rowClass (queryTwice g).graph (represent g k)
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro a b h
    have r := congrArg Subtype.val h
    have hk := (rows_eq_iff_key g (represent g a) (represent g b)).mp r
    simpa only [key_represent] using hk
  · intro q
    obtain ⟨u,_,hu⟩ := Finset.mem_image.mp q.property
    refine ⟨rowKey g u, Subtype.ext ?_⟩
    exact ((rows_eq_iff_key g (represent g (rowKey g u)) u).mpr (key_represent g _)).trans hu

theorem row_count_exact (g : FiniteGraph) :
    rowCount g = 2*((query g).n+3) := by
  unfold rowCount
  have h := (Fintype.card_congr (classes g)).symm
  change Fintype.card ↥(Finset.univ.image (SeparatorTwins.row (queryTwice g).graph)) =
    Fintype.card (RowKey g) at h
  rw [Fintype.card_coe] at h
  rw [h]
  simp only [Fintype.card_prod, Fintype.card_option, Fintype.card_fin, Fintype.card_bool]
  omega

private theorem weight_as_coordinate_fiber (g : FiniteGraph) (k : RowKey g) :
    weight (queryTwice g).graph (classes g k) =
      Nat.card {z : Coordinates g // coordinateKey g z = k} := by
  have p (u : Fin (queryTwice g).n) :
      rowClass (queryTwice g).graph u = classes g k ↔ rowKey g u = k := by
    change rowClass (queryTwice g).graph u =
      rowClass (queryTwice g).graph (represent g k) ↔ _
    constructor
    · intro h
      have hk := (rows_eq_iff_key g u (represent g k)).mp (congrArg Subtype.val h)
      rwa [key_represent] at hk
    · intro h
      apply Subtype.ext
      exact (rows_eq_iff_key g u (represent g k)).mpr (h.trans (key_represent g k).symm)
  rw [weight_eq_card, ← Nat.card_eq_fintype_card]
  exact (Nat.card_congr (Equiv.subtypeEquivRight p)).trans
    (Nat.card_congr ((coordinates g).subtypeEquiv (fun _ => Iff.rfl)))

private theorem core_fiber (g : FiniteGraph) (c : ConeCore g) (s : Bool) :
    Nat.card {z : Coordinates g // coordinateKey g z = (some c,s)} = 1 := by
  apply Nat.card_eq_one_iff_exists.mpr
  refine ⟨⟨(.inl c,s),rfl⟩,?_⟩
  rintro ⟨⟨z | z,t⟩,h⟩
  · change (some z,t) = (some c,s) at h
    obtain ⟨hz,ht⟩ := Prod.mk.inj h
    cases Option.some.inj hz
    cases ht
    rfl
  · change (none,t) = (some c,s) at h
    cases h

private theorem padding_fiber (g : FiniteGraph) (s : Bool) :
    Nat.card {z : Coordinates g // coordinateKey g z = (none,s)} = 3*(query g).n+5 := by
  let f (a : Padding g) : {z : Coordinates g // coordinateKey g z = (none,s)} :=
    ⟨(.inr a,s),rfl⟩
  have hi : Function.Injective f := fun a b h =>
    Sum.inr.inj (congrArg (fun z => z.val.1) h)
  have hs : Function.Surjective f := by
    rintro ⟨⟨z | z,t⟩,h⟩
    · change (some z,t) = (none,s) at h
      cases h
    · change (none,t) = (none,s) at h
      have ht : t = s := congrArg Prod.snd h
      subst t
      exact ⟨z,rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective f ⟨hi,hs⟩), Nat.card_fin]
  omega

/-- The two padding classes each contain (3m+5) vertices, where (m) is
the order of the first query. Every core class contains a single vertex. -/
theorem class_weight (g : FiniteGraph) (k : RowKey g) :
    weight (queryTwice g).graph (classes g k) =
      match k.1 with
      | none => 3*(query g).n+5
      | some _ => 1 := by
  rw [weight_as_coordinate_fiber]
  rcases k with ⟨a,s⟩
  cases a with
  | none => exact padding_fiber g s
  | some c => exact core_fiber g c s

end GraphIsoResearch.DoubleLiftRows
