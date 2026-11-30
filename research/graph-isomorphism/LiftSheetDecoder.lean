import LiftPaddingRows
import Mathlib.Logic.Equiv.Option
import Mathlib.Tactic

namespace GraphIsoResearch.LiftSheetDecoder
open LiftPaddingRows LiftAntipodes LiftOverlap LiftCancellation GraphIsoResearch.CompleteLift

/-- The closed row of a supplied vertex determines an induced sheet. -/
def sheet {V : Type*} [Fintype V] [DecidableEq V] (Q : SimpleGraph V)
    [DecidableRel Q.Adj] (root : V) : SimpleGraph {v // v ∈ closedNeighbors Q root} :=
  Q.induce (closedNeighbors Q root : Set V)

/-- A sign graph reconstructed by complementing the induced sheet. -/
def signFromRoot {V : Type*} [Fintype V] [DecidableEq V] (Q : SimpleGraph V)
    [DecidableRel Q.Adj] (root : V) : SimpleGraph {v // v ∈ closedNeighbors Q root} :=
  (sheet Q root)ᶜ

def hasNeighbor {V : Type*} (G : SimpleGraph V) (x : V) : Prop := ∃ y, G.Adj x y

def strip {V : Type*} (G : SimpleGraph V) : SimpleGraph {x // hasNeighbor G x} :=
  G.comap Subtype.val

/-- Removing isolated vertices commutes with graph isomorphism. -/
noncomputable def stripIso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : strip G ≃g strip H where
  toEquiv := {
    toFun := fun x => ⟨e x.val, by
      obtain ⟨y,hy⟩ := x.property
      exact ⟨e y, e.map_rel_iff.mpr hy⟩⟩
    invFun := fun y => ⟨e.symm y.val, by
      obtain ⟨x,hx⟩ := y.property
      exact ⟨e.symm x, e.symm.map_rel_iff.mpr hx⟩⟩
    left_inv := fun x => Subtype.ext (e.symm_apply_apply x.val)
    right_inv := fun y => Subtype.ext (e.apply_symm_apply y.val) }
  map_rel_iff' := by intro x y; exact e.map_rel_iff

/-- If the sign root is isolated, its closed lift row is a complete sheet,
whose induced complement recovers the sign graph. -/
noncomputable def sheetIso {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (r : Fin N) (isolated : G.IsIsolated r) (b : Bool) :
    signFromRoot (lift G) (r,b) ≃g G where
  toEquiv := {
    toFun := fun x => x.val.1
    invFun := fun u => ⟨(u,b), (closed_isolated_sheet G r isolated b (u,b)).mpr rfl⟩
    left_inv := by
      intro x
      apply Subtype.ext
      have hb := (closed_isolated_sheet G r isolated b x.val).mp x.property
      exact Prod.ext rfl hb.symm
    right_inv := fun _ => rfl }
  map_rel_iff' := by
    intro x y
    have hx := (closed_isolated_sheet G r isolated b x.val).mp x.property
    have hy := (closed_isolated_sheet G r isolated b y.val).mp y.property
    obtain ⟨⟨u,a⟩,hu⟩ := x
    obtain ⟨⟨v,c⟩,hv⟩ := y
    dsimp only at hx hy
    subst a
    subst c
    change G.Adj u v ↔ ((⟨(u,b),hu⟩ : {v // v ∈ closedNeighbors (lift G) (r,b)}) ≠
      ⟨(v,b),hv⟩ ∧ ¬ (lift G).Adj (u,b) (v,b))
    rw [sheetAdj, SimpleGraph.compl_adj]
    by_cases h : u = v
    · subst v; simp
    · simp [h]

/-- The sign graph's nonisolated part is exactly its cone core. -/
noncomputable def signCoreIso {n : ℕ} (G : SimpleGraph (Fin (n+1))) :
    GraphCone.cone G ≃g strip (signGraph G) := by
  let f : Option (Fin (n+1)) → {x // hasNeighbor (signGraph G) x} := fun x =>
    ⟨indexEquiv n (.inl x), by
      obtain ⟨y,hy⟩ := cone_has_neighbor G x
      refine ⟨indexEquiv n (.inl y), ?_⟩
      change (paddedCone G (3*(n+1)+2)).Adj ((indexEquiv n).symm (indexEquiv n (.inl x)))
        ((indexEquiv n).symm (indexEquiv n (.inl y)))
      simpa [paddedCone] using hy⟩
  have injective : Function.Injective f := by
    intro a b h
    apply Sum.inl.inj (β := Fin (3*(n+1)+2))
    apply (indexEquiv n).injective
    exact congrArg Subtype.val h
  have surjective : Function.Surjective f := by
    intro z
    obtain ⟨x,hx⟩ := (indexEquiv n).surjective z.val
    cases x with
    | inl x =>
      refine ⟨x, Subtype.ext ?_⟩
      exact hx
    | inr j =>
      have isolated : (signGraph G).IsIsolated z.val := by
        apply (sign_isolated_iff G z.val).mpr
        exact ⟨j,hx.symm⟩
      obtain ⟨y,hy⟩ := z.property
      exact (isolated y hy).elim
  refine ⟨Equiv.ofBijective f ⟨injective,surjective⟩, ?_⟩
  intro x y
  change (signGraph G).Adj (indexEquiv n (.inl x)) (indexEquiv n (.inl y)) ↔ (GraphCone.cone G).Adj x y
  simp [signGraph, paddedCone]

open scoped Classical in
/-- A recognized large row recovers the two-cone core from the unlabeled lift. -/
noncomputable def recoverCore {n : ℕ} (G : SimpleGraph (Fin (n+1))) (root : Vertex n)
    (large : 2*(n+2) < (rowFiber G root).card) :
    strip (signFromRoot (lift (signGraph G)) root) ≃g GraphCone.cone G := by
  classical
  have isolated : (signGraph G).IsIsolated root.1 := by
    obtain ⟨b,h⟩ := (large_fiber_iff_padding G root).mp large
    exact ((row_eq_padding_iff G b root).mp h).2
  cases root with
  | mk u b =>
    exact (stripIso (sheetIso (signGraph G) u isolated b)).trans (signCoreIso G).symm

/-- Delete an arbitrary vertex from a graph. -/
def delete {V : Type*} (G : SimpleGraph V) (v : V) : SimpleGraph {x // x ≠ v} :=
  G.comap Subtype.val

open scoped Classical in
/-- If the deleted vertex is universal, coning the remainder recovers G. -/
noncomputable def coneDeleteIso {V : Type*} (G : SimpleGraph V) (v : V)
    (universal : G.IsUniversal v) : GraphCone.cone (delete G v) ≃g G where
  toEquiv := Equiv.optionSubtypeNe v
  map_rel_iff' := by
    intro x y
    cases x with
    | none =>
      cases y with
      | none => simp [GraphCone.cone]
      | some y => simpa [GraphCone.cone] using universal y.property.symm
    | some x =>
      cases y with
      | none => simpa [GraphCone.cone, G.adj_comm] using universal x.property.symm
      | some y => rfl

/-- Any universal vertex can be deleted from a graph isomorphic to a cone. -/
noncomputable def deleteUniversal {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W)
    (v : V) (universal : G.IsUniversal v) (e : G ≃g GraphCone.cone H) : delete G v ≃g H :=
  GraphCone.unconeIso ((coneDeleteIso G v universal).trans e)

/-- Isomorphisms carry closed rows, including their centers, to closed rows. -/
theorem closedRowIso {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) (u v : V) :
    closedNeighbors G u = closedNeighbors G v ↔ closedNeighbors H (e u) = closedNeighbors H (e v) := by
  constructor
  · intro h
    ext z
    obtain ⟨w,rfl⟩ := e.surjective z
    simp only [mem_closedNeighbors, e.injective.eq_iff, e.map_rel_iff]
    have h' := Finset.ext_iff.mp h w
    simpa only [mem_closedNeighbors] using h'
  · intro h
    ext w
    have h' := Finset.ext_iff.mp h (e w)
    simp only [mem_closedNeighbors, e.injective.eq_iff, e.map_rel_iff] at h'
    simpa only [mem_closedNeighbors] using h'

/-- The row-based sheet construction is natural under graph isomorphisms. -/
noncomputable def sheetSignIso {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) (root : V) : signFromRoot G root ≃g signFromRoot H (e root) where
  toEquiv := {
    toFun := fun x => ⟨e x.val, by
      have hx := x.property
      rw [mem_closedNeighbors] at hx ⊢
      simpa only [e.injective.eq_iff, e.map_rel_iff] using hx⟩
    invFun := fun x => ⟨e.symm x.val, by
      have hx := x.property
      rw [mem_closedNeighbors] at hx ⊢
      rcases hx with eq | adj
      · left
        apply e.injective
        simp [eq]
      · right
        apply e.map_rel_iff.mp
        simpa using adj⟩
    left_inv := fun x => Subtype.ext (e.symm_apply_apply x.val)
    right_inv := fun x => Subtype.ext (e.apply_symm_apply x.val) }
  map_rel_iff' := by
    intro x y
    change ((⟨e x.val, _⟩ : {v // v ∈ closedNeighbors H (e root)}) ≠ ⟨e y.val, _⟩ ∧
      ¬ H.Adj (e x.val) (e y.val)) ↔ (x ≠ y ∧ ¬ G.Adj x.val y.val)
    constructor
    · rintro ⟨hne,hn⟩
      refine ⟨fun eq => hne (by subst y; rfl), ?_⟩
      exact fun adj => hn (e.map_rel_iff.mpr adj)
    · rintro ⟨hne,hn⟩
      refine ⟨?_, fun adj => hn (e.map_rel_iff.mp adj)⟩
      intro eq
      have hv : e x.val = e y.val := congrArg Subtype.val eq
      exact hne (Subtype.ext (e.injective hv))

/-- Intrinsic multiplicity of a closed row, for an arbitrary finite graph. -/
def rowMultiplicity {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u : V) : ℕ :=
  (Finset.univ.filter (fun v => closedNeighbors G v = closedNeighbors G u)).card

theorem multiplicityIso {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) (u : V) : rowMultiplicity G u = rowMultiplicity H (e u) := by
  classical
  unfold rowMultiplicity
  apply Finset.card_bij (fun v _ => e v)
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    exact (closedRowIso e v u).mp hv
  · intro a ha b hb eq
    exact e.injective eq
  · intro w hw
    refine ⟨e.symm w, ?_, e.apply_symm_apply w⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    apply (closedRowIso e _ u).mpr
    simpa using hw

open scoped Classical in
/-- Transport intrinsic root recognition across an arbitrary relabeling of a
lift and recover its nonisolated cone core. -/
noncomputable def transportedCore {n : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (Q : SimpleGraph V) [DecidableRel Q.Adj] (G : SimpleGraph (Fin (n+1)))
    (e : Q ≃g lift (signGraph G)) (root : V)
    (large : 2*(n+2) < rowMultiplicity Q root) :
    strip (signFromRoot Q root) ≃g GraphCone.cone G := by
  classical
  have hm := multiplicityIso e root
  have hm' : rowMultiplicity Q root = (rowFiber G (e root)).card := by
    simpa only [rowMultiplicity, rowFiber] using hm
  have large' : 2*(n+2) < (rowFiber G (e root)).card := by omega
  exact (stripIso (sheetSignIso e root)).trans (recoverCore G (e root) large')

open scoped Classical in
/-- Every relabeling of the lift contains a row that passes the intrinsic
padding multiplicity test. -/
theorem transportedRootExists {n : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (Q : SimpleGraph V) [DecidableRel Q.Adj] (G : SimpleGraph (Fin (n+1)))
    (e : Q ≃g lift (signGraph G)) :
    ∃ root : V, 2*(n+2) < rowMultiplicity Q root := by
  classical
  let u : Vertex n := (padRoot n,false)
  let root := e.symm u
  refine ⟨root, ?_⟩
  have hm := multiplicityIso e root
  have he : e root = u := e.apply_symm_apply u
  have hc : rowMultiplicity Q root = 3*(n+1)+2 := by
    rw [hm, he]
    change (rowFiber G u).card = _
    exact padding_fiber_card G false
  rw [hc]
  omega

open OMA.S_wpc_graph_isomorphism_in_p

set_option maxHeartbeats 400000 in
open scoped Classical in
/-- The unmarked finite query, with any intrinsically large row as root,
recovers its two-cone core. -/
noncomputable def queryCoreIso (g : FiniteGraph) (root : Fin (query g).n)
    (large : 2*(g.n+2) < rowMultiplicity (query g).graph root) :
    strip (signFromRoot (query g).graph root) ≃g GraphCone.cone (inputCone g.graph) :=
  transportedCore (query g).graph (inputCone g.graph) (SimpleGraph.Iso.comap _ _) root large

set_option maxHeartbeats 400000 in
open scoped Classical in
/-- Two arbitrary universal deletions recover the source of a query. -/
noncomputable def queryRecover (g : FiniteGraph) (root : Fin (query g).n)
    (large : 2*(g.n+2) < rowMultiplicity (query g).graph root)
    (a : {x // hasNeighbor (signFromRoot (query g).graph root) x})
    (ha : (strip (signFromRoot (query g).graph root)).IsUniversal a)
    (b : {x // x ≠ a})
    (hb : (delete (strip (signFromRoot (query g).graph root)) a).IsUniversal b) :
    delete (delete (strip (signFromRoot (query g).graph root)) a) b ≃g g.graph := by
  let first := deleteUniversal (strip (signFromRoot (query g).graph root)) (inputCone g.graph)
    a ha (queryCoreIso g root large)
  let inputIso : inputCone g.graph ≃g GraphCone.cone g.graph := SimpleGraph.Iso.comap _ _
  exact deleteUniversal (delete (strip (signFromRoot (query g).graph root)) a)
    g.graph b hb (first.trans inputIso)

set_option maxHeartbeats 400000 in
open scoped Classical in
/-- A suitable root exists for every input, including order zero. -/
theorem query_large_root_exists (g : FiniteGraph) :
    ∃ root : Fin (query g).n, 2*(g.n+2) < rowMultiplicity (query g).graph root :=
  transportedRootExists (query g).graph (inputCone g.graph) (SimpleGraph.Iso.comap _ _)

set_option maxHeartbeats 400000 in
open scoped Classical in
/-- Both universal-vertex choices required by the decoder exist for every
recognized root, including when the source graph is empty. -/
theorem query_apexes_exist (g : FiniteGraph) (root : Fin (query g).n)
    (large : 2*(g.n+2) < rowMultiplicity (query g).graph root) :
    ∃ a : {x // hasNeighbor (signFromRoot (query g).graph root) x},
      (strip (signFromRoot (query g).graph root)).IsUniversal a ∧
      ∃ b : {x // x ≠ a},
        (delete (strip (signFromRoot (query g).graph root)) a).IsUniversal b := by
  let core := strip (signFromRoot (query g).graph root)
  let e := queryCoreIso g root large
  let a := e.symm none
  have ha : core.IsUniversal a := GraphCone.universal_image e.symm (GraphCone.cone_universal _)
  refine ⟨a,ha,?_⟩
  let first := deleteUniversal core (inputCone g.graph) a ha e
  let inputIso : inputCone g.graph ≃g GraphCone.cone g.graph := SimpleGraph.Iso.comap _ _
  let second := first.trans inputIso
  let b := second.symm none
  have hb : (delete core a).IsUniversal b :=
    GraphCone.universal_image second.symm (GraphCone.cone_universal _)
  exact ⟨b,hb⟩

end GraphIsoResearch.LiftSheetDecoder
