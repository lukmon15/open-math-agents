import RobustTwinBlocks
import BoundedSignPromise
import TwinFreeLift
import TwinCompressedQuery
import PromiseDiameter
import LiftSheetConnectivity

namespace GraphIsoResearch.RobustTwinFreeNonLift

open OMA.S_wpc_graph_isomorphism_in_p
open LiftOverlap LiftGeometry LiftAntipodes LiftConnectivity BoundedSignPromise

abbrev V := Fin 32 × Bool
private abbrev source := RobustTwinBlocks.sign 2
private abbrev old := lift source

private def cutEdge (u v : V) : Prop :=
  ((u.1=0 ∧ v.1=1) ∨ (u.1=1 ∧ v.1=0)) ∧ u.2=v.2

private def newMate (u v : V) : Prop :=
  u.1=v.1 ∧ (u.1=0 ∨ u.1=1) ∧ u.2≠v.2

private def replacement (u : V) : V :=
  (if u.1=0 then 1 else 0,u.2)

private theorem cut_symm {u v : V} (h : cutEdge u v) : cutEdge v u := by
  rcases h with ⟨⟨hu,hv⟩ | ⟨hu,hv⟩,hs⟩
  · exact ⟨Or.inr ⟨hv,hu⟩,hs.symm⟩
  · exact ⟨Or.inl ⟨hv,hu⟩,hs.symm⟩

private theorem cut_target {u v : V} (h : cutEdge u v) : v = replacement u := by
  refine Prod.ext ?_ h.2.symm
  rcases h with ⟨⟨hu,hv⟩ | ⟨hu,hv⟩,_⟩ <;> simp [replacement,hu,hv]

/-- Remove the two horizontal edges between the first two centers and add
their two vertical mate edges. -/
def modified : SimpleGraph V where
  Adj u v := newMate u v ∨ old.Adj u v ∧ ¬ cutEdge u v
  symm := ⟨by
    intro u v h
    rcases h with ⟨he, hc, hs⟩ | ⟨he, hc⟩
    · exact Or.inl ⟨he.symm, he ▸ hc, hs.symm⟩
    · exact Or.inr ⟨he.symm, fun hh => hc (cut_symm hh)⟩⟩
  loopless := ⟨fun _ h => h.elim (fun h => h.2.2 rfl) (fun h => h.1.ne rfl)⟩

instance : DecidableRel modified.Adj := fun u v => by
  change Decidable ((u.1=v.1 ∧ (u.1=0 ∨ u.1=1) ∧ u.2≠v.2) ∨
    old.Adj u v ∧ ¬ (((u.1=0 ∧ v.1=1) ∨ (u.1=1 ∧ v.1=0)) ∧ u.2=v.2))
  infer_instance

/-- Explicit numbered vertex order, interleaving the two sheets. -/
def numbering : Fin 64 ≃ V :=
  finProdFinEquiv.symm.trans ((Equiv.refl (Fin 32)).prodCongr finTwoEquiv)

def graph : SimpleGraph (Fin 64) := modified.comap numbering

instance : DecidableRel graph.Adj := fun x y =>
  inferInstanceAs (Decidable (modified.Adj (numbering x) (numbering y)))

def relabel : graph ≃g modified := SimpleGraph.Iso.comap numbering modified

def counterexample : FiniteGraph := ⟨64,graph⟩

set_option maxRecDepth 16000 in
theorem regular : ∀ u : Fin 64, graph.degree u = 31 := by decide

private theorem enough_overlap (x y : Fin 32) (s : Bool) :
    1 < (overlap modified (x,s) (y,s)).card := by
  let B : Finset V := {replacement (x,s), replacement (y,s)}
  have c := Finset.card_insert_le (replacement (x,s)) ({replacement (y,s)} : Finset V)
  rw [Finset.card_singleton] at c
  have c' : B.card ≤ 2 := c
  have sub : overlap old (x,s) (y,s) \ B ⊆ overlap modified (x,s) (y,s) := by
    intro z hz
    obtain ⟨ho,hB⟩ := Finset.mem_sdiff.mp hz
    obtain ⟨hx,hy⟩ := (mem_overlap _).mp ho
    exact (mem_overlap _).mpr ⟨Or.inr ⟨hx,fun h => hB (by simp [B,cut_target h])⟩,
      Or.inr ⟨hy,fun h => hB (by simp [B,cut_target h])⟩⟩
  have hb := LiftOverlap.same_sheet_bound source (RobustTwinBlocks.sign_degree_le 2) x y s
  have hdiff := Finset.le_card_sdiff B (overlap old (x,s) (y,s))
  have h := Finset.card_le_card sub
  change 32 ≤ (overlap old (x,s) (y,s)).card + 2*6+2 at hb
  omega

private def centers : Bool ↪ Fin 32 where
  toFun b := if b then 1 else 0
  inj' := by intro a b h; cases a <;> cases b <;> simp_all

theorem connected_delete (D : Finset V) (small : D.card < 2) :
    (deleteVertices modified D).Connected := by
  refine connected_of_cross_matching modified D ?_ centers centers ?_ (by simpa using small)
  · intro a b s
    have h := enough_overlap a b s
    omega
  · intro i
    cases i
    · exact Or.inl ⟨rfl, Or.inl rfl, by decide⟩
    · exact Or.inl ⟨rfl, Or.inr rfl, by decide⟩

theorem numbered_connected_delete (D : Finset (Fin 64)) (small : D.card < 2) :
    (deleteVertices graph D).Connected := by
  apply (deletionIso relabel D).connected_iff.mpr
  apply connected_delete
  rwa [Finset.card_map]

private theorem connected : graph.Connected := by
  have h := numbered_connected_delete ∅ (by decide)
  let e : deleteVertices graph ∅ ≃g graph := {
    toEquiv := Equiv.subtypeUnivEquiv fun v => by simp
    map_rel_iff' := by intros; rfl }
  exact e.connected_iff.mp h

private theorem clique_unaffected (i : Fin 24) :
    (RobustTwinBlocks.liftClique 2 i).1 ≠ 0 ∧ (RobustTwinBlocks.liftClique 2 i).1 ≠ 1 := by
  have h : ∀ j : Fin 24,
      (RobustTwinBlocks.liftClique 2 j).1 ≠ 0 ∧ (RobustTwinBlocks.liftClique 2 j).1 ≠ 1 := by decide
  exact h i

private def clique : (⊤ : SimpleGraph (Fin 24)) ↪g modified where
  toEmbedding := (RobustTwinBlocks.liftClique 2).toEmbedding
  map_rel_iff' := by
    intro i j
    let x := RobustTwinBlocks.liftClique 2 i
    let y := RobustTwinBlocks.liftClique 2 j
    have hx := clique_unaffected i
    have himpossible : ¬ newMate x y := fun h => h.2.1.elim hx.1 hx.2
    have hkept : ¬ cutEdge x y := fun h => h.1.elim (fun h => hx.1 h.1) (fun h => hx.2 h.1)
    change (newMate x y ∨ old.Adj x y ∧ ¬ cutEdge x y) ↔ _
    have oldIff := (RobustTwinBlocks.liftClique 2).map_rel_iff (a := i) (b := j)
    exact ⟨fun h => h.elim (fun h => (himpossible h).elim) (fun h => oldIff.mp h.1),
      fun h => Or.inr ⟨oldIff.mpr h, hkept⟩⟩

theorem robust : Robust counterexample := by
  refine ⟨?_,?_,?_,?_⟩
  · intro u
    change Fin 64 at u
    change 2*(Nat.card (graph.neighborSet u)+1) = 64
    rw [Nat.card_eq_fintype_card, SimpleGraph.card_neighborSet_eq_degree, regular]
  · intro u v
    exact PromiseDiameter.walk_le_three graph connected (fun w => by
      rw [Nat.card_eq_fintype_card, SimpleGraph.card_neighborSet_eq_degree, regular]
      decide) u v
  · exact ⟨clique.trans relabel.symm.toEmbedding⟩
  · exact numbered_connected_delete

private def rowBits (u : Fin 64) : List Bool :=
  (List.finRange 64).map fun w => decide (w=u ∨ graph.Adj u w)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem row_words_distinct : ((List.finRange 64).map rowBits).Nodup := by decide

theorem closed_distinct : Function.Injective (closedNeighbors graph) := by
  intro u v h
  apply (List.nodup_map_iff_inj_on (List.nodup_finRange 64)).mp row_words_distinct
    u (List.mem_finRange _) v (List.mem_finRange _)
  unfold rowBits
  apply List.map_congr_left
  intro w _
  apply decide_eq_decide.mpr
  rw [← mem_closedNeighbors graph u w, ← mem_closedNeighbors graph v w, h]

theorem row_count : Fintype.card (TrueTwinQuotient.RowClass graph) = 64 := by
  rw [TwinFreeLift.rowClass_card graph closed_distinct]
  exact Fintype.card_fin _

private theorem row_count_le_compressed {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    Fintype.card (TrueTwinQuotient.RowClass G) ≤ TwinCompressedQuery.numberedOrder G := by
  rw [TwinCompressedQuery.numberedOrder_eq_card, TwinRankCompression.order]
  simpa using (Finset.sum_le_sum (s := Finset.univ) (f := fun _ => 1)
    (g := TwinRankCompression.copies G) (fun c _ => TwinWeightRanks.rank_pos (TrueTwinQuotient.weight G) c))

/-- Compressing equal closed-neighborhood rows saves no vertices here. -/
theorem compressed_order : TwinCompressedQuery.numberedOrder graph = 64 :=
  Nat.le_antisymm (TwinCompressedQuery.order_le graph)
    (row_count.ge.trans (row_count_le_compressed graph))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1000000 in
theorem radius_two : ∀ v : Fin 64,
    v = 0 ∨ graph.Adj 0 v ∨ ∃ w, graph.Adj 0 w ∧ graph.Adj w v := by decide

/-- Vertex zero has no complementary closed row, so the antipodal reduction
cannot supply a sign graph for this promised input. -/
theorem no_opposite_root : ¬ ∃ v, Opposite graph 0 v := by
  rintro ⟨v,h⟩
  rcases radius_two v with rfl | edge | ⟨w,hw,hw'⟩
  · have h0 := (mem_closedNeighbors graph 0 0).mpr (Or.inl rfl)
    exact (h 0).mp h0 h0
  · exact (h v).mp ((mem_closedNeighbors graph 0 v).mpr (Or.inr edge))
      ((mem_closedNeighbors graph v v).mpr (Or.inl rfl))
  · exact (h w).mp ((mem_closedNeighbors graph 0 w).mpr (Or.inr hw))
      ((mem_closedNeighbors graph v w).mpr (Or.inr hw'.symm))

theorem not_signed_lift {N : ℕ} (S : SimpleGraph (Fin N)) : ¬ Nonempty (graph ≃g lift S) := by
  rintro ⟨e⟩
  let u := (e 0).1
  let b := (e 0).2
  let v := e.symm (u,!b)
  have ev : e v = (u,!b) := e.apply_symm_apply _
  have e0 : e 0 = (u,b) := (Prod.eta (e 0)).symm
  have different : b ≠ !b := by cases b <;> decide
  rcases radius_two v with eq | edge | ⟨w,hw1,hw2⟩
  · have h : (u,!b) = (u,b) := by simpa [eq,e0] using ev.symm
    exact different ((congrArg Prod.snd h).symm)
  · have h := e.map_rel_iff.mpr edge
    rw [e0,ev] at h
    exact h.1 rfl
  · have h1 := e.map_rel_iff.mpr hw1
    have h2 := e.map_rel_iff.mpr hw2
    rw [e0] at h1
    rw [ev] at h2
    exact mates_no_common_neighbor S u different (e w) ⟨h1,h2.symm⟩

end GraphIsoResearch.RobustTwinFreeNonLift
