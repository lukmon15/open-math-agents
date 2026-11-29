import LiftSheetConnectivity
import LiftPromise

namespace GraphIsoResearch.DoubleLiftConnectivity

open LiftConnectivity LiftOverlap LiftCancellation
open OMA.S_wpc_graph_isomorphism_in_p
open CompleteLift (query inputCone)

abbrev queryTwice (g : FiniteGraph) : FiniteGraph := query (query g)

theorem queryTwice_order (g : FiniteGraph) : (queryTwice g).n = 64*g.n+126 := by
  change (query (query g)).n = _
  rw [(CompleteLift.query_promise (query g)).1, (CompleteLift.query_promise g).1]
  omega

/-- The original graph is induced on the vertices below both cone apexes in
its padded sign graph. -/
def signCore (g : FiniteGraph) : g.graph ↪g signGraph (inputCone g.graph) where
  toEmbedding := {
    toFun := fun x => indexEquiv g.n (.inl (some ((finSuccEquiv g.n).symm (some x))))
    inj' := fun _ _ e => Option.some.inj ((finSuccEquiv g.n).symm.injective
      (Option.some.inj (Sum.inl.inj ((indexEquiv g.n).injective e)))) }
  map_rel_iff' := by
    intro a b
    change (paddedCone (inputCone g.graph) _).Adj
      ((indexEquiv g.n).symm (indexEquiv g.n (.inl (some ((finSuccEquiv g.n).symm (some a))))))
      ((indexEquiv g.n).symm (indexEquiv g.n (.inl (some ((finSuccEquiv g.n).symm (some b)))))) ↔ _
    simp only [Equiv.symm_apply_apply]
    change (GraphCone.cone g.graph).Adj
      (finSuccEquiv g.n ((finSuccEquiv g.n).symm (some a)))
      (finSuccEquiv g.n ((finSuccEquiv g.n).symm (some b))) ↔ g.graph.Adj a b
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    rfl


private theorem signDegreeBound (g : FiniteGraph)
    [DecidableRel (signGraph (inputCone g.graph)).Adj] (x : Fin (4*(g.n+1)+3)) :
    (signGraph (inputCone g.graph)).degree x ≤ g.n+1 := by
  convert! sign_degree_le (inputCone g.graph) x using 1
  congr 1
  exact Subsingleton.elim _ _

private theorem edge_avoiding_bases (g : FiniteGraph)
    (T : Finset (Fin (4*(g.n+1)+3))) {d : ℕ}
    (hord : g.n = 2*(d+1))
    (reg : ∀ x, Nat.card (g.graph.neighborSet x) = d) (small : T.card < d) :
    ∃ x y, x ∉ T ∧ y ∉ T ∧ (signGraph (inputCone g.graph)).Adj x y := by
  classical
  let c := signCore g
  have freeIn (A : Finset (Fin g.n)) (wide : T.card < A.card) :
      ∃ x ∈ A, c x ∉ T := by
    by_contra! no
    have h := Finset.card_le_card_of_injOn c (s := A) (t := T) no c.injective.injOn
    omega
  obtain ⟨u,_,hu⟩ := freeIn Finset.univ (by rw [Finset.card_univ, Fintype.card_fin]; omega)
  have nbrCount : (g.graph.neighborFinset u).card = d := by
    rw [SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborSet_eq_degree,
      ← Nat.card_eq_fintype_card]
    exact reg u
  obtain ⟨v,hv,clearV⟩ := freeIn (g.graph.neighborFinset u) (by rwa [nbrCount])
  exact ⟨c u,c v,hu,clearV,c.map_rel_iff.mpr ((g.graph.mem_neighborFinset _ _).mp hv)⟩

/-- A (d)-regular input of order (2(d+1)) has a query which remains
connected after any deletion of fewer than (d) vertices. -/
theorem regular_query_delete_lt (g : FiniteGraph)
    {d : ℕ} (hord : g.n = 2*(d+1))
    (reg : ∀ x, Nat.card (g.graph.neighborSet x) = d)
    (D : Finset (Fin (query g).n)) (small : D.card < d) :
    (deleteVertices (query g).graph D).Connected := by
  classical
  let S := signGraph (inputCone g.graph)
  let e : (query g).graph ≃g CompleteLift.embed g.graph := SimpleGraph.Iso.comap _ _
  let dead := D.map e.toEquiv.toEmbedding
  let touched := dead.image Prod.fst
  have deadCard : dead.card = D.card := Finset.card_map _
  have touchedCard : touched.card ≤ D.card := Finset.card_image_le.trans_eq deadCard
  obtain ⟨x,y,hx,hy,xy⟩ := edge_avoiding_bases g touched hord reg (by omega)
  have survives {z : Fin (4*(g.n+1)+3)} (hz : z ∉ touched) (b : Bool) : (z,b) ∉ dead := by
    intro hd
    exact hz (Finset.mem_image.mpr ⟨(z,b),hd,rfl⟩)
  have crossing : (lift S).Adj (x,false) (y,true) :=
    ⟨xy.ne, iff_of_true (show false ≠ true by decide) xy⟩
  apply (deletionIso e D).connected_iff.mpr
  change (deleteVertices (lift S) dead).Connected
  refine connected_of_surviving_cross (lift S) dead ?_ (survives hx false)
    (survives hy true) crossing
  intro a b phase
  have ov := LiftOverlap.same_sheet_bound S (signDegreeBound g) a b phase
  omega


/-- The official half-regular promise yields an order-relative connectivity
bound after one further query. -/
theorem promised_query_delete_lt_order_div_32 (g : FiniteGraph) (connected : g.graph.Connected)
    (half : ∀ u, 2*(Nat.card (g.graph.neighborSet u)+1) = g.n)
    (D : Finset (Fin (query g).n)) (small : D.card < (query g).n / 32) :
    (deleteVertices (query g).graph D).Connected := by
  obtain ⟨u, _⟩ := (SimpleGraph.connected_iff_exists_forall_reachable g.graph).mp connected
  let d := Nat.card (g.graph.neighborSet u)
  have hu : 2*(d+1) = g.n := half u
  have hg : (query g).n = 8*g.n+14 := (CompleteLift.query_promise g).1
  refine regular_query_delete_lt g hu.symm ?_ D ?_
  · intro v
    have hv := half v
    omega
  · omega

/-- The first query is regular, so iterating the same transformation yields
a linear lower bound on the size of a vertex cut. -/
theorem delete_lt_first_degree (g : FiniteGraph)
    (D : Finset (Fin (queryTwice g).n)) (small : D.card < 4*g.n+6) :
    (deleteVertices (queryTwice g).graph D).Connected := by
  let F := query g
  have hF : F.n = 8*g.n+14 := (CompleteLift.query_promise g).1
  have reg (u : Fin F.n) : Nat.card (F.graph.neighborSet u) = 4*g.n+6 := by
    have h := (CompleteLift.query_promise g).2.2.1 u
    change 2*(Nat.card (F.graph.neighborSet u)+1) = F.n at h
    omega
  exact regular_query_delete_lt F (by omega) reg D small

/-- A final-order formulation of the verified linear deletion bound. -/
theorem delete_lt_order_div_32 (g : FiniteGraph)
    (D : Finset (Fin (queryTwice g).n)) (small : D.card < (queryTwice g).n / 32) :
    (deleteVertices (queryTwice g).graph D).Connected := by
  apply delete_lt_first_degree g D
  have h := queryTwice_order g
  omega

/-- The explicit double-query bound is in fact one below a sixteenth of
its final order, rounded down. -/
theorem delete_lt_order_div_16_sub_one (g : FiniteGraph)
    (D : Finset (Fin (queryTwice g).n)) (small : D.card < (queryTwice g).n / 16 - 1) :
    (deleteVertices (queryTwice g).graph D).Connected := by
  apply delete_lt_first_degree g D
  have h := queryTwice_order g
  omega

end GraphIsoResearch.DoubleLiftConnectivity
