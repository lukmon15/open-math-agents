import ExtremalEmbedding
import ExtremalNumbering
import ExtremalEncodingSize
import SameOrderDecision

namespace GraphIsoResearch.ExtremalQuery

open OMA.S_wpc_graph_isomorphism_in_p
open ExtremalEmbedding InflationCancellation

/-- On a decidable adjacency matrix the numbering and every output edge are
computable. The project packages arbitrary propositional adjacency in FiniteGraph. -/
def make {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : FiniteGraph :=
  ⟨Fintype.card (Vertex G), (graph G).comap (ExtremalNumbering.fourConeNumbering G (padding G))⟩

noncomputable def query (g : FiniteGraph) : FiniteGraph := by
  classical
  exact make g.graph

open scoped Classical in
noncomputable def iso (g : FiniteGraph) : (query g).graph ≃g graph g.graph :=
  SimpleGraph.Iso.comap _ _

theorem correct (g h : FiniteGraph) : isIsomorphic (query g,query h) = isIsomorphic (g,h) := by
  classical
  let e := iso g
  let f := iso h
  apply decide_eq_decide.mpr
  exact (show Nonempty ((query g).graph ≃g (query h).graph) ↔
      Nonempty (graph g.graph ≃g graph h.graph) from
    ⟨fun ⟨u⟩ => ⟨(e.symm.trans u).trans f⟩, fun ⟨u⟩ => ⟨(e.trans u).trans f.symm⟩⟩).trans
    (ExtremalEmbedding.correct g.graph h.graph)

open scoped Classical in
theorem order (g : FiniteGraph) : (query g).n = 4*g.graph.edgeFinset.card + 14*g.n + 18 := by
  simpa [query,make] using exact_order g.graph

theorem order_bound (g : FiniteGraph) : (query g).n ≤ 2*(g.n+3)^2 := by
  classical
  simpa [query,make] using ExtremalEmbedding.order_bound g.graph

/-- The large clique has the common degree as its size, and it is unique. -/
def Extremal (g : FiniteGraph) : Prop :=
  ∃ C : Finset (Fin g.n), g.graph.IsClique C ∧
    (∀ u, Nat.card (g.graph.neighborSet u) = C.card) ∧
    ∀ T : Finset (Fin g.n), g.graph.IsClique T → C.card ≤ T.card → T = C

theorem promise (g : FiniteGraph) :
    (query g).graph.Connected ∧
    (∀ u, 2*(Nat.card ((query g).graph.neighborSet u)+1) = (query g).n) ∧
    (∀ u v, ∃ p : (query g).graph.Walk u v, p.length ≤ 3) ∧ Extremal (query g) := by
  classical
  let e := iso g
  let I := inside (baseGraph g.graph)
  let C := I.map e.symm.toEquiv.toEmbedding
  have cardC : C.card = I.card := Finset.card_map _
  have deg (u) : Nat.card ((query g).graph.neighborSet u) = C.card := by
    rw [Nat.card_congr (e.mapNeighborSet u), cardC, Nat.card_eq_fintype_card,
      SimpleGraph.card_neighborSet_eq_degree]
    exact clique_degree g.graph (e u)
  have connected := e.connected_iff.mpr (ExtremalEmbedding.connected g.graph)
  have regular (u) : 2*(Nat.card ((query g).graph.neighborSet u)+1) = (query g).n := by
    rw [deg,cardC, show I.card = Fintype.card (ExteriorInflation.Copies (baseGraph g.graph)) from inside_card _,
      ExteriorInflation.copies_card _ (positive _) (edge_count _)]
    change _ = Fintype.card (Vertex g.graph)
    rw [ExteriorInflation.order _ (positive _) (edge_count _)]
    have three := Fintype.card_le_of_embedding (PaddedCliqueConditions.pairs
      (V := Option (Fin g.n)) _ (ExtremalEmbedding.three g.graph))
    simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool] at three
    change 6 ≤ Fintype.card (Base g.graph) at three
    exact (show ∀ k : ℕ, 6 ≤ k → 2*(k-2+1) = 2*(k-1) by omega) _ three
  refine ⟨connected,regular,?_,C,?_,deg,?_⟩
  · exact PromiseDiameter.walk_le_three _ connected (by simpa using regular)
  · intro u hu v hv ne
    obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hu
    obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hv
    exact e.symm.map_rel_iff.mpr (inside_clique _ hx hy (fun eq => ne (congrArg _ eq)))
  · intro T clique large
    let D := T.map e.toEquiv.toEmbedding
    have hd : (graph g.graph).IsClique D := by
      intro u hu v hv ne
      obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hu
      obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hv
      exact e.map_rel_iff.mpr (clique hx hy (fun eq => ne (congrArg _ eq)))
    have hsize : I.card ≤ D.card := by rw [show D.card = T.card from Finset.card_map _, ← cardC]; exact large
    have recovered := unique g.graph D hd hsize
    change D = I at recovered
    change T = I.map e.symm.toEquiv.toEmbedding
    rw [← recovered]
    ext x
    constructor
    · intro hx
      exact Finset.mem_map.mpr ⟨e x,Finset.mem_map.mpr ⟨x,hx,rfl⟩,e.symm_apply_apply x⟩
    · intro hx
      obtain ⟨v,hv,ev⟩ := Finset.mem_map.mp hx
      change v ∈ T.map e.toEquiv.toEmbedding at hv
      obtain ⟨y,hy,ey⟩ := Finset.mem_map.mp hv
      have same : y = x := (e.symm_apply_apply y).symm.trans ((congrArg e.symm ey).trans ev)
      exact same ▸ hy

theorem encoded_length (g h : FiniteGraph) :
    (encodeGraphPair (query g,query h)).length ≤ (4*(encodeGraphPair (g,h)).length+94)^2 :=
  ExtremalEncodingSize.pair_length_bound g h _ _ (order_bound g) (order_bound h)

/-- The exact two outstanding requirements for this route: the compiler for
the explicit query and a decision machine on equal-order extremal instances. -/
theorem solve (compile : Nonempty (Turing.TM2ComputableInPolyTime encodeGraph encodeGraph query))
    (solver : SameOrderDecision.SameOrderH2 Extremal) : type_of% @OMA.S_wpc_graph_isomorphism_in_p.main := by
  classical
  obtain ⟨a,machine,decides⟩ := (SameOrderDecision.iff_same_order Extremal).mpr solver
  obtain ⟨compiler⟩ := compile
  obtain ⟨decider⟩ := machine
  let run := MachineComposition.compose (MachinePairDriver.computeGraphPairs compiler) decider
  have eval : (a ∘ (fun p : FiniteGraph × FiniteGraph => (query p.1, query p.2))) = isIsomorphic := by
    funext p
    obtain ⟨cg,dg,sg,eg⟩ := promise p.1
    obtain ⟨ch,dh,sh,eh⟩ := promise p.2
    exact (decides _ _ cg ch dg dh sg sh (by rw [order]; omega) (by rw [order]; omega) eg eh).trans
      (correct p.1 p.2)
  exact ⟨eval ▸ run⟩

end GraphIsoResearch.ExtremalQuery
