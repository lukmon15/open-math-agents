import LiftConnectivity
import LiftGeometry

namespace GraphIsoResearch.BoundedSignPromise

open OMA.S_wpc_graph_isomorphism_in_p LiftOverlap LiftConnectivity LiftGeometry

def numbering (n : ℕ) : Fin n × Bool ≃ Fin (n*2) :=
  ((Equiv.refl _).prodCongr finTwoEquiv.symm).trans finProdFinEquiv

def query {n : ℕ} (S : SimpleGraph (Fin n)) : FiniteGraph :=
  ⟨n*2,(lift S).comap (numbering n).symm⟩

def liftIso {n : ℕ} (S : SimpleGraph (Fin n)) : (query S).graph ≃g lift S :=
  SimpleGraph.Iso.comap _ _

def Robust (g : FiniteGraph) : Prop :=
  (∀ u, 2*(Nat.card (g.graph.neighborSet u)+1) = g.n) ∧
  (∀ u v, ∃ p : g.graph.Walk u v, p.length ≤ 3) ∧
  Nonempty ((⊤ : SimpleGraph (Fin (3*g.n/8))) ↪g g.graph) ∧
  ∀ D : Finset (Fin g.n), D.card < g.n/32 → (g.graph.induce {v | v ∉ D}).Connected

/-- A sign matching and same-sheet overlap give the deletion, degree, and
diameter guarantees on the promised, numbered instance. -/
theorem robust {n d t : ℕ} (S : SimpleGraph (Fin n)) [DecidableRel S.Adj]
    (positive : 0 < t) (enough : 2*d+2+t ≤ n)
    (degreeBound : ∀ x, S.degree x ≤ d) (crossings : n*2/32 ≤ t)
    (a b : Fin t ↪ Fin n) (edge : ∀ i, S.Adj (a i) (b i))
    (clique : (⊤ : SimpleGraph (Fin (3*(n*2)/8))) ↪g lift S) : Robust (query S) := by
  let e := liftIso S
  refine ⟨?_,?_,⟨clique.trans e.symm.toEmbedding⟩,?_⟩
  · intro u
    rw [Nat.card_congr (e.mapNeighborSet u), Nat.card_eq_fintype_card,
      SimpleGraph.card_neighborSet_eq_degree, lift_degree]
    change 2*(n-1+1) = n*2
    omega
  · intro u v
    obtain ⟨p,hp⟩ := lift_walk_length_le_three S degreeBound (by omega)
      (edge ⟨0,positive⟩) (e u) (e v)
    let mapped := p.map e.symm.toHom
    have bound : mapped.length ≤ 3 := by simpa only [mapped, SimpleGraph.Walk.length_map] using hp
    let short := fun (x y : Fin (query S).n) => ∃ q : (query S).graph.Walk x y, q.length ≤ 3
    exact (congrArg₂ short (e.toEquiv.left_inv u) (e.toEquiv.left_inv v)).mp ⟨mapped,bound⟩
  · intro D small
    change D.card < n*2/32 at small
    apply (deletionIso e D).connected_iff.mpr
    apply connected_of_cross_matching (lift S) _ _ a b _ _
    · intro x y phase
      rw [Finset.card_map]
      have h := same_sheet_bound S degreeBound x y phase
      omega
    · intro i
      exact ⟨(edge i).ne, iff_of_true (show false ≠ true by decide) (edge i)⟩
    · rw [Finset.card_map,Fintype.card_fin]
      omega

end GraphIsoResearch.BoundedSignPromise
