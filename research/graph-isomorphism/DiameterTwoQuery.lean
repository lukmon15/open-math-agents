import CompleteLift
import DiameterTwoRecovery

namespace GraphIsoResearch.DiameterTwoQuery

open OMA.S_wpc_graph_isomorphism_in_p DiameterTwoSwitch LiftCancellation
open scoped Classical

def tagIndex : Tag ≃ Fin 4 :=
  (finTwoEquiv.symm.prodCongr finTwoEquiv.symm).trans finProdFinEquiv

private def reorder (n : ℕ) : Vertex n ≃ (Fin n × Bool) × Tag where
  toFun x := ((x.1.1,x.2),x.1.2)
  invFun x := ((x.1.1,x.2),x.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Each numbered vertex of the old two-sheet query receives four consecutive
clone numbers. -/
def number (n : ℕ) : Vertex (4*(n+1)+3) ≃ Fin (((4*(n+1)+3)*2)*4) :=
  ((reorder _).trans ((CompleteLift.enumerate n).prodCongr tagIndex)).trans finProdFinEquiv

def sign (g : FiniteGraph) := signGraph (CompleteLift.inputCone g.graph)

def query (g : FiniteGraph) : FiniteGraph :=
  ⟨((4*(g.n+1)+3)*2)*4, (switched (sign g)).comap (number g.n).symm⟩

theorem order (g : FiniteGraph) : (query g).n = 32*g.n+56 := by dsimp [query]; omega

def numbered (g : FiniteGraph) : (query g).graph ≃g switched (sign g) := SimpleGraph.Iso.comap _ _

theorem sign_bound (g : FiniteGraph) [DecidableRel (sign g).Adj] (u : Fin (4*(g.n+1)+3)) :
    (sign g).degree u ≤ g.n+1 := by
  convert! sign_degree_le (CompleteLift.inputCone g.graph) u using 1
  congr 1
  apply Subsingleton.elim

theorem degree_condition (g : FiniteGraph) (u : Fin (query g).n) :
    2*(Nat.card ((query g).graph.neighborSet u)+1) = (query g).n := by
  classical
  rw [Nat.card_congr ((numbered g).mapNeighborSet u), Nat.card_eq_fintype_card,
    SimpleGraph.card_neighborSet_eq_degree]
  have hd := DiameterTwoSwitch.degree (sign g) ((numbered g) u)
  convert! hd ▸ (show 2*(4*(4*(g.n+1)+3)-1+1) = (query g).n from by dsimp [query]; omega) using 1

theorem walks (g : FiniteGraph) (u v : Fin (query g).n) :
    ∃ p : (query g).graph.Walk u v, p.length ≤ 2 := by
  classical
  let e := numbered g
  obtain ⟨p,hp⟩ := walk_length_le_two (sign g) (sign_bound g) (by omega) (e u) (e v)
  let q := p.map e.symm.toHom
  have hq : q.length ≤ 2 := by simpa only [q, SimpleGraph.Walk.length_map] using hp
  let short := fun (a b : Fin (query g).n) => ∃ w : (query g).graph.Walk a b, w.length ≤ 2
  exact (congrArg₂ short (e.toEquiv.left_inv u) (e.toEquiv.left_inv v)).mp ⟨q,hq⟩

theorem attains_two (g : FiniteGraph) :
    ∃ u v : Fin (query g).n, (∃ p : (query g).graph.Walk u v, p.length = 2) ∧
      ∀ q : (query g).graph.Walk u v, 2 ≤ q.length := by
  let u : Vertex (4*(g.n+1)+3) := ((⟨0,by omega⟩,(false,false)),false)
  let v := (deletedBase u, u.2)
  let e := numbered g
  have bound (p : (query g).graph.Walk (e.symm u) (e.symm v)) : 2 ≤ p.length := by
    let w := p.map e.toHom
    have hl : w.length = p.length := p.length_map e.toHom
    let pathBound (x y : Vertex (4*(g.n+1)+3)) : Prop :=
      ∀ q : (switched (sign g)).Walk x y, 2 ≤ q.length
    have h : pathBound (e (e.symm u)) (e (e.symm v)) :=
      (congrArg₂ pathBound (e.toEquiv.right_inv u) (e.toEquiv.right_inv v)).mpr
        (deleted_walk_length_ge_two (sign g) u)
    exact hl ▸ h w
  obtain ⟨p,hp⟩ := walks g (e.symm u) (e.symm v)
  exact ⟨_,_,⟨p,Nat.le_antisymm hp (bound p)⟩,bound⟩

private theorem sign_iff {n : ℕ} (G H : SimpleGraph (Fin n)) :
    Nonempty (sign (⟨n,G⟩ : FiniteGraph) ≃g sign (⟨n,H⟩ : FiniteGraph)) ↔ Nonempty (G ≃g H) := by
  let a : CompleteLift.inputCone G ≃g GraphCone.cone G := SimpleGraph.Iso.comap _ _
  let b : CompleteLift.inputCone H ≃g GraphCone.cone H := SimpleGraph.Iso.comap _ _
  refine (sign_iso_iff (CompleteLift.inputCone G) (CompleteLift.inputCone H)).trans ?_
  rw [← GraphCone.cone_iso_iff G H]
  exact ⟨fun ⟨f⟩ => ⟨a.symm.trans (f.trans b)⟩, fun ⟨f⟩ => ⟨a.trans (f.trans b.symm)⟩⟩

theorem iso_iff (g h : FiniteGraph) :
    Nonempty ((query g).graph ≃g (query h).graph) ↔ Nonempty (g.graph ≃g h.graph) := by
  classical
  obtain ⟨n,G⟩ := g
  obtain ⟨m,H⟩ := h
  by_cases hn : n = m
  · subst m
    let g : FiniteGraph := ⟨n,G⟩
    let h : FiniteGraph := ⟨n,H⟩
    change Nonempty ((query g).graph ≃g (query h).graph) ↔ Nonempty (G ≃g H)
    constructor
    · rintro ⟨f⟩
      exact (sign_iff G H).mp (DiameterTwoRecovery.reflects_iso (sign_bound g) (sign_bound h)
        (by change 16*(n+1)+6 < 4*(4*(n+1)+3); omega) (by change 16*(n+1)+6 < 4*(4*(n+1)+3); omega)
        ((numbered g).symm.trans (f.trans (numbered h))))
    · intro f
      obtain ⟨e⟩ := (sign_iff G H).mpr f
      exact ⟨(numbered g).trans ((mapIso (sign g) e).trans (numbered h).symm)⟩
  · constructor
    · rintro ⟨f⟩
      have hc := Fintype.card_congr f.toEquiv
      simp only [Fintype.card_fin, order] at hc

      omega
    · rintro ⟨f⟩
      have hc := Fintype.card_congr f.toEquiv
      simp at hc
      contradiction

theorem correct (g h : FiniteGraph) :
    isIsomorphic (query g,query h) = isIsomorphic (g,h) := by
  classical
  exact decide_eq_decide.mpr (iso_iff g h)

end GraphIsoResearch.DiameterTwoQuery
