import LiftSheetConnectivity
import DiameterTwoQuery
import LiftTriangle

namespace GraphIsoResearch.LiftConnectivity

open LiftOverlap

section Original

variable {N : ℕ} (S : SimpleGraph (Fin N)) [DecidableRel S.Adj]

/-- An edge of the sign graph gives a two-edge crossing matching. -/
theorem lift_delete_one {d : ℕ} (bound : ∀ u, S.degree u ≤ d)
    (large : 2*d+3 < N) {x y : Fin N} (xy : S.Adj x y)
    (D : Finset (Fin N × Bool)) (small : D.card ≤ 1) :
    (deleteVertices (lift S) D).Connected := by
  let a : Bool ↪ Fin N := ⟨fun b => if b then y else x, by
    intro i j h
    cases i <;> cases j <;> simp_all [xy.ne, xy.ne']⟩
  let b : Bool ↪ Fin N := ⟨fun b => if b then x else y, by
    intro i j h
    cases i <;> cases j <;> simp_all [xy.ne, xy.ne']⟩
  apply connected_of_cross_matching (lift S) D _ a b _ (by simp; omega)
  · intro u v phase
    have h := LiftOverlap.same_sheet_bound S bound u v phase
    omega
  · intro i
    cases i
    · exact ⟨xy.ne, iff_of_true (show false ≠ true by decide) xy⟩
    · exact ⟨xy.ne', iff_of_true (show false ≠ true by decide) xy.symm⟩

end Original

open OMA.S_wpc_graph_isomorphism_in_p

/-- The original hard half-regular query remains connected after any single deletion. -/
theorem complete_query_delete_one (g : FiniteGraph)
    (D : Finset (Fin (CompleteLift.query g).n)) (small : D.card ≤ 1) :
    (deleteVertices (CompleteLift.query g).graph D).Connected := by
  classical
  let e : (CompleteLift.query g).graph ≃g CompleteLift.embed g.graph := SimpleGraph.Iso.comap _ _
  apply (deletionIso e D).connected_iff.mpr
  let S := LiftCancellation.signGraph (CompleteLift.inputCone g.graph)
  obtain ⟨x,y,xy⟩ := LiftCancellation.sign_has_edge (CompleteLift.inputCone g.graph)
  change (deleteVertices (lift S) (D.map e.toEquiv.toEmbedding)).Connected
  refine lift_delete_one S (d := g.n+1) ?_ (by omega) xy _ ?_
  · intro u
    convert! LiftCancellation.sign_degree_le (CompleteLift.inputCone g.graph) u using 1
    congr 1
    apply Subsingleton.elim
  · simpa only [Finset.card_map] using small

/-- The diameter-two switched lift has a linear lower bound on the number of
vertices that must be deleted to disconnect it. -/
theorem switched_delete_lt {n d : ℕ} (S : SimpleGraph (Fin n)) [DecidableRel S.Adj]
    (bound : ∀ v, S.degree v ≤ d)
    (D : Finset (DiameterTwoSwitch.Vertex n)) (small : D.card + (8*d+4) < 4*n) :
    (deleteVertices (DiameterTwoSwitch.switched S) D).Connected := by
  refine connected_of_cross_matching (DiameterTwoSwitch.switched S) D ?_
    (Function.Embedding.refl _) (Function.Embedding.refl _) ?_ ?_
  · intro x y s
    have h := DiameterTwoSwitch.same_sheet_bound S bound x y s
    omega
  · intro x
    exact Or.inl ⟨rfl, show false ≠ true by decide⟩
  · have c : Fintype.card (DiameterTwoSwitch.Clone n) = 4*n := by
      simp [Fintype.card_prod, Nat.mul_comm]
    rw [c]
    omega

theorem diameter_two_query_delete_lt (g : FiniteGraph)
    (D : Finset (Fin (DiameterTwoQuery.query g).n)) (small : D.card < 8*g.n+16) :
    (deleteVertices (DiameterTwoQuery.query g).graph D).Connected := by
  classical
  let e := DiameterTwoQuery.numbered g
  apply (deletionIso e D).connected_iff.mpr
  apply switched_delete_lt (DiameterTwoQuery.sign g) (DiameterTwoQuery.sign_bound g)
  rw [Finset.card_map]
  omega

/-- Fixing one tag embeds every edge of the original lift into the switched
lift. Adding the mates only affects the converse. -/
def fixedTagHom {n : ℕ} (S : SimpleGraph (Fin n)) (t : DiameterTwoSwitch.Tag) :
    lift S →g DiameterTwoSwitch.switched S where
  toFun u := ((u.1,t),u.2)
  map_rel' := by
    intro u v h
    refine Or.inr ⟨?_, h.2, ?_⟩
    · intro he
      have hh := congrArg (fun a : DiameterTwoSwitch.Clone n => a.1) he
      exact h.1 hh
    · intro hr
      have hh := congrArg (fun a : DiameterTwoSwitch.Clone n => a.1) hr.2
      exact h.1 hh

/-- The linearly vertex-connected queries lie in the triangle-containing
branch of the half-regular promise. -/
theorem diameter_two_query_triangle (g : FiniteGraph) :
    ∃ x y z, (DiameterTwoQuery.query g).graph.Adj x y ∧
      (DiameterTwoQuery.query g).graph.Adj x z ∧ (DiameterTwoQuery.query g).graph.Adj y z := by
  let e : (CompleteLift.query g).graph ≃g CompleteLift.embed g.graph := SimpleGraph.Iso.comap _ _
  let f := (DiameterTwoQuery.numbered g).symm.toHom.comp
    ((fixedTagHom (DiameterTwoQuery.sign g) (false,false)).comp e.toHom)
  obtain ⟨x,y,z,hxy,hxz,hyz⟩ := LiftTriangle.query_triangle g
  exact ⟨f x,f y,f z,f.map_adj hxy,f.map_adj hxz,f.map_adj hyz⟩

private theorem input_cone_bottom_cover {n : ℕ} {x y : Fin (n+1)}
    (h : (CompleteLift.inputCone (⊥ : SimpleGraph (Fin n))).Adj x y) : x = 0 ∨ y = 0 := by
  let e := finSuccEquiv n
  change (GraphCone.cone (⊥ : SimpleGraph (Fin n))).Adj (e x) (e y) at h
  have h₀ : e 0 = none := finSuccEquiv_zero
  cases hx : e x with
  | none => exact Or.inl (e.injective (hx.trans h₀.symm))
  | some a =>
    cases hy : e y with
    | none => exact Or.inr (e.injective (hy.trans h₀.symm))
    | some b => rw [hx,hy] at h; cases h

private theorem disconnected_of_sheets {U : Type*} (G : SimpleGraph (U × Bool))
    (D : Finset (U × Bool)) {x y : U} (hx : (x,false) ∉ D) (hy : (y,true) ∉ D)
    (same : ∀ {a b}, (deleteVertices G D).Adj a b → a.val.2 = b.val.2) :
    ¬ (deleteVertices G D).Connected := by
  intro conn
  have walk_same : ∀ {a b}, (deleteVertices G D).Walk a b → a.val.2 = b.val.2 := by
    intro a b p
    induction p with
    | nil => rfl
    | cons h _ ih => exact (same h).trans ih
  obtain ⟨p⟩ := conn ⟨(x,false),hx⟩ ⟨(y,true),hy⟩
  exact Bool.false_ne_true (walk_same p)

/-- In the original construction the two sign-cone apexes yield a four-vertex
separator for every edgeless input, so the connectivity lower bound cannot
grow with the input order for that construction. -/
theorem empty_input_has_small_cut (n : ℕ) :
    ∃ D : Finset (Fin (4*(n+1)+3) × Bool), D.card ≤ 4 ∧
      ¬ (deleteVertices (CompleteLift.embed (⊥ : SimpleGraph (Fin n))) D).Connected := by
  let G := CompleteLift.inputCone (⊥ : SimpleGraph (Fin n))
  let S := LiftCancellation.signGraph G
  let e := LiftCancellation.signIso G
  let x := e.symm (.inl none)
  let y := e.symm (.inl (some 0))
  let z := e.symm (.inr (⟨0,by omega⟩ : Fin (3*(n+1)+2)))
  let top : Finset (Fin (4*(n+1)+3)) := {x,y}
  let D := top.product (Finset.univ : Finset Bool)
  have hz : z ∉ top := by
    intro h
    rcases Finset.mem_insert.mp h with h | h
    · have he := e.symm.injective h
      cases he
    · have he := e.symm.injective (Finset.mem_singleton.mp h)
      cases he
  have zfree (a : Bool) : (z,a) ∉ D := fun h => hz (Finset.mem_product.mp h).1
  have topCover {a b : Fin (4*(n+1)+3)} (h : S.Adj a b) : a ∈ top ∨ b ∈ top := by
    have edge := e.map_rel_iff.mpr h
    have leftCover : ∀ {q : Fin (4*(n+1)+3)}, e q = .inl none → q ∈ top := by
      intro q hq
      apply Finset.mem_insert.mpr
      exact Or.inl (e.injective (hq.trans (e.apply_symm_apply _).symm))
    have rightCover : ∀ {q : Fin (4*(n+1)+3)}, e q = .inl (some 0) → q ∈ top := by
      intro q hq
      apply Finset.mem_insert.mpr
      exact Or.inr (Finset.mem_singleton.mpr (e.injective (hq.trans (e.apply_symm_apply _).symm)))
    cases ha : e a with
    | inr p =>
      rw [ha] at edge
      cases hb : e b <;> rw [hb] at edge <;> cases edge
    | inl p =>
      rw [ha] at edge
      cases hb : e b with
      | inr q => rw [hb] at edge; cases edge
      | inl q =>
        rw [hb] at edge
        cases p with
        | none => exact Or.inl (leftCover ha)
        | some p =>
          cases q with
          | none => exact Or.inr (leftCover hb)
          | some q =>
            rcases input_cone_bottom_cover edge with hp | hq
            · subst p
              exact Or.inl (rightCover ha)
            · subst q
              exact Or.inr (rightCover hb)
  refine ⟨D, ?_, disconnected_of_sheets _ D (zfree false) (zfree true) ?_⟩
  · have h := Finset.card_insert_le x ({y} : Finset (Fin (4*(n+1)+3)))
    rw [Finset.card_singleton] at h
    have hbool : (Finset.univ : Finset Bool).card = 2 := by decide
    have hc : D.card = top.card * 2 :=
      (Finset.card_product top (Finset.univ : Finset Bool)).trans
        (congrArg (fun k => top.card * k) hbool)
    rw [hc]
    change top.card ≤ 1+1 at h
    omega
  · intro ⟨a,ha⟩ ⟨b,hb⟩ edge
    by_contra hn
    have he : (lift S).Adj a b := edge
    have hCover := topCover (he.2.mp hn)
    rcases hCover with h | h
    · exact ha (Finset.mem_product.mpr ⟨h,Finset.mem_univ _⟩)
    · exact hb (Finset.mem_product.mpr ⟨h,Finset.mem_univ _⟩)

end GraphIsoResearch.LiftConnectivity
