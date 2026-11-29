import RootWalkSearch
import Mathlib.SetTheory.Cardinal.Basic
import Mathlib.LinearAlgebra.Matrix.Rank

namespace GraphIsoResearch.CrownDefect

open scoped Cardinal

abbrev Vertex (m : ℕ) := Fin m × Bool

def crown (m : ℕ) : SimpleGraph (Vertex m) where
  Adj x y := x.1 ≠ y.1 ∧ x.2 ≠ y.2
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance (m : ℕ) : DecidableRel (crown m).Adj := fun x y =>
  inferInstanceAs (Decidable (x.1 ≠ y.1 ∧ x.2 ≠ y.2))

variable {m : ℕ}

/-- The crown can be encoded on the ordinary vertex set of order `2 * m`. -/
def onFin (e : Fin (2 * m) ≃ Vertex m) : SimpleGraph (Fin (2 * m)) :=
  (crown m).comap e

instance (e : Fin (2 * m) ≃ Vertex m) : DecidableRel (onFin e).Adj := fun x y =>
  inferInstanceAs (Decidable ((crown m).Adj (e x) (e y)))

private def indexPerm (p : Equiv.Perm (Fin m)) : crown m ≃g crown m where
  toEquiv := p.prodCongr (Equiv.refl Bool)
  map_rel_iff' := by
    intro u v
    change (p u.1 ≠ p v.1 ∧ u.2 ≠ v.2) ↔ (u.1 ≠ v.1 ∧ u.2 ≠ v.2)
    simp [p.injective.eq_iff]

private def onFinPerm (e : Fin (2 * m) ≃ Vertex m) (p : Equiv.Perm (Fin m)) :
    onFin e ≃g onFin e where
  toEquiv := (e.trans (indexPerm p).toEquiv).trans e.symm
  map_rel_iff' := by
    intro x y
    change (crown m).Adj (e (e.symm (indexPerm p (e x)))) (e (e.symm (indexPerm p (e y)))) ↔ (crown m).Adj (e x) (e y)
    simpa only [Equiv.apply_symm_apply] using ((indexPerm p).map_adj_iff : _ ↔ (crown m).Adj (e x) (e y))

/-- A profile is constant over each of the four classes given by the side
and whether the index equals the root index. -/
theorem profile_eq_of_class (e : Fin (2 * m) ≃ Vertex m) (r u v : Fin (2 * m))
    (hs : (e u).2 = (e v).2) (hi : ((e u).1 = (e r).1) ↔ ((e v).1 = (e r).1)) :
    RootWalkSearch.profile (onFin e) r u = RootWalkSearch.profile (onFin e) r v := by
  by_cases hr : (e u).1 = (e r).1
  · have hv : e u = e v := Prod.ext (hr.trans (hi.mp hr).symm) hs
    rw [e.injective hv]
  have hvr : (e v).1 ≠ (e r).1 := fun h => hr (hi.mpr h)
  let p := Equiv.swap (e u).1 (e v).1
  let f := onFinPerm e p
  have hfix : f r = r := by
    apply e.injective
    change e (e.symm (p (e r).1, (e r).2)) = e r
    rw [e.apply_symm_apply]
    dsimp [p]
    rw [Equiv.swap_apply_of_ne_of_ne (Ne.symm hr) (Ne.symm hvr)]
  have himage : f u = v := by
    apply e.injective
    change e (e.symm (p (e u).1, (e u).2)) = e v
    rw [e.apply_symm_apply]
    dsimp [p]
    rw [Equiv.swap_apply_left, hs]
  simpa only [hfix, himage] using
    (RootWalkSearch.profile_iso (onFin e) (onFin e) f r u).symm


private def code (e : Fin (2*m) ≃ Vertex m) (r u : Fin (2*m)) : Bool × Bool :=
  ((e u).2, decide ((e u).1 = (e r).1))

private theorem profile_factors (e : Fin (2*m) ≃ Vertex m) (r : Fin (2*m)) :
    ∃ f : Bool × Bool → List ℕ, ∀ u,
      RootWalkSearch.profile (onFin e) r u = f (code e r u) := by
  classical
  let profile := RootWalkSearch.profile (onFin e) r
  refine ⟨fun b => if h : ∃ u, code e r u = b then profile h.choose else [], ?_⟩
  intro u
  have hex : ∃ v, code e r v = code e r u := ⟨u, rfl⟩
  simp only [dif_pos hex]
  have h := hex.choose_spec
  apply profile_eq_of_class e r
  · exact (congrArg Prod.fst h).symm
  · have he := congrArg Prod.snd h
    change decide ((e hex.choose).1 = (e r).1) = decide ((e u).1 = (e r).1) at he
    simpa [decide_eq_decide] using he.symm

/-- For every root, at most four distinct truncated walk profiles occur. -/
theorem profiles_card_le_four (e : Fin (2 * m) ≃ Vertex m) (r : Fin (2 * m)) :
    (Finset.univ.image (RootWalkSearch.profile (onFin e) r)).card ≤ 4 := by
  obtain ⟨f, hf⟩ := profile_factors e r
  have hs : Finset.univ.image (RootWalkSearch.profile (onFin e) r) ⊆
      (Finset.univ : Finset (Bool × Bool)).image f := by
    intro x hx
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_image.mpr ⟨code e r u, Finset.mem_univ _, (hf u).symm⟩
  have hfour : (Finset.univ : Finset (Bool × Bool)).card = 4 := by decide
  exact (Finset.card_le_card hs).trans (Finset.card_image_le.trans_eq hfour)

/-- Every crown walk matrix has rank at most four, regardless of its root. -/
theorem rank_le_four (e : Fin (2*m) ≃ Vertex m) (r : Fin (2*m)) :
    (RootWalkSearch.walkMatrix (onFin e) r).rank ≤ 4 := by
  obtain ⟨f, hf⟩ := profile_factors e r
  let M : Matrix (Fin (2*m)) (Bool × Bool) ℤ :=
    fun u c => if c = code e r u then 1 else 0
  let N : Matrix (Bool × Bool) (Fin (2*m)) ℤ :=
    fun c k => ((f c)[k.val]?.getD 0 : ℕ)
  have h : RootWalkSearch.walkMatrix (onFin e) r = M * N := by
    ext u k
    have hentry := congrArg (fun xs : List ℕ => xs[k.val]?.getD 0) (hf u)
    have hnat : (RootWalkSearch.column (onFin e) r k.val).get u =
        (f (code e r u))[k.val]?.getD 0 := by
      simpa [RootWalkSearch.profile, k.isLt] using hentry
    change (↑((RootWalkSearch.column (onFin e) r k.val).get u) : ℤ) = (M * N) u k
    rw [Matrix.mul_apply]
    simp [M, N, hnat, Finset.sum_ite_eq']
  rw [h]
  exact (Matrix.rank_mul_le_left M N).trans (M.rank_le_card_width.trans_eq (by decide))

theorem degree (u : Vertex m) : (crown m).degree u = m - 1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  calc
    ((crown m).neighborFinset u).card = ((Finset.univ : Finset (Fin m)).erase u.1).card := by
      apply Finset.card_bij (fun v _ => v.1)
      · intro v hv
        have h := (SimpleGraph.mem_neighborFinset _ _ _).mp hv
        exact Finset.mem_erase.mpr ⟨h.1.symm, Finset.mem_univ _⟩
      · intro v hv w hw h
        have hv' := ((SimpleGraph.mem_neighborFinset _ _ _).mp hv).2
        have hw' := ((SimpleGraph.mem_neighborFinset _ _ _).mp hw).2
        refine Prod.ext h ?_
        have aux {a b c : Bool} (hb : a ≠ b) (hc : a ≠ c) : b = c := by
          cases a <;> cases b <;> cases c <;> simp_all
        exact aux hv' hw'
      · intro i hi
        refine ⟨(i, !u.2), (SimpleGraph.mem_neighborFinset _ _ _).mpr
          ⟨(Finset.mem_erase.mp hi).1.symm, ?_⟩, rfl⟩
        change u.2 ≠ !u.2
        cases u.2 <;> decide
    _ = m - 1 := by simp

theorem short_walks (hm : 3 ≤ m) (u v : Vertex m) :
    ∃ p : (crown m).Walk u v, p.length ≤ 3 := by
  obtain ⟨u,a⟩ := u
  obtain ⟨v,b⟩ := v
  have card : 3 ≤ #(Fin m) := by simpa using hm
  by_cases hs : a = b
  · subst b
    obtain ⟨w, hw₁, hw₂⟩ := Cardinal.exists_ne_ne_of_three_le card u v
    have hn : a ≠ !a := by cases a <;> decide
    have h₁ : (crown m).Adj (u,a) (w,!a) := ⟨hw₁.symm, hn⟩
    have h₂ : (crown m).Adj (w,!a) (v,a) := ⟨hw₂, hn.symm⟩
    exact ⟨.cons h₁ h₂.toWalk, by simp⟩
  by_cases hi : u = v
  · subst v
    obtain ⟨w, hw, _⟩ := Cardinal.exists_ne_ne_of_three_le card u u
    obtain ⟨z, hz₁, hz₂⟩ := Cardinal.exists_ne_ne_of_three_le card u w
    have h₁ : (crown m).Adj (u,a) (w,b) := ⟨hw.symm, hs⟩
    have h₂ : (crown m).Adj (w,b) (z,a) := ⟨hz₂.symm, Ne.symm hs⟩
    have h₃ : (crown m).Adj (z,a) (u,b) := ⟨hz₁, hs⟩
    exact ⟨.cons h₁ (.cons h₂ h₃.toWalk), le_rfl⟩
  · exact ⟨(show (crown m).Adj (u,a) (v,b) from ⟨hi, hs⟩).toWalk, by simp⟩

theorem connected (hm : 3 ≤ m) : (crown m).Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  let r : Vertex m := (⟨0, by omega⟩, false)
  exact ⟨r, fun v => by obtain ⟨p, _⟩ := short_walks hm r v; exact ⟨p⟩⟩

/-- A relabeling between the standard encoding and the product presentation. -/
def onFinIso (e : Fin (2*m) ≃ Vertex m) : onFin e ≃g crown m :=
  ⟨e, by intros; rfl⟩

theorem onFin_degree (e : Fin (2*m) ≃ Vertex m) (u : Fin (2*m)) :
    (onFin e).degree u = m - 1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← degree (e u),
    ← SimpleGraph.card_neighborFinset_eq_degree]
  apply Finset.card_bij (fun v _ => e v)
  · intro v hv
    exact (SimpleGraph.mem_neighborFinset _ _ _).mpr
      ((onFinIso e).map_adj_iff.mpr ((SimpleGraph.mem_neighborFinset _ _ _).mp hv))
  · intro a _ b _ h
    exact e.injective h
  · intro v hv
    exact ⟨e.symm v, (SimpleGraph.mem_neighborFinset _ _ _).mpr
      (show (crown m).Adj (e u) (e (e.symm v)) from by simpa using hv),
      e.apply_symm_apply v⟩

theorem onFin_short_walks (e : Fin (2*m) ≃ Vertex m) (hm : 3 ≤ m) (u v : Fin (2*m)) :
    ∃ p : (onFin e).Walk u v, p.length ≤ 3 := by
  obtain ⟨p, hp⟩ := short_walks hm (e u) (e v)
  let q : (onFin e).Walk (e.symm (e u)) (e.symm (e v)) := p.map (onFinIso e).symm.toHom
  refine ⟨q.copy (e.symm_apply_apply u) (e.symm_apply_apply v), ?_⟩
  rw [SimpleGraph.Walk.length_copy]
  change (p.map (onFinIso e).symm.toHom).length ≤ 3
  rwa [SimpleGraph.Walk.length_map]

theorem onFin_connected (e : Fin (2*m) ≃ Vertex m) (hm : 3 ≤ m) : (onFin e).Connected :=
  (onFinIso e).connected_iff.mpr (connected hm)

/-- Use any vertex enumeration supplied by the finite cardinality equality. -/
noncomputable def enumeration (m : ℕ) : Fin (2*m) ≃ Vertex m :=
  (Fintype.equivFinOfCardEq (by simp [Vertex, Fintype.card_prod, Nat.mul_comm])).symm

end GraphIsoResearch.CrownDefect
