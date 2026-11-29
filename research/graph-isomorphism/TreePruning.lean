import TreeExterior
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Fintype.EquivFin

/-! Root deletion decomposes a graph tree into smaller rooted branches. -/

namespace GraphIsoResearch.TreePruning

open SimpleGraph

variable {V : Type*} (G : SimpleGraph V)

abbrev below (r : V) := {v : V // v ≠ r}

def deleteRoot (r : V) : SimpleGraph (below r) :=
  G.comap Subtype.val

private def includeBelow (r : V) : deleteRoot G r ↪g G :=
  SimpleGraph.Embedding.induce _

theorem branch_attachment (tree : G.IsTree) (r : V)
    (c : (deleteRoot G r).ConnectedComponent) :
    ∃! v : below r, (deleteRoot G r).connectedComponentMk v = c ∧ G.Adj r v.val := by
  classical
  induction c using SimpleGraph.ConnectedComponent.ind with
  | _ x =>
    obtain ⟨x, hx⟩ := x
    obtain ⟨p, hp⟩ := tree.connected.exists_isPath r x
    cases p with
    | nil => exact (hx rfl).elim
    | cons h q =>
      have avoid : r ∉ q.support := ((SimpleGraph.Walk.cons_isPath_iff h q).mp hp).2
      have all (w : V) (hw : w ∈ q.support) : w ∈ ({r}ᶜ : Set V) :=
        fun eq => avoid ((Set.mem_singleton_iff.mp eq).symm ▸ hw)
      let z : below r := ⟨_, h.ne.symm⟩
      have qr : (deleteRoot G r).Reachable z ⟨x, hx⟩ :=
        ⟨(q.induce ({r}ᶜ : Set V) all).copy (Subtype.ext rfl) (Subtype.ext rfl)⟩
      refine ⟨z, ⟨(SimpleGraph.ConnectedComponent.sound qr), h⟩, ?_⟩
      intro y hy
      have reach := SimpleGraph.ConnectedComponent.exact (hy.1.trans (SimpleGraph.ConnectedComponent.sound qr).symm)
      obtain ⟨s, hs⟩ := reach.exists_isPath
      let t := s.map (includeBelow G r).toHom
      have ht : t.IsPath := hs.map (includeBelow G r).injective
      have notin : r ∉ t.support := by
        rw [SimpleGraph.Walk.support_map]
        rintro hmem
        obtain ⟨w, _, hw⟩ := List.mem_map.mp hmem
        exact w.property hw
      have hc : (t.cons hy.2).IsPath :=
        ht.cons notin
      have first := tree.isAcyclic.eq_snd_of_adj_start hc h (t.cons hy.2).end_mem_support
      apply Subtype.ext
      exact (SimpleGraph.Walk.snd_cons t hy.2).symm.trans first.symm

abbrev Branch (r : V) := (deleteRoot G r).ConnectedComponent

noncomputable def branchRoot (tree : G.IsTree) (r : V) (c : Branch G r) : c.supp :=
  ⟨(branch_attachment G tree r c).choose, (branch_attachment G tree r c).choose_spec.1.1⟩

theorem branch_adj_root_iff (tree : G.IsTree) (r : V) (c : Branch G r) (v : c.supp) :
    G.Adj r v.val.val ↔ v = branchRoot G tree r c := by
  have h := (branch_attachment G tree r c).choose_spec
  constructor
  · intro hv
    exact Subtype.ext (h.2 v.val ⟨v.property, hv⟩)
  · rintro rfl
    exact h.1.2

theorem branch_isTree (tree : G.IsTree) (r : V) (c : Branch G r) : c.toSimpleGraph.IsTree :=
  (tree.isAcyclic.embedding (includeBelow G r)).isTree_connectedComponent c

private def unbranch (r : V) (c : Branch G r) (x : c.supp) : V := x.val.val

private theorem unbranch_injective (r : V) (c : Branch G r) :
    Function.Injective (unbranch G r c) := fun _ _ h => Subtype.ext (Subtype.ext h)

instance branchFinite [Finite V] (r : V) (c : Branch G r) : Finite c.supp :=
  Finite.of_injective (unbranch G r c) (unbranch_injective G r c)

theorem branch_card_lt [Finite V] (r : V) (c : Branch G r) :
    Nat.card c.supp < Nat.card V := by
  classical
  let instV := Fintype.ofFinite V
  let instC := Fintype.ofFinite c.supp
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact Fintype.card_lt_of_injective_of_notMem (b := r) _ (unbranch_injective G r c)
    (fun ⟨x, hx⟩ => x.val.property hx)

theorem branch_off (r : V) (c d : Branch G r) (x : c.supp) (y : d.supp) :
    G.Adj (unbranch G r c x) (unbranch G r d y) → c = d := by
  intro h
  exact x.property.symm.trans ((SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj (show (deleteRoot G r).Adj x.val y.val from h)).trans y.property)

private theorem component_mk_surjective (r : V) :
    Function.Surjective (deleteRoot G r).connectedComponentMk :=
  fun c => c.ind (fun v => ⟨v, rfl⟩)

noncomputable def branchIndex [Finite V] (r : V) :
    Fin (Nat.card (Branch G r)) ≃ Branch G r := by
  letI : Finite (Branch G r) := Finite.of_surjective _ (component_mk_surjective G r)
  exact (Finite.equivFinOfCardEq rfl).symm

/-- Recursively unfold the root-deletion branches. A fuel bound of at least the
number of vertices reaches every vertex, since all branches are smaller. -/
noncomputable def ofGraph : (fuel : ℕ) → {V : Type} → [Finite V] →
    (G : SimpleGraph V) → G.IsTree → V → TreeExterior.Tree
  | 0, _, _, _, _, _ => .node 0 Fin.elim0
  | fuel + 1, _, _, G, tree, r =>
    .node (Nat.card (Branch G r)) fun i =>
      let c := branchIndex G r i
      ofGraph fuel c.toSimpleGraph (branch_isTree G tree r c) (branchRoot G tree r c)

private def fromParts (r : V) : Option (Σ c : Branch G r, c.supp) → V
  | none => r
  | some x => unbranch G r x.1 x.2

private theorem fromParts_bijective (r : V) : Function.Bijective (fromParts G r) := by
  constructor
  · rintro (_ | ⟨c, x⟩) (_ | ⟨d, y⟩) h
    · rfl
    · exact (y.val.property h.symm).elim
    · exact (x.val.property h).elim
    · have eqv : x.val = y.val := Subtype.ext h
      have eqc : c = d := x.property.symm.trans
        ((congrArg (deleteRoot G r).connectedComponentMk eqv).trans y.property)
      subst d
      have eqx : x = y := Subtype.ext eqv
      subst y
      rfl
  · intro v
    by_cases hv : v = r
    · exact ⟨none, hv.symm⟩
    · let w : below r := ⟨v, hv⟩
      exact ⟨some ⟨(deleteRoot G r).connectedComponentMk w, ⟨w, rfl⟩⟩, rfl⟩

private noncomputable def partsEquiv (r : V) : Option (Σ c : Branch G r, c.supp) ≃ V :=
  Equiv.ofBijective _ (fromParts_bijective G r)

variable {W : Type*} (H : SimpleGraph W)

/-- Assemble a root-preserving isomorphism from a matching of branches and
root-preserving isomorphisms between the matched branches. -/
noncomputable def assemble (tg : G.IsTree) (th : H.IsTree) (r : V) (s : W)
    (e : Branch G r ≃ Branch H s)
    (f : ∀ c : Branch G r, c.toSimpleGraph ≃g (e c).toSimpleGraph)
    (roots : ∀ c, f c (branchRoot G tg r c) = branchRoot H th s (e c)) :
    {g : G ≃g H // g r = s} := by
  let middle : Option (Σ c : Branch G r, c.supp) ≃ Option (Σ d : Branch H s, d.supp) :=
    Equiv.optionCongr (Equiv.sigmaCongr e fun c => (f c).toEquiv)
  let g := (partsEquiv G r).symm.trans (middle.trans (partsEquiv H s))
  have onRoot : g r = s := by
    change partsEquiv H s (middle ((partsEquiv G r).symm ((partsEquiv G r) none))) = _
    rw [Equiv.symm_apply_apply]
    rfl
  have onBranch (c) (x : c.supp) :
      g (unbranch G r c x) = unbranch H s (e c) (f c x) := by
    change partsEquiv H s (middle ((partsEquiv G r).symm (partsEquiv G r (some ⟨c, x⟩)))) = _
    rw [Equiv.symm_apply_apply]
    rfl
  refine ⟨⟨g, fun {x y} => ?_⟩, onRoot⟩
  obtain ⟨a, rfl⟩ := (fromParts_bijective G r).2 x
  obtain ⟨b, rfl⟩ := (fromParts_bijective G r).2 y
  rcases a with _ | ⟨a, x⟩ <;> rcases b with _ | ⟨b, y⟩
  · change H.Adj (g r) (g r) ↔ G.Adj r r
    rw [onRoot]
    simp
  · change H.Adj (g r) (g (unbranch G r b y)) ↔ G.Adj r (unbranch G r b y)
    rw [onRoot, onBranch]
    change H.Adj s (f b y).val.val ↔ G.Adj r y.val.val
    rw [branch_adj_root_iff H th, branch_adj_root_iff G tg, ← roots, (f b).injective.eq_iff]
  · change H.Adj (g (unbranch G r a x)) (g r) ↔ G.Adj (unbranch G r a x) r
    rw [H.adj_comm, G.adj_comm, onRoot, onBranch]
    change H.Adj s (f a x).val.val ↔ G.Adj r x.val.val
    rw [branch_adj_root_iff H th, branch_adj_root_iff G tg, ← roots, (f a).injective.eq_iff]
  · change H.Adj (g (unbranch G r a x)) (g (unbranch G r b y)) ↔
      G.Adj (unbranch G r a x) (unbranch G r b y)
    rw [onBranch, onBranch]
    by_cases h : a = b
    · subst b
      exact (f a).map_rel_iff
    · exact iff_of_false (fun ht => h (e.injective (branch_off H s _ _ _ _ ht)))
        (fun ht => h (branch_off G r _ _ _ _ ht))

def deleteRootIso {r : V} {s : W} (f : G ≃g H) (hf : f r = s) :
    deleteRoot G r ≃g deleteRoot H s where
  toEquiv := f.toEquiv.subtypeEquiv (fun x => by
    change x ≠ r ↔ f x ≠ s
    rw [← hf, f.injective.ne_iff])
  map_rel_iff' := fun {_ _} => f.map_rel_iff

def componentIso {r : V} {s : W} (f : deleteRoot G r ≃g deleteRoot H s) (c : Branch G r) :
    c.toSimpleGraph ≃g (f.connectedComponentEquiv c).toSimpleGraph where
  toEquiv := f.toEquiv.subtypeEquiv (fun x => by
    change (deleteRoot G r).connectedComponentMk x = c ↔
      (deleteRoot H s).connectedComponentMk (f x) = c.map f
    exact ConnectedComponent.iso_image_comp_eq_map_iff_eq_comp.symm)
  map_rel_iff' := fun {_ _} => f.map_rel_iff

theorem componentIso_root (tg : G.IsTree) (th : H.IsTree) {r : V} {s : W}
    (f : G ≃g H) (hf : f r = s) (c : Branch G r) :
    componentIso G H (deleteRootIso G H f hf) c (branchRoot G tg r c) =
      branchRoot H th s ((deleteRootIso G H f hf).connectedComponentEquiv c) := by
  apply (branch_adj_root_iff H th s _ _).mp
  change H.Adj s (f (branchRoot G tg r c).val.val)
  rw [← hf]
  exact f.map_rel_iff.mpr ((branch_adj_root_iff G tg r c _).mpr rfl)

/-- For fuel at least the vertex count of each tree, equality of extracted
rooted codes characterizes root-preserving isomorphism of the actual graphs. -/
theorem ofGraph_correct (fuel : ℕ) :
    ∀ {V W : Type} [Finite V] [Finite W] (G : SimpleGraph V) (H : SimpleGraph W)
      (tg : G.IsTree) (th : H.IsTree) (r : V) (s : W),
      Nat.card V ≤ fuel → Nat.card W ≤ fuel →
      (TreeExterior.code (ofGraph fuel G tg r) = TreeExterior.code (ofGraph fuel H th s) ↔
        Nonempty {f : G ≃g H // f r = s}) := by
  induction fuel with
  | zero =>
    intro V W _ _ G H tg th r s countG _
    have : Nonempty V := ⟨r⟩
    have h := Nat.card_pos (α := V)
    omega
  | succ fuel ih =>
    intro V W _ _ G H tg th r s countG countH
    let gix := branchIndex G r
    let hix := branchIndex H s
    have smallG (c : Branch G r) : Nat.card c.supp ≤ fuel := by
      have h := branch_card_lt G r c
      omega
    have smallH (d : Branch H s) : Nat.card d.supp ≤ fuel := by
      have h := branch_card_lt H s d
      omega
    rw [TreeExterior.code_eq_iff]
    constructor
    · intro same
      rw [ofGraph, ofGraph] at same
      cases same with
      | node e children =>
        let branchMatch := gix.symm.trans (e.trans hix)
        have matched (i : Fin (Nat.card (Branch G r))) :
            Nonempty {f : (gix i).toSimpleGraph ≃g (hix (e i)).toSimpleGraph //
              f (branchRoot G tg r (gix i)) = branchRoot H th s (hix (e i))} := by
          apply (ih _ _ _ _ _ _ (smallG (gix i)) (smallH (hix (e i)))).mp
          exact (TreeExterior.code_eq_iff _ _).mpr (children i)
        have aligned (c : Branch G r) : Nonempty
            {f : c.toSimpleGraph ≃g (branchMatch c).toSimpleGraph //
              f (branchRoot G tg r c) = branchRoot H th s (branchMatch c)} := by
          have h := matched (gix.symm c)
          rwa [gix.apply_symm_apply] at h
        classical
        exact ⟨assemble G H tg th r s branchMatch
          (fun c => (aligned c).some.val) (fun c => (aligned c).some.property)⟩
    · rintro ⟨f, hf⟩
      let cut := deleteRootIso G H f hf
      let e := gix.trans (cut.connectedComponentEquiv.trans hix.symm)
      rw [ofGraph, ofGraph]
      refine TreeExterior.Isomorphic.node e (fun i => ?_)
      apply (TreeExterior.code_eq_iff _ _).mp
      apply (ih _ _ _ _ _ _ (smallG (gix i)) (smallH (hix (e i)))).mpr
      have aligned : hix (e i) = cut.connectedComponentEquiv (gix i) := hix.apply_symm_apply _
      rw [aligned]
      exact ⟨componentIso G H cut (gix i), componentIso_root G H tg th f hf (gix i)⟩

/-- Fix any source root. Searching the target roots suffices to test
unrooted tree isomorphism once the rooted codes have been computed. -/
theorem unrooted_iff {V W : Type} [Finite V] [Finite W]
    (G : SimpleGraph V) (H : SimpleGraph W) (tg : G.IsTree) (th : H.IsTree)
    (r : V) (fuel : ℕ) (hg : Nat.card V ≤ fuel) (hh : Nat.card W ≤ fuel) :
    Nonempty (G ≃g H) ↔ ∃ s : W,
      TreeExterior.code (ofGraph fuel G tg r) = TreeExterior.code (ofGraph fuel H th s) := by
  constructor
  · rintro ⟨f⟩
    exact ⟨f r, (ofGraph_correct fuel G H tg th r (f r) hg hh).mpr ⟨f, rfl⟩⟩
  · rintro ⟨s, h⟩
    obtain ⟨f, _⟩ := (ofGraph_correct fuel G H tg th r s hg hh).mp h
    exact ⟨f⟩

end GraphIsoResearch.TreePruning
