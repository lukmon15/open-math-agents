import TreePruning
import Mathlib.Data.List.Nodup

/-! Executable root-to-leaf traversal for graph trees. -/

namespace GraphIsoResearch.TreeTraversal

open TreeExterior TreePruning SimpleGraph

variable {V : Type*} (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj]

def children (vertices visited : List V) (r : V) : List V :=
  vertices.filter fun x => decide (G.Adj r x ∧ x ∉ visited)

@[simp] theorem mem_children (vertices visited : List V) (r x : V) :
    x ∈ children G vertices visited r ↔ x ∈ vertices ∧ G.Adj r x ∧ x ∉ visited := by
  simp [children]

/-- Retain ancestors as a visited set. On a tree the unique path property
ensures that the traversal visits each branch without cycles. -/
def traverse (vertices : List V) : ℕ → List V → V → Tree
  | 0, _, _ => .node 0 Fin.elim0
  | fuel + 1, visited, r =>
    let next := children G vertices visited r
    .node next.length (fun i => traverse vertices fuel (r :: visited) (next.get i))

private noncomputable def childrenIndex (vertices visited : List V) (r : V)
    (nodup : vertices.Nodup) (all : ∀ x, x ∈ vertices) :
    Fin (children G vertices visited r).length ≃ {x : V // G.Adj r x ∧ x ∉ visited} := by
  let next := children G vertices visited r
  let get (i : Fin next.length) : {x : V // G.Adj r x ∧ x ∉ visited} :=
    ⟨next.get i, ((mem_children G vertices visited r _).mp (List.get_mem next i)).2⟩
  have unique : next.Nodup := nodup.filter _
  refine Equiv.ofBijective get ⟨fun i j h => unique.injective_get (congrArg Subtype.val h), ?_⟩
  rintro ⟨x, hx⟩
  have hm : x ∈ next := (mem_children G vertices visited r x).mpr ⟨all x, hx⟩
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp hm
  exact ⟨i, Subtype.ext hi⟩

variable {W : Type*} (H : SimpleGraph W) [DecidableEq W] [DecidableRel H.Adj]

private noncomputable def childrenMap (f : G ↪g H) (r : V)
    (visited : List V) (seen : List W)
    (same : ∀ x, f x ∈ seen ↔ x ∈ visited)
    (closed : ∀ x y, H.Adj (f x) y → y ∉ seen → y ∈ Set.range f) :
    {x : V // G.Adj r x ∧ x ∉ visited} ≃ {y : W // H.Adj (f r) y ∧ y ∉ seen} := by
  let map (x : {x : V // G.Adj r x ∧ x ∉ visited}) :
      {y : W // H.Adj (f r) y ∧ y ∉ seen} :=
    ⟨f x.val, f.map_rel_iff.mpr x.property.1, fun hy => x.property.2 ((same x.val).mp hy)⟩
  refine Equiv.ofBijective map ⟨fun x y h => Subtype.ext (f.injective (congrArg Subtype.val h)), ?_⟩
  rintro ⟨y, hy, hy'⟩
  obtain ⟨x, rfl⟩ := closed r y hy hy'
  exact ⟨⟨x, f.map_rel_iff.mp hy, fun hx => hy' ((same x).mpr hx)⟩, rfl⟩

private theorem traverse_transport (fuel : ℕ) (f : G ↪g H)
    (vs : List V) (ws : List W) (vn : vs.Nodup) (wn : ws.Nodup)
    (va : ∀ x, x ∈ vs) (wa : ∀ y, y ∈ ws) :
    ∀ (r : V) (visited : List V) (seen : List W),
      (∀ x, f x ∈ seen ↔ x ∈ visited) →
      (∀ x y, H.Adj (f x) y → y ∉ seen → y ∈ Set.range f) →
      Isomorphic (traverse G vs fuel visited r) (traverse H ws fuel seen (f r)) := by
  induction fuel with
  | zero =>
    intro r visited seen same closed
    exact .node (Equiv.refl _) (fun i => i.elim0)
  | succ fuel ih =>
    intro r visited seen same closed
    rw [traverse, traverse]
    let a := childrenIndex G vs visited r vn va
    let b := childrenIndex H ws seen (f r) wn wa
    let e := a.trans ((childrenMap G H f r visited seen same closed).trans b.symm)
    refine .node e (fun i => ?_)
    have hchild := congrArg Subtype.val (b.apply_symm_apply (childrenMap G H f r visited seen same closed (a i)))
    change (children H ws seen (f r)).get (e i) = f ((children G vs visited r).get i) at hchild
    rw [hchild]
    apply ih
    · intro x
      simp only [List.mem_cons, f.injective.eq_iff, same]
    · intro x y hxy hmem
      exact closed x y hxy (fun hy => hmem (List.mem_cons_of_mem _ hy))

private def branchEmbedding (r : V) (c : Branch G r) : c.toSimpleGraph ↪g G where
  toEmbedding := ⟨fun x => x.val.val, fun _ _ eq => Subtype.ext (Subtype.ext eq)⟩
  map_rel_iff' := Iff.rfl

omit [DecidableEq V] [DecidableRel G.Adj] in
private theorem branch_closed (r : V) (c : Branch G r) (x : c.supp) (y : V)
    (adj : G.Adj (branchEmbedding G r c x) y) (hy : y ∉ [r]) :
    y ∈ Set.range (branchEmbedding G r c) := by
  let w : below r := ⟨y, fun eq => hy (List.mem_singleton.mpr eq)⟩
  have h : (deleteRoot G r).Adj x.val w := adj
  exact ⟨⟨w, c.mem_supp_of_adj_mem_supp x.property h⟩, rfl⟩

private noncomputable def rootIndex (tree : G.IsTree) (r : V) :
    Branch G r ≃ {x : V // G.Adj r x ∧ x ∉ ([] : List V)} := by
  let toNeighbor (c : Branch G r) : {x : V // G.Adj r x ∧ x ∉ ([] : List V)} :=
    ⟨(branchRoot G tree r c).val.val,
      (branch_adj_root_iff G tree r c _).mpr rfl, by simp⟩
  refine Equiv.ofBijective toNeighbor ⟨?_, ?_⟩
  · intro c d h
    have same : (branchRoot G tree r c).val = (branchRoot G tree r d).val :=
      Subtype.ext (congrArg (fun x : {x : V // G.Adj r x ∧ x ∉ ([] : List V)} => x.val) h)
    exact (branchRoot G tree r c).property.symm.trans
      ((congrArg (deleteRoot G r).connectedComponentMk same).trans
        (branchRoot G tree r d).property)
  · rintro ⟨x, hx, _⟩
    let w : below r := ⟨x, hx.ne.symm⟩
    let c := (deleteRoot G r).connectedComponentMk w
    have eq := (branch_adj_root_iff G tree r c ⟨w, rfl⟩).mp hx
    refine ⟨c, Subtype.ext ?_⟩
    exact congrArg (fun v : c.supp => v.val.val) eq.symm

/-- Executable traversal agrees with the root-deletion representation, for
any fuel. Only the proof uses component representatives. -/
theorem traverse_agrees (fuel : ℕ) :
    ∀ {V : Type} [Finite V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (tree : G.IsTree) (r : V) (vs : List V),
      vs.Nodup → (∀ v, v ∈ vs) →
        Isomorphic (traverse G vs fuel [] r) (ofGraph fuel G tree r) := by
  induction fuel with
  | zero =>
    intro V _ _ G _ tree r vs _ _
    exact .node (Equiv.refl _) (fun i => i.elim0)
  | succ fuel ih =>
    intro V _ _ G _ tree r vs nodup all
    rw [traverse, ofGraph]
    let ix := childrenIndex G vs [] r nodup all
    let nx := rootIndex G tree r
    let bx := branchIndex G r
    let e := ix.trans (nx.symm.trans bx.symm)
    refine .node e (fun i => ?_)
    let c := bx (e i)
    have hc : nx c = ix i := by
      change nx (bx (bx.symm (nx.symm (ix i)))) = ix i
      rw [bx.apply_symm_apply, nx.apply_symm_apply]
    have hroot : branchEmbedding G r c (branchRoot G tree r c) =
        (children G vs [] r).get i := congrArg Subtype.val hc
    classical
    let labels := @Fintype.equivFin c.supp (Fintype.ofFinite c.supp)
    let cs := List.ofFn labels.symm
    have cn : cs.Nodup := by
      exact List.nodup_ofFn.mpr labels.symm.injective
    have ca (x : c.supp) : x ∈ cs :=
      List.mem_ofFn.mpr ⟨labels x, labels.symm_apply_apply x⟩
    have htransport := traverse_transport c.toSimpleGraph G fuel (branchEmbedding G r c)
      cs vs cn nodup ca all (branchRoot G tree r c) [] [r]
      (fun x => by
        change x.val.val ∈ [r] ↔ x ∈ ([] : List c.supp)
        simp [x.val.property]) (branch_closed G r c)
    have hb := ih c.toSimpleGraph (branch_isTree G tree r c) (branchRoot G tree r c) cs cn ca
    apply (TreeExterior.code_eq_iff _ _).mp
    refine ?_
    exact ((TreeExterior.code_eq_iff _ _).mpr (hroot ▸ htransport)).symm.trans
      ((TreeExterior.code_eq_iff _ _).mpr hb)

section Decision

variable {n m : ℕ} (G : SimpleGraph (Fin n)) (H : SimpleGraph (Fin m))
variable [DecidableRel G.Adj] [DecidableRel H.Adj]

/-- Compute the source root code once and scan the target root codes. -/
def checkFrom (r : Fin n) : Bool :=
  let fuel := max n m
  let source := code (traverse G (List.finRange n) fuel [] r)
  (List.finRange m).any fun s =>
    decide (source = code (traverse H (List.finRange m) fuel [] s))

theorem checkFrom_correct (tg : G.IsTree) (th : H.IsTree) (r : Fin n) :
    checkFrom G H r = true ↔ Nonempty (G ≃g H) := by
  let fuel := max n m
  have nf : Nat.card (Fin n) ≤ fuel := by simp [fuel]
  have mf : Nat.card (Fin m) ≤ fuel := by simp [fuel]
  rw [unrooted_iff G H tg th r fuel nf mf]
  simp only [checkFrom, List.any_eq_true, List.mem_finRange, true_and, decide_eq_true_eq]
  have hg := (code_eq_iff _ _).mpr (traverse_agrees fuel G tg r (List.finRange n)
    (List.nodup_finRange n) List.mem_finRange)
  have hh (s : Fin m) := (code_eq_iff _ _).mpr (traverse_agrees fuel H th s (List.finRange m)
    (List.nodup_finRange m) List.mem_finRange)
  exact exists_congr (fun s => by rw [← hg, ← hh s])

/-- An unrooted tree-isomorphism test on two explicitly labeled graphs. -/
def check : Bool :=
  if h : 0 < n then checkFrom G H ⟨0, h⟩ else decide (m = 0)

theorem check_correct (tg : G.IsTree) (th : H.IsTree) :
    check G H = true ↔ Nonempty (G ≃g H) := by
  have h : 0 < n := by
    obtain ⟨r⟩ := tg.connected.nonempty
    exact Nat.zero_lt_of_lt r.isLt
  rw [check, dif_pos h]
  exact checkFrom_correct G H tg th _

end Decision

end GraphIsoResearch.TreeTraversal
