import CliqueExteriorSearch
import TreeTraversal

/-! Search the extremal cliques whose complementary exteriors are trees. -/

namespace GraphIsoResearch.ExtremalTreeSearch

open SimpleGraph CliqueEnumeration CliqueExteriorSearch

section Connectivity

variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

private def step (seen : Finset (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter fun v => v ∈ seen ∨ ∃ w ∈ seen, G.Adj w v

private def grow : ℕ → Finset (Fin n) → Finset (Fin n)
  | 0, s => s
  | k+1, s => grow k (step G s)

private theorem mem_step (s : Finset (Fin n)) (v : Fin n) :
    v ∈ step G s ↔ v ∈ s ∨ ∃ w ∈ s, G.Adj w v := by simp [step]

private theorem grow_contains (k : ℕ) (s : Finset (Fin n)) {v : Fin n} (h : v ∈ s) :
    v ∈ grow G k s := by
  induction k generalizing s with
  | zero => exact h
  | succ k ih => exact ih _ ((mem_step G s v).mpr (Or.inl h))

private theorem grow_reachable (k : ℕ) (s : Finset (Fin n)) (root : Fin n)
    (hs : ∀ v ∈ s, G.Reachable root v) (v : Fin n) (hv : v ∈ grow G k s) :
    G.Reachable root v := by
  induction k generalizing s with
  | zero => exact hs v hv
  | succ k ih =>
    apply ih (step G s) _ hv
    intro v hv
    rcases (mem_step G s v).mp hv with h | ⟨w, hw, ha⟩
    · exact hs v h
    · exact (hs w hw).trans ha.reachable

private theorem grow_walk (k : ℕ) (s : Finset (Fin n)) {u v : Fin n}
    (p : G.Walk u v) (hu : u ∈ s) (hp : p.length ≤ k) : v ∈ grow G k s := by
  induction p generalizing k s with
  | nil => exact grow_contains G k s hu
  | @cons u w v e p ih =>
    cases k with
    | zero => simp at hp
    | succ k =>
      apply ih k (step G s) ((mem_step G s w).mpr (Or.inr ⟨u,hu,e⟩))
      exact Nat.le_of_succ_le_succ hp

/-- Repeatedly grow the root's reachable set for n rounds. -/
def connectedCheck : Bool :=
  if hn : 0 < n then decide (grow G n {⟨0, hn⟩} = Finset.univ) else false

theorem connectedCheck_correct : connectedCheck G = true ↔ G.Connected := by
  unfold connectedCheck
  split
  · rename_i hn
    let r : Fin n := ⟨0,hn⟩
    rw [decide_eq_true_eq]
    constructor
    · intro eq
      rw [SimpleGraph.connected_iff_exists_forall_reachable]
      refine ⟨r, fun v => grow_reachable G n {r} r ?_ v ?_⟩
      · intro u hu
        obtain rfl := Finset.mem_singleton.mp hu
        exact SimpleGraph.Reachable.rfl
      · rw [eq]
        exact Finset.mem_univ v
    · intro conn
      apply Finset.eq_univ_of_forall
      intro v
      obtain ⟨p, hp⟩ := conn.exists_isPath r v
      have len : p.length < n := by simpa using hp.length_lt
      exact grow_walk G n {r} p (Finset.mem_singleton_self _) len.le
  · rename_i hn
    simp only [Bool.false_eq_true, false_iff]
    intro conn
    obtain ⟨v⟩ := conn.nonempty
    exact hn (Nat.zero_lt_of_lt v.isLt)

end Connectivity

section Search

variable {n : ℕ} (G H : SimpleGraph (Fin n)) [DecidableRel G.Adj] [DecidableRel H.Adj]

/-- The extremal clique candidates whose exterior complements are connected. -/
def treeCandidates (d : ℕ) : List (Finset (Fin n)) :=
  (extremal G d).filter fun C => connectedCheck (exterior G C)ᶜ

theorem treeCandidates_count (d : ℕ) : (treeCandidates G d).length ≤ n^2 :=
  (List.length_filter_le _ _).trans (extremal_count G d)

/-- Fix the first suitable source clique and compare only suitable target
cliques by the executable tree-isomorphism algorithm. -/
def search (d : ℕ) : Bool :=
  match (treeCandidates G d).head? with
  | none => false
  | some C => (treeCandidates H d).any fun D => TreeTraversal.check (exterior G C)ᶜ (exterior H D)ᶜ

private theorem degree_pos {d : ℕ} (half : n = 2*(d+1)) (cg : G.Connected)
    (rg : ∀ u, G.degree u = d) : 0 < d := by
  have : Nontrivial (Fin n) := Fintype.one_lt_card_iff_nontrivial.mp (by simp; omega)
  let u : Fin n := ⟨0, by omega⟩
  obtain ⟨v, hv⟩ := cg.preconnected.exists_adj_of_nontrivial u
  rw [← rg u, G.degree_pos]
  exact fun isolated => isolated v hv

theorem mem_treeCandidates {d : ℕ} (C : Finset (Fin n))
    (half : n = 2*(d+1)) (cg : G.Connected) (rg : ∀ u, G.degree u = d) :
    C ∈ treeCandidates G d ↔
      (C.card = d ∧ G.IsClique C) ∧ (exterior G C)ᶜ.Connected := by
  simp only [treeCandidates, List.mem_filter, connectedCheck_correct,
    mem_extremal G C (degree_pos G half cg rg) (by omega) cg rg]

theorem correct {d : ℕ} (half : n = 2*(d+1)) (cg : G.Connected) (ch : H.Connected)
    (rg : ∀ u, G.degree u = d) (rh : ∀ u, H.degree u = d)
    (source : ∃ C : Finset (Fin n), (C.card = d ∧ G.IsClique C) ∧ (exterior G C)ᶜ.Connected) :
    search G H d = true ↔ Nonempty (G ≃g H) := by
  obtain ⟨C₀, h₀⟩ := source
  have hm := (mem_treeCandidates G C₀ half cg rg).mpr h₀
  cases head : (treeCandidates G d).head? with
  | none => simp [List.head?_eq_none_iff.mp head] at hm
  | some C =>
    have hC := (mem_treeCandidates G C half cg rg).mp (List.mem_of_mem_head? head)
    have treeC := tree_of_connected G C hC.1.2 hC.1.1 rg half hC.2
    simp only [search, head, List.any_eq_true]
    constructor
    · rintro ⟨D, hd, h⟩
      have hD := (mem_treeCandidates H D half ch rh).mp hd
      have treeD := tree_of_connected H D hD.1.2 hD.1.1 rh half hD.2
      obtain ⟨f⟩ := (TreeTraversal.check_correct _ _ treeC treeD).mp h
      have ext : exterior G C ≃g exterior H D := by simpa only [compl_compl] using complIso f
      exact ExtCliquePresentation.lift G H C D hC.1.2 hD.1.2 hC.1.1 hD.1.1 rg rh
        ⟨((exteriorIso G C).symm.trans ext).trans (exteriorIso H D)⟩
    · rintro ⟨e⟩
      let D := C.map e.toEquiv.toEmbedding
      obtain ⟨f⟩ := transport G H e C
      have conn : (exterior H D)ᶜ.Connected := (complIso f).connected_iff.mp hC.2
      have size : D.card = d := by simpa [D] using hC.1.1
      have clique : H.IsClique D := by
        intro x hx y hy different
        obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp hx
        obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hy
        exact e.map_rel_iff.mpr (hC.1.2 hu hv (fun eq => different (congrArg _ eq)))
      have treeD := tree_of_connected H D clique size rh half conn
      exact ⟨D, (mem_treeCandidates H D half ch rh).mpr ⟨⟨size, clique⟩, conn⟩,
        (TreeTraversal.check_correct _ _ treeC treeD).mpr ⟨complIso f⟩⟩

end Search

end GraphIsoResearch.ExtremalTreeSearch
