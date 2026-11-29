import CompleteLift

/-! Complementary half-neighborhood pairs and the residual isomorphism problem. -/

namespace GraphIsoResearch.LiftAntipodes

open LiftOverlap LiftCancellation CompleteLift

section Closed

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Include the center of a neighborhood. -/
def closedNeighbors (u : V) : Finset V :=
  insert u (G.neighborFinset u)

@[simp] theorem mem_closedNeighbors (u w : V) :
    w ∈ closedNeighbors G u ↔ w = u ∨ G.Adj u w := by
  simp [closedNeighbors]

theorem closed_card (u : V) : (closedNeighbors G u).card = G.degree u + 1 := by
  rw [closedNeighbors, Finset.card_insert_of_notMem (G.notMem_neighborFinset_self u),
    SimpleGraph.card_neighborFinset_eq_degree]

/-- An antipodal pair has complementary closed-neighborhood rows. -/
def Opposite (u v : V) : Prop :=
  ∀ w, w ∈ closedNeighbors G u ↔ w ∉ closedNeighbors G v

theorem opposite_iff_disjoint (half : ∀ u, 2 * (G.degree u + 1) = Fintype.card V)
    (u v : V) : Opposite G u v ↔ Disjoint (closedNeighbors G u) (closedNeighbors G v) := by
  constructor
  · intro opposite
    exact Finset.disjoint_left.mpr (fun w hw => (opposite w).mp hw)
  · intro d w
    have cover : closedNeighbors G u ∪ closedNeighbors G v = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [Finset.card_union_of_disjoint d, closed_card, closed_card]
      have hu := half u
      have hv := half v
      omega
    refine ⟨fun hw => (Finset.disjoint_left.mp d) hw, ?_⟩
    intro hn
    have hw : w ∈ closedNeighbors G u ∪ closedNeighbors G v := by rw [cover]; exact Finset.mem_univ _
    exact (Finset.mem_union.mp hw).resolve_right hn

/-- If two vertices are both opposite to a fixed vertex, they are true twins. -/
theorem partners_twins {u v w : V} (a : Opposite G u v) (b : Opposite G u w) :
    closedNeighbors G v = closedNeighbors G w := by
  ext x
  exact not_iff_not.mp ((a x).symm.trans (b x))

private theorem closed_symm (u v : V) : v ∈ closedNeighbors G u ↔ u ∈ closedNeighbors G v := by
  simp only [mem_closedNeighbors]
  exact or_congr eq_comm (G.adj_comm u v)

/-- Once each opposite pair of twin classes is represented, one Boolean bit
determines the entire two-by-two closed-adjacency block. -/
theorem opposite_block {u u' v v' : V} (a : Opposite G u u') (b : Opposite G v v') :
    (v ∈ closedNeighbors G u ↔ v' ∈ closedNeighbors G u') ∧
      (v ∈ closedNeighbors G u ↔ v ∉ closedNeighbors G u') ∧
      (v ∈ closedNeighbors G u ↔ v' ∉ closedNeighbors G u) := by
  classical
  have c : v ∈ closedNeighbors G u ↔ v' ∉ closedNeighbors G u :=
    (closed_symm G u v).trans ((b u).trans (not_congr (closed_symm G v' u)))
  exact ⟨c.trans ((not_congr (a v')).trans not_not), a v, c⟩

/-- A distance-three pair in the promised degree class has complementary
closed neighborhoods. The statement only needs absence of walks of length at most two. -/
theorem opposite_of_far (half : ∀ u, 2 * (G.degree u + 1) = Fintype.card V)
    {u v : V} (far : ∀ p : G.Walk u v, 2 < p.length) :
    Opposite G u v := by
  apply (opposite_iff_disjoint G half u v).2
  apply Finset.disjoint_left.mpr
  intro w hu hv
  rw [mem_closedNeighbors] at hu hv
  rcases hu with rfl | hu
  · rcases hv with e | hv
    · subst v
      have h := far .nil
      exact (by decide : ¬ 2 < 0) h
    · have h := far hv.symm.toWalk
      exact (by decide : ¬ 2 < 1) h
  · rcases hv with rfl | hv
    · have h := far hu.toWalk
      exact (by decide : ¬ 2 < 1) h
    · have h := far (.cons hu hv.symm.toWalk)
      exact (by decide : ¬ 2 < 2) h

/-- Complementary closed rows also exclude every walk of length at most two. -/
theorem far_of_opposite {u v : V} (opp : Opposite G u v) (p : G.Walk u v) :
    2 < p.length := by
  by_contra h
  have short : p.length = 0 ∨ p.length = 1 ∨ p.length = 2 := by omega
  rcases short with zero | one | two
  · have eq := p.eq_of_length_eq_zero zero
    subst v
    have self : u ∈ closedNeighbors G u := (mem_closedNeighbors G u u).mpr (Or.inl rfl)
    exact (opp u).mp self self
  · have uv := p.adj_of_length_eq_one one
    have huv := (mem_closedNeighbors G u v).mpr (Or.inr uv)
    have hvv := (mem_closedNeighbors G v v).mpr (Or.inl rfl)
    exact (opp v).mp huv hvv
  · have first := p.adj_getVert_succ (i := 0) (by omega)
    have second := p.adj_getVert_succ (i := 1) (by omega)
    change G.Adj (p.getVert 1) (p.getVert 2) at second
    rw [← two, p.getVert_length] at second
    have h₁ : p.getVert 1 ∈ closedNeighbors G u := (mem_closedNeighbors _ _ _).mpr
      (Or.inr (by simpa only [SimpleGraph.Walk.getVert_zero] using first))
    have h₂ : p.getVert 1 ∈ closedNeighbors G v := (mem_closedNeighbors _ _ _).mpr (Or.inr second.symm)
    exact (opp _).mp h₁ h₂

end Closed

/-- An isolated base vertex sees exactly its own sheet once the center is included. -/
theorem closed_isolated_sheet {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (r : Fin N) (isolated : G.IsIsolated r) (b : Bool) (w : Fin N × Bool) :
    w ∈ closedNeighbors (lift G) (r, b) ↔ w.2 = b := by
  obtain ⟨u, a⟩ := w
  rw [mem_closedNeighbors]
  change (u, a) = (r, b) ∨ (r ≠ u ∧ (b ≠ a ↔ G.Adj r u)) ↔ a = b
  by_cases h : r = u
  · subst u
    simp
  · have h' := isolated u
    have hn : u ≠ r := fun eq => h eq.symm
    cases a <;> cases b <;> simp [h, hn, h']

/-- Inside one sheet, adjacency is the complement of the sign graph. -/
theorem sheetAdj {N : ℕ} (G : SimpleGraph (Fin N)) (u v : Fin N) (a : Bool) :
    (lift G).Adj (u, a) (v, a) ↔ Gᶜ.Adj u v := by
  change (u ≠ v ∧ (a ≠ a ↔ G.Adj u v)) ↔ _
  simp [SimpleGraph.compl_adj]

private theorem mem_own_sheet {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (u v : Fin N) (a : Bool) :
    (v, a) ∈ closedNeighbors (lift G) (u, a) ↔ ¬ G.Adj u v := by
  rw [mem_closedNeighbors]
  change (v, a) = (u, a) ∨ (u ≠ v ∧ (a ≠ a ↔ G.Adj u v)) ↔ _
  by_cases h : u = v
  · subst v
    simp
  · have hn : v ≠ u := fun e => h e.symm
    simp [h, hn]

private theorem mem_other_sheet {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (u v : Fin N) (a b : Bool) (different : b ≠ a) :
    (v, b) ∈ closedNeighbors (lift G) (u, a) ↔ G.Adj u v := by
  rw [mem_closedNeighbors]
  change (v, b) = (u, a) ∨ (u ≠ v ∧ (a ≠ b ↔ G.Adj u v)) ↔ _
  have h : a ≠ b := fun e => different e.symm
  simp only [Prod.mk.injEq, different, and_false, false_or]
  exact ⟨fun hh => hh.2.mp h, fun adj => ⟨adj.ne, ⟨fun _ => adj, fun _ => h⟩⟩⟩

/-- Compressing true twins within a sheet identifies exactly identical open
neighborhood rows of the sign graph. -/
theorem same_sheet_twins_iff {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (u v : Fin N) (a : Bool) :
    closedNeighbors (lift G) (u, a) = closedNeighbors (lift G) (v, a) ↔
      ∀ w, G.Adj u w ↔ G.Adj v w := by
  constructor
  · intro eq w
    have different : (!a) ≠ a := by cases a <;> decide
    have same : (w, !a) ∈ closedNeighbors (lift G) (u, a) ↔
          (w, !a) ∈ closedNeighbors (lift G) (v, a) := by rw [eq]
    rwa [mem_other_sheet G u w a (!a) different, mem_other_sheet G v w a (!a) different] at same
  · intro same
    ext vertex
    obtain ⟨w, b⟩ := vertex
    by_cases eq : b = a
    · subst b
      rw [mem_own_sheet, mem_own_sheet, same]
    · rw [mem_other_sheet G u w a b eq, mem_other_sheet G v w a b eq]
      exact same w

theorem adjacent_sign_separates_twins {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {u v : Fin N} (adj : G.Adj u v) (a : Bool) :
    closedNeighbors (lift G) (u, a) ≠ closedNeighbors (lift G) (v, a) := by
  intro eq
  have same := (same_sheet_twins_iff G u v a).mp eq u
  exact G.irrefl (same.mpr adj.symm)

/-- A fixed padding vertex of the sign graph. -/
def padRoot (n : ℕ) : Fin (4 * (n+1) + 3) :=
  indexEquiv n (.inr ⟨0, by omega⟩)

theorem padRoot_isolated {n : ℕ} (G : SimpleGraph (Fin (n+1))) :
    (signGraph G).IsIsolated (padRoot n) := by
  intro v h
  change (paddedCone G (3*(n+1)+2)).Adj ((indexEquiv n).symm (padRoot n))
    ((indexEquiv n).symm v) at h
  rw [padRoot, Equiv.symm_apply_apply] at h
  cases hp : (indexEquiv n).symm v
  · rw [hp] at h
    simp [paddedCone] at h
  · rw [hp] at h
    exact h

private def sign_fixed {n : ℕ} {G H : SimpleGraph (Fin (n+1))} (f : G ≃g H) :
    signGraph G ≃g signGraph H :=
  (signIso G).trans ((SimpleGraph.Iso.sumCongr (GraphCone.coneIso f)
    (show (⊥ : SimpleGraph (Fin (3*(n+1)+2))) ≃g ⊥ from SimpleGraph.Iso.refl)).trans (signIso H).symm)

private theorem sign_fixed_apply {n : ℕ} {G H : SimpleGraph (Fin (n+1))} (f : G ≃g H) :
    sign_fixed f (padRoot n) = padRoot n := by
  change indexEquiv n
    ((SimpleGraph.Iso.sumCongr (GraphCone.coneIso f)
      (show (⊥ : SimpleGraph (Fin (3*(n+1)+2))) ≃g ⊥ from SimpleGraph.Iso.refl))
      ((indexEquiv n).symm (padRoot n))) = padRoot n
  rw [padRoot, Equiv.symm_apply_apply]
  rfl

open OMA.S_wpc_graph_isomorphism_in_p (FiniteGraph)

/-- The two marked vertices mapped from the isolated base padding. -/
def root (n : ℕ) (b : Bool) : Fin ((4*(n+1)+3)*2) :=
  enumerate n (padRoot n, b)

/-- Supplying the padding root makes one entire sheet visible without searching. -/
theorem marked_query_sheet {n : ℕ} (G : SimpleGraph (Fin n))
    (b : Bool) (w : Fin ((4*(n+1)+3)*2)) :
    (w = root n b ∨ (query (⟨n, G⟩ : FiniteGraph)).graph.Adj (root n b) w) ↔
      ((enumerate n).symm w).2 = b := by
  classical
  have h := closed_isolated_sheet (signGraph (inputCone G)) (padRoot n)
    (padRoot_isolated (inputCone G)) b ((enumerate n).symm w)
  rw [mem_closedNeighbors] at h
  change (w = root n b ∨ (lift (signGraph (inputCone G))).Adj
    ((enumerate n).symm (root n b)) ((enumerate n).symm w)) ↔ _
  have eq : (enumerate n).symm (root n b) = (padRoot n, b) :=
    (enumerate n).symm_apply_apply _
  have hEq : w = root n b ↔ (enumerate n).symm w = (padRoot n, b) := by
    rw [← eq, (enumerate n).symm.injective.eq_iff]
  rw [eq]
  exact (or_congr hEq Iff.rfl).trans h

/-- Even after supplying the ordered complementary pair, the query images
still encode arbitrary graph isomorphism. -/
theorem marked_queries_iso_iff {n : ℕ} (G H : SimpleGraph (Fin n)) :
    (∃ f : (query (⟨n, G⟩ : FiniteGraph)).graph ≃g (query (⟨n, H⟩ : FiniteGraph)).graph,
      ∀ b, f (root n b) = root n b) ↔ Nonempty (G ≃g H) := by
  constructor
  · rintro ⟨f, _⟩
    let a : (query (⟨n, G⟩ : FiniteGraph)).graph ≃g embed G := SimpleGraph.Iso.comap _ _
    let b : (query (⟨n, H⟩ : FiniteGraph)).graph ≃g embed H := SimpleGraph.Iso.comap _ _
    exact (embed_iso_iff G H).mp ⟨a.symm.trans (f.trans b)⟩
  · rintro ⟨f⟩
    let core : inputCone G ≃g inputCone H :=
      (SimpleGraph.Iso.comap (finSuccEquiv n) (GraphCone.cone G)).trans
        ((GraphCone.coneIso f).trans (SimpleGraph.Iso.comap (finSuccEquiv n) (GraphCone.cone H)).symm)
    let h := liftIso (sign_fixed core)
    let a : (query (⟨n, G⟩ : FiniteGraph)).graph ≃g embed G := SimpleGraph.Iso.comap _ _
    let b : (query (⟨n, H⟩ : FiniteGraph)).graph ≃g embed H := SimpleGraph.Iso.comap _ _
    refine ⟨a.trans (h.trans b.symm), fun bit => ?_⟩
    change enumerate n (h ((enumerate n).symm (root n bit))) = root n bit
    rw [root, Equiv.symm_apply_apply]
    exact congrArg (enumerate n) (Prod.ext (sign_fixed_apply core) rfl)

end GraphIsoResearch.LiftAntipodes
