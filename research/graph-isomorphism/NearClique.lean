import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Tactic

namespace GraphIsoResearch.NearClique

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Every member of a clique sees all other clique members. -/
theorem internal_subset (C : Finset V) (clique : G.IsClique C) {x : V} (hx : x ∈ C) :
    C.erase x ⊆ G.neighborFinset x := by
  intro y hy
  have h := Finset.mem_erase.mp hy
  exact (G.mem_neighborFinset _ _).mpr (clique hx h.2 h.1.symm)

/-- A clique vertex whose degree equals the clique size has exactly one
neighbor outside the clique. -/
theorem unique_external (C : Finset V) (clique : G.IsClique C) {x : V} (hx : x ∈ C)
    (degree : G.degree x = C.card) : ∃! y, y ∉ C ∧ G.Adj x y := by
  have sub := internal_subset G C clique hx
  let extra := G.neighborFinset x \ C.erase x
  have he : extra.card = 1 := by
    have h := Finset.card_sdiff_add_card_eq_card sub
    rw [G.card_neighborFinset_eq_degree, degree] at h
    have he := Finset.card_erase_add_one hx
    dsimp [extra]
    omega
  obtain ⟨y, hy⟩ := Finset.card_eq_one.mp he
  have char (z : V) : z ∈ extra ↔ z ∉ C ∧ G.Adj x z := by
    simp only [extra, Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, Finset.mem_erase]
    constructor
    · rintro ⟨hadj,h⟩
      refine ⟨?_, hadj⟩
      intro hz
      apply h
      exact ⟨hadj.ne.symm, hz⟩
    · rintro ⟨hn,ha⟩
      exact ⟨ha, fun h => hn h.2⟩
  refine ⟨y, ?_, ?_⟩
  · apply (char y).mp
    rw [hy]; simp
  · intro z hz
    have hz' := (char z).mpr hz
    rw [hy, Finset.mem_singleton] at hz'
    exact hz'

/-- A proper nonempty clique in a connected regular graph has size at most
its common degree. -/
theorem card_le_degree_of_proper (C : Finset V) (clique : G.IsClique C)
    (nonempty : C.Nonempty) (proper : C ≠ Finset.univ) (connected : G.Connected)
    {d : ℕ} (regular : ∀ v, G.degree v = d) : C.card ≤ d := by
  obtain ⟨u, hu⟩ := nonempty
  have hout : ∃ v, v ∉ C := by
    by_contra h
    apply proper
    apply Finset.eq_univ_of_forall
    intro v
    by_contra hn
    exact h ⟨v, hn⟩
  obtain ⟨v, hv⟩ := hout
  have crossing : ∃ x ∈ C, ∃ y, y ∉ C ∧ G.Adj x y := by
    by_contra hn
    have closed : ∀ x y, x ∈ C → G.Adj x y → y ∈ C := by
      intro x y hx he
      by_contra hy
      exact hn ⟨x,hx,y,hy,he⟩
    have hwalk : ∀ {a b}, G.Walk a b → a ∈ C → b ∈ C := by
      intro a b p
      induction p with
      | nil => exact id
      | cons h p ih => exact fun ha => ih (closed _ _ ha h)
    obtain ⟨p⟩ := connected u v
    exact hv (hwalk p hu)
  obtain ⟨x,hx,y,hy,hxy⟩ := crossing
  have sub : insert y (C.erase x) ⊆ G.neighborFinset x := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact (G.mem_neighborFinset _ _).mpr hxy
    · exact internal_subset G C clique hx hz
  have hc := Finset.card_le_card sub
  have hyn : y ∉ C.erase x := by simp [hy]
  rw [Finset.card_insert_of_notMem hyn, Finset.card_erase_add_one hx,
    G.card_neighborFinset_eq_degree, regular] at hc
  exact hc

/-- In a connected half-order regular graph, every clique has at most the
common degree, i.e. one fewer than half the order. -/
theorem half_regular_clique_bound (C : Finset V) (clique : G.IsClique C)
    (connected : G.Connected) {d : ℕ} (regular : ∀ v, G.degree v = d)
    (half : 2 * (d + 1) = Fintype.card V) : C.card ≤ d := by
  by_cases hn : C.Nonempty
  · obtain ⟨x,hx⟩ := hn
    have hcard := Finset.card_le_card (internal_subset G C clique hx)
    rw [G.card_neighborFinset_eq_degree, regular] at hcard
    have he := Finset.card_erase_add_one hx
    have hcard2 : C.card ≤ d + 1 := by omega
    have proper : C ≠ Finset.univ := by
      intro hc
      have hcCard : C.card = Fintype.card V := by rw [hc, Finset.card_univ]
      omega
    exact card_le_degree_of_proper G C clique ⟨x,hx⟩ proper connected regular
  · have : C = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
    simp [this]

/-- For an outside vertex, the number of nonneighbors among the other
outside vertices is one plus the number of its neighbors in the clique. -/
theorem outside_nonneighbor_count (C : Finset V) {y : V} (hy : y ∉ C)
    {d : ℕ} (degree : G.degree y = d) (cliqueSize : C.card = d)
    (half : Fintype.card V = 2 * (d + 1)) :
    (((Finset.univ \ C).erase y).filter (fun z => ¬ G.Adj y z)).card =
      (C.filter (G.Adj y)).card + 1 := by
  classical
  let outside : Finset V := (Finset.univ \ C).erase y
  let insideEdges : Finset V := C.filter (G.Adj y)
  let outsideEdges : Finset V := outside.filter (G.Adj y)
  have outsideCard : outside.card = d + 1 := by
    dsimp [outside]
    have hyout : y ∈ (Finset.univ \ C) := by simp [hy]
    have herase := Finset.card_erase_add_one hyout
    have hc := Finset.card_sdiff_add_card_eq_card (s := C) (t := Finset.univ) (Finset.subset_univ C)
    simp only [Finset.card_univ, cliqueSize, half] at hc
    omega
  have hsubset : insideEdges ⊆ G.neighborFinset y := by
    intro z hz
    exact (G.mem_neighborFinset y z).mpr (Finset.mem_filter.mp hz).2
  have hsplit := Finset.card_sdiff_add_card_eq_card hsubset
  have hdiff : G.neighborFinset y \ insideEdges = outsideEdges := by
    ext z
    simp only [Finset.mem_sdiff, G.mem_neighborFinset, insideEdges, Finset.mem_filter,
      outsideEdges, outside, Finset.mem_erase, Finset.mem_sdiff, Finset.mem_univ, true_and]
    have hne : G.Adj y z → z ≠ y := fun h => h.ne.symm
    tauto
  rw [hdiff, G.card_neighborFinset_eq_degree, degree] at hsplit
  have hfilter := Finset.card_filter_add_card_filter_not (s := outside) (G.Adj y)
  change outsideEdges.card + _ = outside.card at hfilter
  rw [outsideCard] at hfilter
  change (outside.filter (fun z => ¬ G.Adj y z)).card = insideEdges.card + 1
  omega

/-- Each clique vertex has one outside edge, so outside attachment counts
sum to the size of the clique. -/
theorem total_attachments (C : Finset V) (clique : G.IsClique C)
    (degree : ∀ x ∈ C, G.degree x = C.card) :
    ∑ y ∈ (Finset.univ \ C), (C.filter (G.Adj y)).card = C.card := by
  classical
  have one (x : V) (hx : x ∈ C) :
      ((Finset.univ \ C).filter (G.Adj x)).card = 1 := by
    obtain ⟨y,hy,unique⟩ := unique_external G C clique hx (degree x hx)
    apply Finset.card_eq_one.mpr
    refine ⟨y, ?_⟩
    ext z
    simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hz
      exact unique z hz
    · rintro rfl
      exact hy
  calc
    _ = ∑ y ∈ (Finset.univ \ C), ∑ x ∈ C, if G.Adj y x then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro y hy
      rw [Finset.card_filter]
    _ = ∑ x ∈ C, ∑ y ∈ (Finset.univ \ C), if G.Adj x y then 1 else 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x hx
      apply Finset.sum_congr rfl
      intro y hy
      by_cases h : G.Adj x y
      · simp [h, h.symm]
      · have hn : ¬ G.Adj y x := fun e => h e.symm
        simp [h, hn]
    _ = ∑ x ∈ C, 1 := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [← Finset.card_filter]
      exact one x hx
    _ = _ := by simp

/-- The outside complement has total degree twice one less than its order. -/
theorem outside_nonneighbor_degree_sum (C : Finset V) (clique : G.IsClique C)
    {d : ℕ} (regular : ∀ v, G.degree v = d) (cliqueSize : C.card = d)
    (half : Fintype.card V = 2 * (d + 1)) :
    (∑ y ∈ (Finset.univ \ C),
      (((Finset.univ \ C).erase y).filter (fun z => ¬ G.Adj y z)).card) = 2 * (d + 1) := by
  classical
  have hc := Finset.card_sdiff_add_card_eq_card (s := C) (t := Finset.univ) (Finset.subset_univ C)
  simp only [Finset.card_univ, half, cliqueSize] at hc
  have hout : (Finset.univ \ C).card = d + 2 := by omega
  calc
    _ = ∑ y ∈ (Finset.univ \ C), ((C.filter (G.Adj y)).card + 1) := by
      apply Finset.sum_congr rfl
      intro y hy
      have hnot : y ∉ C := (Finset.mem_sdiff.mp hy).2
      exact outside_nonneighbor_count G C hnot (regular y) cliqueSize half
    _ = (∑ y ∈ (Finset.univ \ C), (C.filter (G.Adj y)).card) +
        (Finset.univ \ C).card := by simp [Finset.sum_add_distrib]
    _ = _ := by
      rw [total_attachments G C clique (by intros; rw [regular, cliqueSize]), cliqueSize, hout]
      omega

end GraphIsoResearch.NearClique
