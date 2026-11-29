import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Tactic

namespace GraphIsoResearch.CutVertexStructure

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- A nontrivial vertex partition of a connected graph has a crossing edge. -/
theorem crossing (S : Finset V) (nonempty : S.Nonempty) (proper : S ≠ Finset.univ)
    (connected : G.Connected) : ∃ x ∈ S, ∃ y, y ∉ S ∧ G.Adj x y := by
  obtain ⟨u,hu⟩ := nonempty
  have hout : ∃ v, v ∉ S := by
    by_contra h
    apply proper
    apply Finset.eq_univ_of_forall
    intro v
    by_contra hn
    exact h ⟨v,hn⟩
  obtain ⟨v,hv⟩ := hout
  by_contra hn
  have closed : ∀ x y, x ∈ S → G.Adj x y → y ∈ S := by
    intro x y hx he
    by_contra hy
    exact hn ⟨x,hx,y,hy,he⟩
  have hwalk : ∀ {x y}, G.Walk x y → x ∈ S → y ∈ S := by
    intro x y p
    induction p with
    | nil => exact id
    | cons h p ih => exact fun hx => ih (closed _ _ hx h)
  obtain ⟨p⟩ := connected u v
  exact hv (hwalk p hu)

/-- In a regular graph, a nonempty side separated from another side by v
has at least d+1 vertices if v has a neighbor on the other side. -/
theorem side_large (v : V) (A B : Finset V) {d : ℕ}
    (regular : ∀ x, G.degree x = d) (ha : A.Nonempty)
    (vA : v ∉ A) (disj : Disjoint A B)
    (cover : ∀ x, x = v ∨ x ∈ A ∨ x ∈ B)
    (nocross : ∀ x ∈ A, ∀ y ∈ B, ¬ G.Adj x y)
    (b : V) (hb : b ∈ B) (vb : G.Adj v b) : d+1 ≤ A.card := by
  obtain ⟨x,hx⟩ := ha
  have nsubset : G.neighborFinset x ⊆ insert v (A.erase x) := by
    intro y hy
    have hxy := (G.mem_neighborFinset x y).mp hy
    rcases cover y with rfl | hA | hB
    · simp
    · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hxy.ne.symm,hA⟩)
    · exact (nocross x hx y hB hxy).elim
  have hbound := Finset.card_le_card nsubset
  have hn : v ∉ A.erase x := by simp [vA]
  rw [Finset.card_insert_of_notMem hn, G.card_neighborFinset_eq_degree, regular] at hbound
  have herase := Finset.card_erase_add_one hx
  have hA : d ≤ A.card := by omega
  by_contra notlarge
  have sizeA : A.card = d := by omega
  have all : ∀ z ∈ A, G.Adj v z := by
    intro z hz
    by_contra hnz
    have sub : G.neighborFinset z ⊆ A.erase z := by
      intro y hy
      have hzy := (G.mem_neighborFinset z y).mp hy
      rcases cover y with rfl | hyA | hyB
      · exact (hnz hzy.symm).elim
      · exact Finset.mem_erase.mpr ⟨hzy.ne.symm,hyA⟩
      · exact (nocross z hz y hyB hzy).elim
    have hcard := Finset.card_le_card sub
    rw [G.card_neighborFinset_eq_degree, regular] at hcard
    have hdel := Finset.card_erase_add_one hz
    omega
  have hba : b ∉ A := fun h => (Finset.disjoint_left.mp disj) h hb
  have sub : insert b A ⊆ G.neighborFinset v := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact (G.mem_neighborFinset v _).mpr vb
    · exact (G.mem_neighborFinset v z).mpr (all z hz)
  have hcard := Finset.card_le_card sub
  rw [Finset.card_insert_of_notMem hba, G.card_neighborFinset_eq_degree, regular, sizeA] at hcard
  omega

/-- If the graph is connected, the separator has a neighbor on each side. -/
theorem separator_neighbor (v : V) (A B : Finset V)
    (hb : B.Nonempty) (vB : v ∉ B) (disj : Disjoint A B)
    (cover : ∀ x, x = v ∨ x ∈ A ∨ x ∈ B)
    (nocross : ∀ x ∈ A, ∀ y ∈ B, ¬ G.Adj x y)
    (connected : G.Connected) : ∃ b ∈ B, G.Adj v b := by
  obtain ⟨b,hb⟩ := hb
  have proper : insert v A ≠ Finset.univ := by
    intro he
    have hbnot : b ∉ insert v A := by
      simp only [Finset.mem_insert, not_or]
      exact ⟨fun h => vB (h ▸ hb), fun h => (Finset.disjoint_left.mp disj) h hb⟩
    apply hbnot
    rw [he]
    exact Finset.mem_univ _
  obtain ⟨x,hx,y,hy,hxy⟩ := crossing G (insert v A) (by simp) proper connected
  have hyv : y ≠ v := fun h => hy (by simp [h])
  have hyA : y ∉ A := fun h => hy (Finset.mem_insert_of_mem h)
  have hyB : y ∈ B := by
    rcases cover y with h | h | h
    · exact (hyv h).elim
    · exact (hyA h).elim
    · exact h
  rcases Finset.mem_insert.mp hx with h | hx
  · subst x
    exact ⟨y,hyB,hxy⟩
  · exact (nocross x hx y hyB hxy).elim

/-- A connected d-regular graph of order 2d+2 admits no decomposition into
two nonempty sides separated by a single vertex. -/
theorem no_cut_partition (v : V) (A B : Finset V) {d : ℕ}
    (regular : ∀ x, G.degree x = d) (order : Fintype.card V = 2*(d+1))
    (ha : A.Nonempty) (hb : B.Nonempty) (vA : v ∉ A) (vB : v ∉ B)
    (disj : Disjoint A B) (cover : ∀ x, x = v ∨ x ∈ A ∨ x ∈ B)
    (nocross : ∀ x ∈ A, ∀ y ∈ B, ¬ G.Adj x y)
    (connected : G.Connected) : False := by
  obtain ⟨b,hb',vb⟩ := separator_neighbor G v A B hb vB disj cover nocross connected
  have cover' (x : V) : x = v ∨ x ∈ B ∨ x ∈ A := by
    rcases cover x with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)
  have reverseCross : ∀ x ∈ B, ∀ y ∈ A, ¬ G.Adj x y := by
    intro x hx y hy h
    exact nocross y hy x hx h.symm
  obtain ⟨a,ha',va⟩ := separator_neighbor G v B A ha vA disj.symm cover' reverseCross connected
  have sizeA := side_large G v A B regular ha vA disj cover nocross b hb' vb
  have sizeB := side_large G v B A regular hb vB disj.symm cover' reverseCross a ha' va
  have all : insert v (A ∪ B) = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro x
    rcases cover x with h | h | h
    · subst x; simp
    · simp [h]
    · simp [h]
  have hvnot : v ∉ A ∪ B := by simp [vA,vB]
  have count := congrArg Finset.card all
  rw [Finset.card_insert_of_notMem hvnot, Finset.card_union_of_disjoint disj,
    Finset.card_univ, order] at count
  omega

/-- Removing any vertex leaves a connected induced graph. -/
theorem delete_connected (v : V) {d : ℕ}
    (regular : ∀ x, G.degree x = d) (order : Fintype.card V = 2*(d+1))
    (connected : G.Connected) : (G.induce ({v}ᶜ : Set V)).Connected := by
  classical
  let D := G.induce ({v}ᶜ : Set V)
  have other : ∃ x : V, x ≠ v := Fintype.exists_ne_of_one_lt_card (by omega) v
  obtain ⟨w,hw⟩ := other
  have nonempty : Nonempty {x // x ∈ ({v}ᶜ : Set V)} := ⟨⟨w, by simpa using hw⟩⟩
  let : Nonempty {x // x ∈ ({v}ᶜ : Set V)} := nonempty
  refine ⟨?_⟩
  intro x y
  by_contra hn
  let A : Finset V := Finset.univ.filter (fun z => ∃ h : z ≠ v, D.Reachable x ⟨z, by simpa using h⟩)
  let B : Finset V := Finset.univ.filter (fun z => z ≠ v ∧ z ∉ A)
  have xA : x.val ∈ A := by
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨by simpa only [Set.mem_compl_iff, Set.mem_singleton_iff] using x.property, ?_⟩
    exact SimpleGraph.Reachable.refl x
  have yB : y.val ∈ B := by
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨by simpa only [Set.mem_compl_iff, Set.mem_singleton_iff] using y.property, ?_⟩
    intro hy
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hy
    obtain ⟨h,hr⟩ := hy
    exact hn hr
  have vA : v ∉ A := by simp [A]
  have vB : v ∉ B := by simp [B]
  have disj : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    exact (Finset.mem_filter.mp hz').2.2 hz
  have cover (z : V) : z = v ∨ z ∈ A ∨ z ∈ B := by
    by_cases hz : z = v
    · exact Or.inl hz
    · by_cases ha : z ∈ A
      · exact Or.inr (Or.inl ha)
      · exact Or.inr (Or.inr (by simp [B,hz,ha]))
  have nocross : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b := by
    intro a ha b hb hab
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at ha
    obtain ⟨hav, hreach⟩ := ha
    have hbv : b ≠ v := (Finset.mem_filter.mp hb).2.1
    have hr : D.Reachable (⟨a,by simpa using hav⟩) (⟨b,by simpa using hbv⟩) :=
      SimpleGraph.Adj.reachable hab
    have binA : b ∈ A := by
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hbv, hreach.trans hr⟩
    exact (Finset.mem_filter.mp hb).2.2 binA
  exact no_cut_partition G v A B regular order ⟨x.val,xA⟩ ⟨y.val,yB⟩ vA vB disj cover nocross connected

end GraphIsoResearch.CutVertexStructure
