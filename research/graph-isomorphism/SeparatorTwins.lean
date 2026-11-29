import SeparatorDefect

namespace GraphIsoResearch.SeparatorTwins

open Finset SeparatorDefect

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

def row (u : V) := insert u (G.neighborFinset u)

def missing (A : Finset V) (u : V) := A.filter fun v => u ≠ v ∧ ¬ G.Adj u v

def exceptional (A : Finset V) := A.filter fun u => (missing G A u).Nonempty

omit [Fintype V] in
theorem exceptional_le (A : Finset V) : (exceptional G A).card ≤ holes G A := by
  unfold exceptional holes
  rw [Finset.card_filter]
  apply Finset.sum_le_sum
  intro u _
  rw [Finset.sum_boole]
  change (if (missing G A u).Nonempty then 1 else 0) ≤ (missing G A u).card
  split_ifs with h
  · exact Finset.card_pos.mpr h
  · omega

private theorem regular_row (A B S : Finset V) (cover : A ∪ B ∪ S = univ)
    (noCross : ∀ u ∈ A, ∀ v ∈ B, ¬ G.Adj u v) {u : V} (ha : u ∈ A)
    (he : u ∉ exceptional G A) :
    row G u = A ∪ (S ∩ G.neighborFinset u) := by
  have no : ¬ (missing G A u).Nonempty := fun h => he (Finset.mem_filter.mpr ⟨ha,h⟩)
  ext v
  constructor
  · intro hv
    rcases Finset.mem_insert.mp hv with rfl | adj
    · exact Finset.mem_union_left _ ha
    · have all : v ∈ A ∪ B ∪ S := cover.symm ▸ Finset.mem_univ v
      rcases Finset.mem_union.mp all with h | h
      · rcases Finset.mem_union.mp h with va | vb
        · exact Finset.mem_union_left _ va
        · exact (noCross u ha v vb ((G.mem_neighborFinset _ _).mp adj)).elim
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨h,adj⟩)
  · intro hv
    rcases Finset.mem_union.mp hv with va | vs
    · by_cases vu : u = v
      · subst v; exact Finset.mem_insert_self _ _
      · by_contra fail
        apply no
        refine ⟨v,Finset.mem_filter.mpr ⟨va,vu,?_⟩⟩
        exact fun adj => fail (Finset.mem_insert_of_mem ((G.mem_neighborFinset _ _).mpr adj))
    · exact Finset.mem_insert_of_mem (Finset.mem_inter.mp vs).2

private theorem side_rows (A B S : Finset V) (cover : A ∪ B ∪ S = univ)
    (noCross : ∀ u ∈ A, ∀ v ∈ B, ¬ G.Adj u v) :
    (A.image (row G)).card ≤ holes G A + 2^S.card := by
  let bad := (exceptional G A).image (row G)
  let good := S.powerset.image (fun t => A ∪ t)
  have sub : A.image (row G) ⊆ bad ∪ good := by
    intro x hx
    obtain ⟨u,ha,rfl⟩ := Finset.mem_image.mp hx
    by_cases ex : u ∈ exceptional G A
    · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ ex)
    · apply Finset.mem_union_right
      exact Finset.mem_image.mpr ⟨S ∩ G.neighborFinset u,
        Finset.mem_powerset.mpr Finset.inter_subset_left,(regular_row G A B S cover noCross ha ex).symm⟩
  have hb : bad.card ≤ holes G A := Finset.card_image_le.trans (exceptional_le G A)
  have hg : good.card ≤ 2^S.card := by simpa [good] using
    (Finset.card_image_le (f := fun t => A ∪ t) (s := S.powerset))
  exact (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add hb hg))

/-- A separator of size s bounds the number of true-twin classes by
s squared plus twice the number of subsets of the separator. -/
theorem count (A B S : Finset V) (ab : Disjoint A B) (as' : Disjoint A S)
    (bs : Disjoint B S) (cover : A ∪ B ∪ S = univ) (a : A.Nonempty) (b : B.Nonempty)
    (noCross : ∀ u ∈ A, ∀ v ∈ B, ¬ G.Adj u v) {d : ℕ}
    (reg : ∀ v, G.degree v = d) (order : Fintype.card V = 2*(d+1)) :
    (univ.image (row G)).card ≤ S.card^2 + 2*2^S.card := by
  have defect := defect_bound G A B S ab as' bs cover a b noCross reg order
  have left := side_rows G A B S cover noCross
  have right := side_rows G B A S (by simpa only [Finset.union_comm B A] using cover)
    (fun u hu v hv adj => noCross v hv u hu adj.symm)
  have sep := Finset.card_image_le (s := S) (f := row G)
  rw [← cover,Finset.image_union,Finset.image_union]
  have h := Finset.card_union_le (A.image (row G)) (B.image (row G))
  have j := Finset.card_union_le (A.image (row G) ∪ B.image (row G)) (S.image (row G))
  omega

end GraphIsoResearch.SeparatorTwins
