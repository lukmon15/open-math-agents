import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Tactic

namespace GraphIsoResearch.SeparatorDefect

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Ordered adjacency counts between two parts. -/
def links (A B : Finset V) : ℕ := ∑ u ∈ A, ∑ v ∈ B, if G.Adj u v then 1 else 0

/-- Ordered distinct nonedges internal to a part. -/
def holes (A : Finset V) : ℕ :=
  ∑ u ∈ A, ∑ v ∈ A, if u ≠ v ∧ ¬ G.Adj u v then 1 else 0

omit [Fintype V] [DecidableEq V] in
private theorem links_comm (A B : Finset V) : links G A B = links G B A := by
  unfold links
  rw [Finset.sum_comm]
  simp_rw [G.adj_comm]

omit [Fintype V] in
private theorem internal (A : Finset V) : links G A A + holes G A + A.card = A.card^2 := by
  have row (u : V) (hu : u ∈ A) :
      (∑ v ∈ A, if G.Adj u v then 1 else 0) +
        (∑ v ∈ A, if u ≠ v ∧ ¬ G.Adj u v then 1 else 0) + 1 = A.card := by
    have pair (v : V) : (if G.Adj u v then 1 else 0) +
        (if u ≠ v ∧ ¬ G.Adj u v then 1 else 0) + (if u = v then 1 else 0) = 1 := by
      by_cases e : u = v
      · subst v; simp
      · by_cases a : G.Adj u v <;> simp [e,a]
    have h := Finset.sum_congr (s₁ := A) (s₂ := A) rfl (fun v _ => pair v)
    simpa [sum_add_distrib,hu] using h
  have h := Finset.sum_congr rfl row
  simpa [links,holes,sum_add_distrib,pow_two] using h

private theorem partition (A B S T : Finset V) (ab : Disjoint A B) (as' : Disjoint A S)
    (bs : Disjoint B S) (cover : A ∪ B ∪ S = univ) {d : ℕ} (reg : ∀ v, G.degree v = d) :
    links G T A + links G T B + links G T S = T.card*d := by
  have point (u : V) : (∑ v : V, if G.Adj u v then 1 else 0) = d := by
    rw [← reg u, ← G.card_neighborFinset_eq_degree]
    have e : univ.filter (G.Adj u) = G.neighborFinset u := by ext v; simp
    simp [sum_boole,e]
  have h := Finset.sum_congr (s₁ := T) (s₂ := T) rfl (fun u _ => point u)
  rw [← cover] at h
  simp only [Finset.sum_union (Finset.disjoint_union_left.mpr ⟨as',bs⟩), Finset.sum_union ab,
    sum_add_distrib, sum_const, nsmul_eq_mul] at h
  exact h

private theorem size_lower (A B S : Finset V) (as' : Disjoint A S)
    (cover : A ∪ B ∪ S = univ) (a : A.Nonempty)
    (noCross : ∀ u ∈ A, ∀ v ∈ B, ¬ G.Adj u v) {d : ℕ}
    (reg : ∀ v, G.degree v = d) : d+1 ≤ A.card + S.card := by
  obtain ⟨v,hv⟩ := a
  have sub : insert v (G.neighborFinset v) ⊆ A ∪ S := by
    intro u hu
    rcases Finset.mem_insert.mp hu with rfl | adj
    · exact Finset.mem_union_left _ hv
    · have hu : u ∈ A ∪ B ∪ S := cover.symm ▸ Finset.mem_univ u
      rcases Finset.mem_union.mp hu with h | h
      · rcases Finset.mem_union.mp h with h | h
        · exact Finset.mem_union_left _ h
        · exact (noCross v hv u h ((G.mem_neighborFinset _ _).mp adj)).elim
      · exact Finset.mem_union_right _ h
  have q := Finset.card_le_card sub
  simpa [Finset.card_union_of_disjoint as',reg] using q

theorem side_sizes (A B S : Finset V) (ab : Disjoint A B) (as' : Disjoint A S)
    (bs : Disjoint B S) (cover : A ∪ B ∪ S = univ) (a : A.Nonempty) (b : B.Nonempty)
    (noCross : ∀ u ∈ A, ∀ v ∈ B, ¬ G.Adj u v) {d : ℕ}
    (reg : ∀ v, G.degree v = d) (order : Fintype.card V = 2*(d+1)) :
    ∃ x y : ℕ, A.card+x = d+1 ∧ B.card+y = d+1 ∧ S.card = x+y := by
  have left := size_lower G A B S as' cover a noCross reg
  have right := size_lower G B A S bs (by simpa only [Finset.union_comm B A] using cover) b
    (fun u hu v hv adj => noCross v hv u hu adj.symm) reg
  have total := congrArg Finset.card cover
  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨as',bs⟩),
    Finset.card_union_of_disjoint ab,Finset.card_univ,order] at total
  exact ⟨d+1-A.card,d+1-B.card,by omega,by omega,by omega⟩

/-- A separator of a half-regular graph leaves very few missing internal
edges, regardless of the size of the input. Both sides are nonempty. -/
theorem budget (A B S : Finset V) (ab : Disjoint A B) (as' : Disjoint A S)
    (bs : Disjoint B S) (cover : A ∪ B ∪ S = univ)
    (noCross : ∀ u ∈ A, ∀ v ∈ B, ¬ G.Adj u v) {d x y : ℕ}
    (reg : ∀ v, G.degree v = d) (ax : A.card + x = d+1) (by' : B.card + y = d+1)
    (sxy : S.card = x+y) :
    holes G A + holes G B + links G S S + S.card = x^2 + y^2 := by
  have pa := partition G A B S A ab as' bs cover reg
  have pb := partition G A B S B ab as' bs cover reg
  have ps := partition G A B S S ab as' bs cover reg
  have z : links G A B = 0 := by
    simp [links]
    exact fun u hu v hv => noCross u hu v hv
  rw [z] at pa
  rw [links_comm G B A,z] at pb
  rw [links_comm G S A,links_comm G S B] at ps
  have ha := internal G A
  have hb := internal G B
  have ea := congrArg (fun n : ℕ => n*A.card) ax
  have eb := congrArg (fun n : ℕ => n*B.card) by'
  have ex := congrArg (fun n : ℕ => n*x) ax
  have ey := congrArg (fun n : ℕ => n*y) by'
  rw [sxy] at ps ⊢
  nlinarith only [pa,pb,ps,ha,hb,ea,eb,ex,ey]

/-- The total number of ordered defects is bounded solely by the separator
size. At size two there is at most one undirected defect in the three parts. -/
theorem defect_bound (A B S : Finset V) (ab : Disjoint A B) (as' : Disjoint A S)
    (bs : Disjoint B S) (cover : A ∪ B ∪ S = univ) (a : A.Nonempty) (b : B.Nonempty)
    (noCross : ∀ u ∈ A, ∀ v ∈ B, ¬ G.Adj u v) {d : ℕ}
    (reg : ∀ v, G.degree v = d) (order : Fintype.card V = 2*(d+1)) :
    holes G A + holes G B + links G S S + S.card ≤ S.card^2 := by
  obtain ⟨x,y,ax,by',sxy⟩ := side_sizes G A B S ab as' bs cover a b noCross reg order
  rw [budget G A B S ab as' bs cover noCross reg ax by' sxy, sxy]
  nlinarith

end GraphIsoResearch.SeparatorDefect
