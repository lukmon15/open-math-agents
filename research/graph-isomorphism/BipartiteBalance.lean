import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Tactic

namespace GraphIsoResearch.BipartiteBalance

/-- A finite biregular relation of the same positive degree has equally
many vertices on its two sides. -/
theorem equal_sides {L R : Type*} [Fintype L] [Fintype R]
    (E : L → R → Prop) [DecidableRel E] (d : ℕ) (hd : 0 < d)
    (left : ∀ x, (Finset.univ.filter (E x)).card = d)
    (right : ∀ y, (Finset.univ.filter (fun x => E x y)).card = d) :
    Fintype.card L = Fintype.card R := by
  classical
  have count : Fintype.card L * d = Fintype.card R * d := by
    calc
      _ = ∑ x : L, (Finset.univ.filter (E x)).card := by simp [left]
      _ = ∑ x : L, ∑ y : R, if E x y then 1 else 0 := by
        apply Finset.sum_congr rfl
        intro x hx
        simp
      _ = ∑ y : R, ∑ x : L, if E x y then 1 else 0 := Finset.sum_comm
      _ = ∑ y : R, (Finset.univ.filter (fun x => E x y)).card := by
        apply Finset.sum_congr rfl
        intro y hy
        simp
      _ = _ := by simp [right]
  exact Nat.eq_of_mul_eq_mul_right hd count

/-- The half-order degree condition then forces both sides to have d+1 vertices. -/
theorem side_size {L R : Type*} [Fintype L] [Fintype R]
    (E : L → R → Prop) [DecidableRel E] (d : ℕ) (hd : 0 < d)
    (left : ∀ x, (Finset.univ.filter (E x)).card = d)
    (right : ∀ y, (Finset.univ.filter (fun x => E x y)).card = d)
    (half : 2 * (d + 1) = Fintype.card L + Fintype.card R) :
    Fintype.card L = d + 1 ∧ Fintype.card R = d + 1 := by
  have eq := equal_sides E d hd left right
  omega

section SumGraph
variable {L R : Type*} [Fintype L] [Fintype R]
variable (G : SimpleGraph (L ⊕ R)) [DecidableRel G.Adj]
variable (noLeft : ∀ x y : L, ¬ G.Adj (.inl x) (.inl y))
variable (noRight : ∀ x y : R, ¬ G.Adj (.inr x) (.inr y))

include noLeft in
theorem left_degree (x : L) :
    (Finset.univ.filter (fun y : R => G.Adj (.inl x) (.inr y))).card = G.degree (.inl x) := by
  classical
  rw [← G.card_neighborFinset_eq_degree]
  apply Finset.card_bij (fun y _ => Sum.inr y)
  · intro y hy
    simpa using hy
  · intro a ha b hb hab
    exact Sum.inr.inj hab
  · intro z hz
    cases z with
    | inl a =>
      have h : G.Adj (.inl x) (.inl a) := by simpa using hz
      exact (noLeft x a h).elim
    | inr b =>
      refine ⟨b, ?_, rfl⟩
      simpa using hz

include noRight in
theorem right_degree (y : R) :
    (Finset.univ.filter (fun x : L => G.Adj (.inl x) (.inr y))).card = G.degree (.inr y) := by
  classical
  rw [← G.card_neighborFinset_eq_degree]
  apply Finset.card_bij (fun x _ => Sum.inl x)
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    simpa [SimpleGraph.adj_comm] using hx
  · intro a ha b hb hab
    exact Sum.inl.inj hab
  · intro z hz
    cases z with
    | inl a =>
      refine ⟨a, ?_, rfl⟩
      simpa [SimpleGraph.adj_comm] using hz
    | inr b =>
      have h : G.Adj (.inr y) (.inr b) := by simpa using hz
      exact (noRight y b h).elim

include noLeft noRight in
/-- A positive-degree regular half-order bipartite graph has equally sized
sides, each of size one more than the degree. -/
theorem sum_side_size (l : L) (positive : 0 < G.degree (.inl l))
    (regular : ∀ x, 2 * (G.degree x + 1) = Fintype.card (L ⊕ R)) :
    Fintype.card L = G.degree (.inl l) + 1 ∧ Fintype.card R = G.degree (.inl l) + 1 := by
  let d := G.degree (.inl l)
  have deg (x : L ⊕ R) : G.degree x = d := by
    have h := regular x
    have h' := regular (.inl l)
    dsimp [d]
    omega
  apply side_size (fun x y => G.Adj (.inl x) (.inr y)) d positive
  · intro x
    rw [left_degree G noLeft, deg]
  · intro y
    rw [right_degree G noRight, deg]
  · simpa [Fintype.card_sum] using regular (.inl l)

include noLeft noRight in
/-- Each vertex misses exactly one vertex in the opposite part. -/
theorem unique_nonneighbors (l : L) (positive : 0 < G.degree (.inl l))
    (regular : ∀ x, 2 * (G.degree x + 1) = Fintype.card (L ⊕ R)) :
    (∀ x : L, ∃! y : R, ¬ G.Adj (.inl x) (.inr y)) ∧
    (∀ y : R, ∃! x : L, ¬ G.Adj (.inl x) (.inr y)) := by
  classical
  obtain ⟨hl, hr⟩ := sum_side_size G noLeft noRight l positive regular
  have deg (x : L ⊕ R) : G.degree x = G.degree (.inl l) := by
    have h := regular x
    have h' := regular (.inl l)
    omega
  constructor
  · intro x
    let s : Finset R := Finset.univ.filter (fun y => ¬ G.Adj (.inl x) (.inr y))
    have hs : s.card = 1 := by
      dsimp [s]
      have c := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun y : R => G.Adj (.inl x) (.inr y))
      rw [left_degree G noLeft, deg, Finset.card_univ, hr] at c
      omega
    obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hs
    refine ⟨y, ?_, ?_⟩
    · have : y ∈ s := by rw [hy]; simp
      simpa [s] using this
    · intro z hz
      have : z ∈ s := by simpa [s] using hz
      rw [hy, Finset.mem_singleton] at this
      exact this
  · intro y
    let s : Finset L := Finset.univ.filter (fun x => ¬ G.Adj (.inl x) (.inr y))
    have hs : s.card = 1 := by
      dsimp [s]
      have c := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun x : L => G.Adj (.inl x) (.inr y))
      rw [right_degree G noRight, deg, Finset.card_univ, hl] at c
      omega
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hs
    refine ⟨x, ?_, ?_⟩
    · have : x ∈ s := by rw [hx]; simp
      simpa [s] using this
    · intro z hz
      have : z ∈ s := by simpa [s] using hz
      rw [hx, Finset.mem_singleton] at this
      exact this

end SumGraph
end GraphIsoResearch.BipartiteBalance
