import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fintype.Perm

/-!
Finite search criteria for graph isomorphism. The search over permutations has
no polynomial-time bound here.
-/

namespace GraphIsomorphismResearch

theorem vertexCount_eq {n m : ℕ} {G : SimpleGraph (Fin n)} {H : SimpleGraph (Fin m)}
    (h : Nonempty (G ≃g H)) : n = m := by
  obtain ⟨f⟩ := h
  simpa using f.card_eq

section

variable {n : ℕ} (G H : SimpleGraph (Fin n)) [DecidableRel G.Adj] [DecidableRel H.Adj]

/-- The number of vertices with the specified degree. -/
def degreeMultiplicity (d : ℕ) : ℕ :=
  (Finset.univ.filter fun u => G.degree u = d).card

theorem iso_degree_eq (f : G ≃g H) (u : Fin n) : G.degree u = H.degree (f u) := by
  rw [← G.card_neighborSet_eq_degree, ← H.card_neighborSet_eq_degree]
  exact Fintype.card_congr (f.mapNeighborSet u)

theorem degreeMultiplicity_eq (f : G ≃g H) (d : ℕ) :
    degreeMultiplicity G d = degreeMultiplicity H d := by
  unfold degreeMultiplicity
  apply Finset.card_bij (fun u _ => f u)
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    rwa [← iso_degree_eq G H f]
  · intro u _ v _ h
    exact f.toEquiv.injective h
  · intro v hv
    refine ⟨f.symm v, ?_, RelIso.apply_symm_apply f v⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    rwa [iso_degree_eq G H f, RelIso.apply_symm_apply f]

/-- Test the degree histogram, then enumerate degree-preserving permutations
and test whether any preserves every adjacency. -/
def permutationSearch : Bool :=
  decide ((∀ d : Fin n, degreeMultiplicity G d = degreeMultiplicity H d) ∧
    ∃ f : Equiv.Perm (Fin n),
      (∀ u, G.degree u = H.degree (f u)) ∧
      ∀ u v, G.Adj u v ↔ H.Adj (f u) (f v))

theorem permutationSearch_correct :
    permutationSearch G H = true ↔ Nonempty (G ≃g H) := by
  rw [permutationSearch, decide_eq_true_eq]
  constructor
  · rintro ⟨_, f, _, hf⟩
    exact ⟨⟨f, fun {u v} => (hf u v).symm⟩⟩
  · rintro ⟨f⟩
    exact ⟨fun d => degreeMultiplicity_eq G H f d, f.toEquiv, iso_degree_eq G H f,
      fun _ _ => f.map_rel_iff.symm⟩

end

/-- Reject unequal vertex counts before applying the same-size search. -/
def graphSearch {n m : ℕ} (G : SimpleGraph (Fin n)) (H : SimpleGraph (Fin m))
    [DecidableRel G.Adj] [DecidableRel H.Adj] : Bool :=
  if h : n = m then by
    subst m
    exact permutationSearch G H
  else false

theorem graphSearch_correct {n m : ℕ} (G : SimpleGraph (Fin n)) (H : SimpleGraph (Fin m))
    [DecidableRel G.Adj] [DecidableRel H.Adj] :
    graphSearch G H = true ↔ Nonempty (G ≃g H) := by
  unfold graphSearch
  split
  · rename_i h
    subst m
    exact permutationSearch_correct G H
  · rename_i h
    exact ⟨fun contra => Bool.noConfusion contra, fun iso => (h (vertexCount_eq iso)).elim⟩

end GraphIsomorphismResearch
