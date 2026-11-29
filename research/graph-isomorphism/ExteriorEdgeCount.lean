import NearClique
import ExtCliquePresentation
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic

namespace GraphIsoResearch.ExteriorEdgeCount
open ExtCliquePresentation

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Complementary exterior degree is the number of distinct exterior
nonneighbors in the original graph. -/
theorem degree_eq (C : Finset V) (y : Outside C) :
    ((outside G C)ᶜ).degree y =
      (((Finset.univ \ C).erase y.val).filter (fun z => ¬ G.Adj y.val z)).card := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  apply Finset.card_bij (fun z _ => z.val)
  · intro z hz
    have h : (outside G C)ᶜ.Adj y z := ((outside G C)ᶜ.mem_neighborFinset y z).mp hz
    rw [SimpleGraph.compl_adj] at h
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_sdiff, Finset.mem_univ, true_and]
    exact ⟨⟨fun eq => h.1 (Subtype.ext eq.symm), z.property⟩, h.2⟩
  · intro a ha b hb hab
    exact Subtype.ext hab
  · intro z hz
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_sdiff, Finset.mem_univ, true_and] at hz
    refine ⟨⟨z,hz.1.2⟩, ?_, rfl⟩
    apply ((outside G C)ᶜ.mem_neighborFinset y _).mpr
    rw [SimpleGraph.compl_adj]
    exact ⟨fun eq => hz.1.1 (congrArg Subtype.val eq).symm, hz.2⟩

/-- The exterior complement has exactly one fewer edge than vertices. -/
theorem edge_count (C : Finset V) (clique : G.IsClique C) {d : ℕ}
    (regular : ∀ v, G.degree v = d) (cliqueSize : C.card = d)
    (half : Fintype.card V = 2 * (d + 1)) :
    ((outside G C)ᶜ).edgeFinset.card + 1 = Fintype.card (Outside C) := by
  classical
  have hsum : (∑ y : Outside C, ((outside G C)ᶜ).degree y) =
      ∑ y ∈ (Finset.univ \ C),
        (((Finset.univ \ C).erase y).filter (fun z => ¬ G.Adj y z)).card := by
    apply Finset.sum_bij (fun y _ => y.val)
    · intro y hy
      simp [y.property]
    · intro a ha b hb eq
      exact Subtype.ext eq
    · intro y hy
      have hn : y ∉ C := (Finset.mem_sdiff.mp hy).2
      exact ⟨⟨y,hn⟩, Finset.mem_univ _, rfl⟩
    · intro y hy
      exact degree_eq G C y
  have hdegrees := NearClique.outside_nonneighbor_degree_sum G C clique regular cliqueSize half
  have hhand := ((outside G C)ᶜ).sum_degrees_eq_twice_card_edges
  have hsize : Fintype.card (Outside C) = d + 2 := by
    rw [Fintype.card_subtype_compl]
    change Fintype.card V - Fintype.card {v : V // v ∈ C} = _
    rw [Fintype.card_coe, half, cliqueSize]
    omega
  rw [hsum, hdegrees] at hhand
  omega

end GraphIsoResearch.ExteriorEdgeCount
