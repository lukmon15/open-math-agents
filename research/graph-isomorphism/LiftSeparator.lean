import LiftGeometry
import Mathlib.Logic.Equiv.Bool
import Mathlib.Logic.Equiv.Fin.Basic

/-! Complete lifts with a cross-sheet perfect matching resist small vertex cuts. -/

namespace GraphIsoResearch.LiftSeparator

open LiftOverlap LiftGeometry

variable {N : ℕ}

/-- The graph remaining after deletion of the vertices in `cut`. -/
def remaining (G : SimpleGraph (Fin N)) (cut : Finset (Fin N × Bool)) :=
  (lift G).induce {u | u ∉ cut}

private theorem cross_survives (p : Equiv.Perm (Fin N)) (cut : Finset (Fin N × Bool))
    (small : cut.card < N) :
    ∃ i, (i, false) ∉ cut ∧ (p i, true) ∉ cut := by
  let index (u : Fin N × Bool) := if u.2 then p.symm u.1 else u.1
  have size : (cut.image index).card ≤ cut.card := Finset.card_image_le
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (t := Finset.univ) (show (cut.image index).card < Finset.univ.card by
      simpa only [Finset.card_univ, Fintype.card_fin] using size.trans_lt small)
  refine ⟨i, fun h => hi ?_, fun h => hi ?_⟩
  · exact Finset.mem_image.mpr ⟨(i, false), h, rfl⟩
  · exact Finset.mem_image.mpr ⟨(p i, true), h, p.symm_apply_apply i⟩

private theorem surviving_same_sheet (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] {d : ℕ}
    (bound : ∀ u, G.degree u ≤ d) (cut : Finset (Fin N × Bool))
    (small : cut.card + 2*d + 2 < N) {i j : Fin N} {b : Bool}
    (hi : (i, b) ∉ cut) (hj : (j, b) ∉ cut) :
    (remaining G cut).Reachable ⟨(i, b), hi⟩ ⟨(j, b), hj⟩ := by
  have lower := same_sheet_bound G bound i j b
  have hcard : cut.card < (overlap (lift G) (i, b) (j, b)).card := by omega
  obtain ⟨w, hw, kept⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  obtain ⟨a, b⟩ := (mem_overlap _).mp hw
  have h₁ : (remaining G cut).Adj ⟨(i, _), hi⟩ ⟨w, kept⟩ := a
  have h₂ : (remaining G cut).Adj ⟨(j, _), hj⟩ ⟨w, kept⟩ := b
  exact h₁.reachable.trans h₂.reachable.symm

/-- Small cuts leave both sheets connected to one another. The perfect matching
here is in the sign graph, so it crosses the two sheets of the actual lift. -/
theorem remaining_connected_of_cross_matching (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {d : ℕ} (bound : ∀ u, G.degree u ≤ d) (p : Equiv.Perm (Fin N))
    (cross : ∀ i, G.Adj i (p i)) (cut : Finset (Fin N × Bool))
    (small : cut.card + 2*d + 2 < N) :
    (remaining G cut).Connected := by
  obtain ⟨i, hi, hp⟩ := cross_survives p cut (by omega)
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨⟨(i, false), hi⟩, ?_⟩
  rintro ⟨⟨j, b⟩, hj⟩
  cases b
  · exact surviving_same_sheet G bound cut small hi hj
  · have edge : (remaining G cut).Adj ⟨(i, false), hi⟩ ⟨(p i, true), hp⟩ :=
      ⟨(cross i).ne, by simp [cross i]⟩
    exact edge.reachable.trans (surviving_same_sheet G bound cut small hp hj)

private def pairing (k : ℕ) : Fin k × Bool ≃ Fin (k * 2) :=
  ((Equiv.refl _).prodCongr finTwoEquiv.symm).trans finProdFinEquiv

private def mate (k : ℕ) : Equiv.Perm (Fin (k * 2)) :=
  (pairing k).symm.trans (((Equiv.refl _).prodCongr Equiv.boolNot).trans (pairing k))

private theorem mate_twice (k : ℕ) (i : Fin (k * 2)) : mate k (mate k i) = i := by
  simp [mate, Equiv.boolNot, Prod.map, Bool.not_not]

private theorem mate_ne (k : ℕ) (i : Fin (k * 2)) : mate k i ≠ i := by
  intro eq
  have h := congrArg (fun j => ((pairing k).symm j).2) eq
  cases hb : ((pairing k).symm i).2 <;> simp [mate, Equiv.boolNot, hb] at h

/-- The sign graph consists of one edge in each of the `k` pairs. -/
def matchingSign (k : ℕ) : SimpleGraph (Fin (k * 2)) where
  Adj u v := v = mate k u
  symm.symm := by
    intro u v h
    change v = mate k u at h
    rw [h]
    exact (mate_twice k u).symm
  loopless.irrefl := fun u h => mate_ne k u h.symm

instance (k : ℕ) : DecidableRel (matchingSign k).Adj :=
  fun u v => inferInstanceAs (Decidable (v = mate k u))

private theorem matching_degree (k : ℕ) (u : Fin (k * 2)) : (matchingSign k).degree u = 1 := by
  have eq : (matchingSign k).neighborFinset u = {mate k u} := by
    ext v
    rw [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
    rfl
  rw [← SimpleGraph.card_neighborFinset_eq_degree, eq, Finset.card_singleton]

/-- For infinitely many orders, a half-order-minus-one regular graph of
diameter at most three stays connected after deletion of nearly half its vertices. -/
theorem matching_lift_geometry (k : ℕ) (large : 3 ≤ k) :
    (∀ v, (lift (matchingSign k)).degree v = k*2 - 1) ∧
    (∀ u v, ∃ w : (lift (matchingSign k)).Walk u v, w.length ≤ 3) ∧
    (∀ cut : Finset (Fin (k*2) × Bool), cut.card + 4 < k*2 →
      (remaining (matchingSign k) cut).Connected) := by
  have bound (v) : (matchingSign k).degree v ≤ 1 := (matching_degree k v).le
  let i : Fin (k*2) := ⟨0, by omega⟩
  have edge : (matchingSign k).Adj i (mate k i) := rfl
  refine ⟨lift_degree _, lift_walk_length_le_three _ bound (by omega) edge, ?_⟩
  intro cut small
  exact remaining_connected_of_cross_matching _ bound (mate k) (fun _ => rfl) cut (by omega)

/-- Some pair needs three edges, so the upper bound is attained. -/
theorem matching_lift_attains_three (k : ℕ) (large : 3 ≤ k) :
    ∃ u v, ∃ p : (lift (matchingSign k)).Walk u v,
      p.length = 3 ∧ ∀ q : (lift (matchingSign k)).Walk u v, 3 ≤ q.length := by
  let i : Fin (k*2) := ⟨0, by omega⟩
  obtain ⟨p, hp⟩ := (matching_lift_geometry k large).2.1 (i, false) (i, true)
  have lower (q : (lift (matchingSign k)).Walk (i, false) (i, true)) : 3 ≤ q.length :=
    mates_walk_length_ge_three _ i Bool.false_ne_true q
  exact ⟨_, _, p, Nat.le_antisymm hp (lower p), lower⟩

end GraphIsoResearch.LiftSeparator
