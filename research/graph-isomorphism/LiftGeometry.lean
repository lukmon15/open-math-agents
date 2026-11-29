import LiftOverlap
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-! The signed complete-graph lift is regular and, under the overlap
hypotheses and with a sign edge, connected. -/

namespace GraphIsoResearch.LiftGeometry

open LiftOverlap

variable {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]

private theorem bool_eq_of_ne_iff {a b c : Bool} (h : (a ≠ b) ↔ (a ≠ c)) : b = c := by
  cases a <;> cases b <;> cases c <;> simp_all

/-- A lift vertex has exactly one neighbor over each different base vertex. -/
theorem lift_degree (u : Fin N × Bool) : (lift G).degree u = N - 1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  calc
    ((lift G).neighborFinset u).card =
        ((Finset.univ : Finset (Fin N)).erase u.1).card := by
      apply Finset.card_bij (fun w _ => w.1)
      · intro w hw
        have h := (SimpleGraph.mem_neighborFinset (lift G) u w).mp hw
        change u.1 ≠ w.1 ∧ _ at h
        simp [h.1.symm]
      · intro a ha b hb he
        have h₁ := (SimpleGraph.mem_neighborFinset (lift G) u a).mp ha
        have h₂ := (SimpleGraph.mem_neighborFinset (lift G) u b).mp hb
        change _ ∧ (u.2 ≠ a.2 ↔ G.Adj u.1 a.1) at h₁
        change _ ∧ (u.2 ≠ b.2 ↔ G.Adj u.1 b.1) at h₂
        rw [← he] at h₂
        exact Prod.ext he (bool_eq_of_ne_iff (h₁.2.trans h₂.2.symm))
      · intro w hw
        have hne : w ≠ u.1 := (Finset.mem_erase.mp hw).1
        refine ⟨(w, if G.Adj u.1 w then !u.2 else u.2), ?_, rfl⟩
        apply (SimpleGraph.mem_neighborFinset (lift G) u _).mpr
        change u.1 ≠ w ∧ (u.2 ≠ (if G.Adj u.1 w then !u.2 else u.2) ↔ G.Adj u.1 w)
        refine ⟨hne.symm, ?_⟩
        by_cases he : G.Adj u.1 w <;> cases u.2 <;> simp [he]
    _ = N - 1 := by simp

/-- Sufficient overlap gives a two-edge walk between each pair in one sheet. -/
theorem same_sheet_walk_length_two {d : ℕ} (bound : ∀ u, G.degree u ≤ d)
    (large : 2 * d + 2 < N) (u v : Fin N) (a : Bool) :
    ∃ p : (lift G).Walk (u, a) (v, a), p.length = 2 := by
  have h := same_sheet_bound G bound u v a
  have hp : 0 < (overlap (lift G) (u, a) (v, a)).card := by omega
  obtain ⟨w, hw⟩ := Finset.card_pos.mp hp
  obtain ⟨hu, hv⟩ := (mem_overlap _).mp hw
  exact ⟨.cons hu hv.symm.toWalk, rfl⟩

theorem same_sheet_reachable {d : ℕ} (bound : ∀ u, G.degree u ≤ d)
    (large : 2 * d + 2 < N) (u v : Fin N) (a : Bool) :
    (lift G).Reachable (u, a) (v, a) := by
  obtain ⟨p, _⟩ := same_sheet_walk_length_two G bound large u v a
  exact ⟨p⟩

/-- Overlap within sheets and one sign edge give a walk of length at most three
between every pair of lift vertices. -/
theorem lift_walk_length_le_three {d : ℕ} (bound : ∀ u, G.degree u ≤ d)
    (large : 2 * d + 2 < N) {x y : Fin N} (edge : G.Adj x y)
    (u v : Fin N × Bool) : ∃ p : (lift G).Walk u v, p.length ≤ 3 := by
  obtain ⟨u, a⟩ := u
  obtain ⟨v, b⟩ := v
  by_cases hab : a = b
  · subst b
    obtain ⟨p, hp⟩ := same_sheet_walk_length_two G bound large u v a
    exact ⟨p, by omega⟩
  by_cases hv : ∃ w, G.Adj v w
  · obtain ⟨w, hw⟩ := hv
    obtain ⟨p, hp⟩ := same_sheet_walk_length_two G bound large u w a
    have hcross : (lift G).Adj (w, a) (v, b) := ⟨hw.ne', ⟨fun _ => hw.symm, fun _ => hab⟩⟩
    exact ⟨p.concat hcross, by rw [SimpleGraph.Walk.length_concat, hp]⟩
  by_cases hu : ∃ w, G.Adj u w
  · obtain ⟨w, hw⟩ := hu
    obtain ⟨p, hp⟩ := same_sheet_walk_length_two G bound large w v b
    have hcross : (lift G).Adj (u, a) (w, b) := ⟨hw.ne, ⟨fun _ => hw, fun _ => hab⟩⟩
    exact ⟨.cons hcross p, by rw [SimpleGraph.Walk.length_cons, hp]⟩
  have hux : u ≠ x := by
    intro h
    subst u
    exact hu ⟨y, edge⟩
  have hyv : y ≠ v := by
    intro h
    subst v
    exact hv ⟨x, edge.symm⟩
  have hu' : (lift G).Adj (u, a) (x, a) :=
    ⟨hux, ⟨fun h => (h rfl).elim, fun h => (hu ⟨x, h⟩).elim⟩⟩
  have hv' : (lift G).Adj (y, b) (v, b) :=
    ⟨hyv, ⟨fun h => (h rfl).elim, fun h => (hv ⟨y, h.symm⟩).elim⟩⟩
  have hxy : (lift G).Adj (x, a) (y, b) :=
    ⟨edge.ne, ⟨fun _ => edge, fun _ => hab⟩⟩
  exact ⟨.cons hu' (.cons hxy hv'.toWalk), le_rfl⟩

omit [DecidableRel G.Adj] in
/-- Opposite copies of the same base vertex have no common neighbor. -/
theorem mates_no_common_neighbor (u : Fin N) {a b : Bool} (hne : a ≠ b)
    (w : Fin N × Bool) : ¬ ((lift G).Adj (u, a) w ∧ (lift G).Adj (u, b) w) := by
  intro h
  have he : (a ≠ w.2) ↔ (b ≠ w.2) := h.1.2.trans h.2.2.symm
  exact hne (bool_eq_of_ne_iff (ne_comm.trans (he.trans ne_comm)))

omit [DecidableRel G.Adj] in
/-- Every walk between opposite copies of a base vertex has at least three edges. -/
theorem mates_walk_length_ge_three (u : Fin N) {a b : Bool} (hne : a ≠ b)
    (p : (lift G).Walk (u, a) (u, b)) : 3 ≤ p.length := by
  by_contra h
  have hshort : p.length = 0 ∨ p.length = 1 ∨ p.length = 2 := by omega
  rcases hshort with hzero | hone | htwo
  · exact hne (congrArg Prod.snd (p.eq_of_length_eq_zero hzero))
  · exact (p.adj_of_length_eq_one hone).1 rfl
  · have hfirst := p.adj_getVert_succ (i := 0) (by omega)
    have hsecond := p.adj_getVert_succ (i := 1) (by omega)
    change (lift G).Adj (p.getVert 1) (p.getVert 2) at hsecond
    rw [← htwo, p.getVert_length] at hsecond
    exact mates_no_common_neighbor G u hne (p.getVert 1)
      ⟨by simpa only [SimpleGraph.Walk.getVert_zero] using hfirst, hsecond.symm⟩

/-- A sign edge connects the two otherwise internally reachable sheets. -/
theorem lift_connected {d : ℕ} (bound : ∀ u, G.degree u ≤ d)
    (large : 2 * d + 2 < N) {x y : Fin N} (edge : G.Adj x y) :
    (lift G).Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨(x, false), ?_⟩
  rintro ⟨w, b⟩
  cases b with
  | false => exact same_sheet_reachable G bound large x w false
  | true =>
    have hc : (lift G).Adj (x, false) (y, true) := ⟨edge.ne, by simp [edge]⟩
    exact hc.reachable.trans (same_sheet_reachable G bound large y w true)

end GraphIsoResearch.LiftGeometry
