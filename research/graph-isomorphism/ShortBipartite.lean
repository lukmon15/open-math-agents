import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.Walk.Basic

/-! Bipartiteness recognition from one root in diameter at most three. -/

namespace GraphIsomorphismResearch.ShortBipartite

variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

/-- The root and its vertices reachable in two steps go on the same side. -/
def side (r v : Fin n) : Bool :=
  decide (v = r ∨ ∃ w, G.Adj r w ∧ G.Adj w v)

/-- Scan all vertex pairs to check the proposed partition. -/
def check (r : Fin n) : Bool :=
  decide (∀ u v, G.Adj u v → side G r u ≠ side G r v)

omit [DecidableRel G.Adj] in
private theorem walk_two {u v : Fin n} (p : G.Walk u v) (h : p.length = 2) :
    ∃ w, G.Adj u w ∧ G.Adj w v := by
  cases p with
  | nil => simp at h
  | cons huv tail =>
    cases tail with
    | nil => simp at h
    | cons hvw tail =>
      have hz : tail.length = 0 := by
        simp only [SimpleGraph.Walk.length_cons] at h
        omega
      have he := tail.eq_of_length_eq_zero hz
      subst_vars
      exact ⟨_, huv, hvw⟩

omit [DecidableRel G.Adj] in
private theorem walk_color {u v : Fin n} (c : G.Coloring (Fin 2))
    (p : G.Walk u v) : (c u = c v) ↔ p.length % 2 = 0 := by
  induction p with
  | nil => simp
  | @cons u w v h _ ih =>
    have hne := c.valid h
    simp only [SimpleGraph.Walk.length_cons]
    omega

theorem side_eq_true_iff (r v : Fin n) (c : G.Coloring (Fin 2))
    (short : ∃ p : G.Walk r v, p.length ≤ 3) :
    side G r v = true ↔ c v = c r := by
  rw [side, decide_eq_true_eq]
  constructor
  · rintro (rfl | ⟨w, h₁, h₂⟩)
    · rfl
    · have hne₁ := c.valid h₁
      have hne₂ := c.valid h₂
      omega
  · intro he
    obtain ⟨p, hp⟩ := short
    have even := (walk_color G c p).mp he.symm
    have hl : p.length = 0 ∨ p.length = 2 := by omega
    rcases hl with h | h
    · exact Or.inl (p.eq_of_length_eq_zero h).symm
    · exact Or.inr (walk_two G p h)

theorem check_eq_true_iff (r : Fin n)
    (short : ∀ v, ∃ p : G.Walk r v, p.length ≤ 3) :
    check G r = true ↔ G.IsBipartite := by
  rw [check, decide_eq_true_eq]
  constructor
  · intro h
    exact ⟨SimpleGraph.Coloring.mk (fun v : Fin n => if side G r v then 1 else 0) (by
      intro u v huv
      have hd := h u v huv
      cases hu : side G r u <;> cases hv : side G r v <;> simp_all)⟩
  · rintro ⟨c⟩ u v huv same
    have hu := side_eq_true_iff G r u c (short u)
    have hv := side_eq_true_iff G r v c (short v)
    have hne := c.valid huv
    cases h : side G r u with
    | false =>
      have nu : c u ≠ c r := fun he => by simpa [h] using hu.mpr he
      have nv : c v ≠ c r := fun he => by simpa [← same, h] using hv.mpr he
      omega
    | true =>
      exact hne ((hu.mp h).trans (hv.mp (same.symm.trans h)).symm)

end GraphIsomorphismResearch.ShortBipartite
