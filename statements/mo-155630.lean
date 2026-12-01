import Mathlib

/-!
# No positive lower bound depending only on the number of bad edges

Source: https://mathoverflow.net/questions/155630.

All subsets of surviving edges are equally likely. Cycles (which are
2-vertex-connected) give probability zero whenever there are at least two
bad edges, and probability `2⁻ⁿ` for one bad edge in an `n`-cycle. More
generally, if a set `W` of nonbad edges supplies a path for some bad edge,
forcing just the edges of `W` to survive and all of `B` to die gives a
structural lower bound. Taking `W` from a short path makes it uniform.
-/
namespace OMA.S_mo_155630
open SimpleGraph Finset

noncomputable def good {V : Type} (E B : Finset (Sym2 V)) : Finset (Finset (Sym2 V)) :=
  open Classical in
  E.powerset.filter fun S => Disjoint B S ∧
    ∃ u v : V, s(u,v) ∈ B ∧ (fromEdgeSet (S : Set (Sym2 V))).Reachable u v

noncomputable def probability {V : Type} (E B : Finset (Sym2 V)) : ℝ :=
  (good E B).card / (2 : ℝ)^E.card

def TwoConn {V : Type} (G : SimpleGraph V) : Prop :=
  G.Connected ∧ ∀ v : V, (G.induce ({v}ᶜ : Set V)).Connected

theorem main :
    (∀ n : ℕ, let G := cycleGraph (n+3)
      TwoConn G ∧ ∀ B ⊆ G.edgeFinset,
        probability G.edgeFinset B = if B.card = 1 then 1 / (2 : ℝ)^(n+3) else 0) ∧
    (∀ (V : Type) (E B W : Finset (Sym2 V)), B ⊆ E → W ⊆ E → Disjoint B W →
      (∃ u v : V, s(u,v) ∈ B ∧ (fromEdgeSet (W : Set (Sym2 V))).Reachable u v) →
      1 / (2 : ℝ)^(B.card+W.card) ≤ probability E B) := by
  sorry

end OMA.S_mo_155630
