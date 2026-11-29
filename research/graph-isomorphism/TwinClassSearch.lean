import TrueTwinQuotient
import Mathlib.Data.Fintype.BigOperators

namespace GraphIsoResearch.TwinClassSearch

open TrueTwinQuotient

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel H.Adj]

local instance rowFintype {U : Type*} [Fintype U] [DecidableEq U] (P : SimpleGraph U)
    [DecidableRel P.Adj] : Fintype (RowClass P) :=
  inferInstanceAs (Fintype ↥(Finset.univ.image (SeparatorTwins.row P)))

local instance rowDecidableEq {U : Type*} [Fintype U] [DecidableEq U] (P : SimpleGraph U)
    [DecidableRel P.Adj] : DecidableEq (RowClass P) :=
  inferInstanceAs (DecidableEq ↥(Finset.univ.image (SeparatorTwins.row P)))

def accepts (f : RowClass G → RowClass H) : Bool :=
  decide ((∀ i j, f i = f j → i = j) ∧ (∀ j, ∃ i, f i = j) ∧
    (∀ i, weight G i = weight H (f i)) ∧
    (∀ i j, linked G i j ↔ linked H (f i) (f j)))

/-- Compare class counts before enumerating assignments between the classes. -/
def search : Bool :=
  if Fintype.card (RowClass G) = Fintype.card (RowClass H) then
    decide (∃ f : RowClass G → RowClass H, accepts G H f = true)
  else false

theorem correct : search G H = true ↔ Nonempty (G ≃g H) := by
  rw [row_iso_iff G H]
  constructor
  · intro hs
    unfold search at hs
    split at hs
    · obtain ⟨f,hf⟩ := of_decide_eq_true hs
      obtain ⟨inj,surj,weights,links⟩ := of_decide_eq_true hf
      exact ⟨Equiv.ofBijective f ⟨fun _ _ => inj _ _,surj⟩,weights,links⟩
    · contradiction
  · rintro ⟨e,weights,links⟩
    rw [search, if_pos (Fintype.card_congr e), decide_eq_true_eq]
    refine ⟨e,?_⟩
    exact decide_eq_true ⟨fun _ _ h => e.injective h,e.surjective,weights,links⟩

/-- Upper bound on the number of class assignments examined, with zero
assignments whenever the class counts differ. -/
def trials : ℕ := if Fintype.card (RowClass G) = Fintype.card (RowClass H) then
  Fintype.card (RowClass G → RowClass H) else 0

theorem separator_trials (A B S : Finset V) (ab : Disjoint A B) (as' : Disjoint A S)
    (bs : Disjoint B S) (cover : A ∪ B ∪ S = Finset.univ) (a : A.Nonempty) (b : B.Nonempty)
    (noCross : ∀ u ∈ A, ∀ v ∈ B, ¬ G.Adj u v) {d : ℕ}
    (reg : ∀ v, G.degree v = d) (order : Fintype.card V = 2*(d+1)) :
    trials G H ≤ (S.card^2+2*2^S.card)^(S.card^2+2*2^S.card) := by
  let k := S.card^2+2*2^S.card
  have h : Fintype.card (RowClass G) ≤ k := by
    change Fintype.card ↥(Finset.univ.image (SeparatorTwins.row G)) ≤ _
    rw [Fintype.card_coe]
    exact SeparatorTwins.count G A B S ab as' bs cover a b noCross reg order
  unfold trials
  split
  · rename_i eq
    rw [Fintype.card_fun, ← eq]
    refine (Nat.pow_le_pow_left h _).trans ?_
    exact Nat.pow_le_pow_right (by dsimp [k]; positivity) h
  · exact Nat.zero_le _

end GraphIsoResearch.TwinClassSearch
