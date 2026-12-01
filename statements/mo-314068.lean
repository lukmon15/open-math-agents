import Mathlib

/-!
# Subsets of a group with special property

Source: https://mathoverflow.net/questions/314068 (Shahrooz Janbaz, 29 October 2018).
Credit: @lightsmite

The question: "Let `G` be a finite group. We say a subset `A` of `G`, `|A| = m`, is
`(m,i)`-good, `m ≥ 1` and `0 ≤ i ≤ m`, if there exist `g_A ∈ G` such that we have
`|gA ∩ A| = m - i`." The precise question, added to the post as "New question (10/2018)":
"Is it true that if the `(m,i)`-good numbers of two groups `G` and `H` are equal, then `G` is
isomorphic to `H`?"

Formalization notes:
* `gA` is the left translate `{g * a | a ∈ A}`; `g` ranges over all of `G` (the identity included,
  as in the question, where every `m`-set is `(m,0)`-good).
* The `(m,i)`-good number of `G` is the number of `(m,i)`-good subsets of `G`, `goodCount G m i`.
  The condition `|gA ∩ A| = m - i` is written `|gA ∩ A| + i = m`, which avoids truncated
  subtraction; in the hypothesis of `main` the pairs `(m,i)` range over `1 ≤ m`, `i ≤ m`, as in
  the question.
* `main` states the implication asked about ("yes" answer), for all finite groups `G` and `H`
  (in the universe `Type`). The definition was checked numerically on all groups of order at most
  9 (`ℤ₄, ℤ₂², ℤ₆, S₃, ℤ₈, ℤ₄×ℤ₂, ℤ₂³, D₄, Q₈, ℤ₉, ℤ₃²`): the tables of good numbers are pairwise
  different, so there is no counterexample among them.
-/

namespace OMA.S_mo_314068

/-- `A` is `(m,i)`-good in `G`: `|A| = m` and some left translate `gA` meets `A` in exactly
`m - i` elements. -/
def IsGood {G : Type} [Group G] [DecidableEq G] (A : Finset G) (m i : ℕ) : Prop :=
  A.card = m ∧ ∃ g : G, (A.image (g * ·) ∩ A).card + i = m

/-- The `(m,i)`-good number of the finite group `G`: the number of `(m,i)`-good subsets. -/
noncomputable def goodCount (G : Type) [Group G] [Fintype G] [DecidableEq G] (m i : ℕ) : ℕ := by
  classical
  exact ((Finset.univ : Finset (Finset G)).filter (fun A => IsGood A m i)).card

theorem main :
    ∀ (G H : Type) [Group G] [Group H] [Fintype G] [Fintype H] [DecidableEq G] [DecidableEq H],
      (∀ m i : ℕ, 1 ≤ m → i ≤ m → goodCount G m i = goodCount H m i) →
        Nonempty (G ≃* H) := by
  sorry

end OMA.S_mo_314068
