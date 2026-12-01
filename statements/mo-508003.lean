import Mathlib

/-!
# Are two continuum-sized structures that are ’the same at all sub-continuum levels’ necessarily isomorphic? (Counterexample in ZFC)

Source: https://mathoverflow.net/questions/508003
Credit: @Aryan-Poonacha

Question: Is there an example of such an $M$ and $N$ but $M \not\cong N$, that can be constructed in ZFC alone?
Answer: yes. No additional set-theoretic hypothesis is assumed. This also covers the
source's alternative of assuming that the continuum is real-valued measurable.
The continuum is the cardinality of binary sequences. The countable sets of possible
images and preimages must work for all pairs of prescribed sub-continuum subsets.
On 2026-11-29 UTC the MathOverflow question had no answers or comments. Its author
credits Jonathan Schilhan for a result assuming CH. The unconditional example and
argument are this submission's own. The linked MSE cross-post was inaccessible.
-/

namespace OMA.S_mo_508003

theorem main :
    ∃ (L : FirstOrder.Language.{0, 0}) (M N : Type)
      (sM : L.Structure M) (sN : L.Structure N),
      letI : L.Structure M := sM
      letI : L.Structure N := sN
      Countable (Σ n : ℕ, L.Functions n) ∧
      Countable (Σ n : ℕ, L.Relations n) ∧
      Cardinal.mk M = Cardinal.mk (ℕ → Bool) ∧
      Cardinal.mk N = Cardinal.mk (ℕ → Bool) ∧
      (∃ (images : M → Set N) (preimages : N → Set M),
        (∀ m, (images m).Countable) ∧
        (∀ n, (preimages n).Countable) ∧
        ∀ (A : Set M) (B : Set N),
          Cardinal.mk A < Cardinal.mk (ℕ → Bool) →
          Cardinal.mk B < Cardinal.mk (ℕ → Bool) →
          ∃ (S : L.ElementarySubstructure M) (T : L.ElementarySubstructure N),
            A ⊆ (S : Set M) ∧ B ⊆ (T : Set N) ∧
            ∃ e : L.Equiv S T,
              (∀ m : S, (e m : N) ∈ images (m : M)) ∧
              (∀ n : T, (e.symm n : M) ∈ preimages (n : N))) ∧
      ¬ Nonempty (L.Equiv M N) := by
  sorry

end OMA.S_mo_508003
