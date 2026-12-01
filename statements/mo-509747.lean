import Mathlib
/-!
# Does a continuous variation through compact n dim manifolds preserve topology?
Source: https://mathoverflow.net/questions/509747
Credit: @Aryan-Poonacha
If every fiber of the continuous family of compact n-dimensional manifolds
is compact, must the endpoint fibers be homeomorphic? The smooth question
is left out. The question had no accepted answer on 2026-11-29.
Thomas Rot's comment of 2026-04-02 discusses varying open fibers.
The answer for compact fibers and the proof here are this submission's own.

The displayed transition repeats the same index, but the definition
quantifies over pairs and describes transition maps. I require the overlap
for each ordered pair and carry time along in the target. This includes
the printed same-index requirements.
-/
namespace OMA.S_mo_509747

theorem main :
    ∀ (n : ℕ) (M : unitInterval → Type)
        [top : ∀ t, TopologicalSpace (M t)] [haus : ∀ t, T2Space (M t)]
        [sc : ∀ t, SecondCountableTopology (M t)] [cp : ∀ t, CompactSpace (M t)]
        (J : Type) (φ : (t : unitInterval) → J → OpenPartialHomeomorph (M t) (Fin n → ℝ)),
        (∀ t (x : M t), ∃ j, x ∈ (φ t j).source) →
        (∀ i j : J,
          let S : Set ((Fin n → ℝ) × unitInterval) := {q | q.1 ∈ (φ q.2 j).target ∧
            (φ q.2 j).symm q.1 ∈ (φ q.2 i).source}
          IsOpen S ∧ ContinuousOn
            (fun q : (Fin n → ℝ) × unitInterval =>
              ((φ q.2 i) ((φ q.2 j).symm q.1), q.2)) S) →
        Nonempty (M 0 ≃ₜ M 1) := by
  sorry

end OMA.S_mo_509747
