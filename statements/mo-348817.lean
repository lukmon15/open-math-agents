import Mathlib

/-!
# Which families can occur as the compact subsets?

Source: https://mathoverflow.net/questions/348817

A closed core is characterized by its closure properties and the
finite-intersection tests for the proposed compact sets. The family of finite subsets together with the whole of an infinite
set satisfies the stated elementary closure properties, but cannot be
the compact family of a topology on that set. In the other direction,
a construction produces realizable families by adjoining a point to
an arbitrary topological space. Every subset containing the new point
is compact, and the old compact subsets are preserved exactly.
-/

namespace OMA.S_mo_348817

open Set

def ClosedCore {X : Type*} (C : Set (Set X)) : Prop :=
  ∅ ∈ C ∧ univ ∈ C ∧
    (∀ U ∈ C, ∀ V ∈ C, U ∪ V ∈ C) ∧
    ∀ D ⊆ C, ⋂₀ D ∈ C

def FiniteWitness {X : Type*} (C : Set (Set X)) (A : Set X) : Prop :=
  ∀ D ⊆ C, A ∩ ⋂₀ D = ∅ →
    ∃ F : Finset (Set X), (↑F : Set (Set X)) ⊆ D ∧ A ∩ ⋂₀ (↑F : Set (Set X)) = ∅

theorem main :
    (∀ (X : Type*) (K : Set (Set X)), univ ∈ K →
      ((∃ t : TopologicalSpace X, ∀ A, @IsCompact X t A ↔ A ∈ K) ↔
        ∃ C ⊆ K, ClosedCore C ∧ ∀ A, A ∈ K ↔ FiniteWitness C A)) ∧
    (∀ (X : Type*) (t : TopologicalSpace X),
      @IsCompact X t univ →
      (∀ A : Set X, @IsCompact X t A → A.Finite ∨ A = univ) →
      ∀ A : Set X, @IsCompact X t A) ∧
    (¬ ∃ t : TopologicalSpace ℕ, ∀ A : Set ℕ, @IsCompact ℕ t A ↔ A.Finite ∨ A = univ) ∧
    (∀ (X : Type*) (t : TopologicalSpace X), ∃ t' : TopologicalSpace (Option X),
      ∀ A : Set (Option X),
        @IsCompact (Option X) t' A ↔ none ∈ A ∨ @IsCompact X t (Option.some ⁻¹' A)) := by
  sorry

end OMA.S_mo_348817
