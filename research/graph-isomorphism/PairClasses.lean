import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Data.Fintype.Prod

/-!
# Isomorphism with labeled two-element color classes reduces to 2-SAT

Each class contributes one variable. A forbidden choice for two variables yields one
clause. Choices for the same class are allowed in the clause representation, so a
constraint inside a class can also impose a unit clause.
-/

namespace OMA.GraphIsomorphism.PairClasses

variable {C : Type*}

/-- A flip either exchanges the two labels or leaves both in place. -/
def flipBit (flip bit : Bool) : Bool := if flip then !bit else bit

private theorem flipBit_involutive (flip : Bool) : Function.Involutive (flipBit flip) := by
  intro bit
  cases flip <;> cases bit <;> rfl

/-- Apply one flip independently to each labeled color class. -/
def flipVertex (assignment : C → Bool) (v : C × Bool) : C × Bool :=
  (v.1, flipBit (assignment v.1) v.2)

private theorem flipVertex_involutive (assignment : C → Bool) :
    Function.Involutive (flipVertex assignment) := by
  rintro ⟨c, b⟩
  exact congrArg (c, ·) (flipBit_involutive (assignment c) b)

private theorem colorEquiv_eq_flip (e : (C × Bool) ≃ (C × Bool))
    (hcolor : ∀ v, (e v).1 = v.1) (v : C × Bool) :
    e v = flipVertex (fun c => (e (c, false)).2) v := by
  obtain ⟨c, b⟩ := v
  have hne : (e (c, false)).2 ≠ (e (c, true)).2 := by
    intro heq
    have he := e.injective (Prod.ext ((hcolor (c, false)).trans (hcolor (c, true)).symm) heq)
    simp at he
  refine Prod.ext (hcolor (c, b)) ?_
  cases b
  · cases he : (e (c, false)).2 <;> simp [flipVertex, flipBit, he]
  · cases he : (e (c, false)).2 <;> cases hf : (e (c, true)).2 <;>
      simp_all [flipVertex, flipBit]

/-- A forbidden assignment to two variables describes the clause
`assignment x.1 ≠ x.2 ∨ assignment y.1 ≠ y.2`. -/
abbrev Clause (C : Type*) := (C × Bool) × (C × Bool)

def Clause.satisfied (clause : Clause C) (assignment : C → Bool) : Prop :=
  assignment clause.1.1 ≠ clause.1.2 ∨ assignment clause.2.1 ≠ clause.2.2

/-- Test both graphs on all four pairs of vertices from the indicated classes.
The clause is needed if the proposed flips change any adjacency. -/
def Clause.invalid (clause : Clause C) (G H : SimpleGraph (C × Bool)) : Prop :=
  ∃ a b : Bool, ¬ (G.Adj (clause.1.1, a) (clause.2.1, b) ↔
    H.Adj (clause.1.1, flipBit clause.1.2 a) (clause.2.1, flipBit clause.2.2 b))

theorem satisfies_iff_preserves_adj (G H : SimpleGraph (C × Bool)) (assignment : C → Bool) :
    (∀ clause : Clause C, clause.invalid G H → clause.satisfied assignment) ↔
      ∀ u v, G.Adj u v ↔ H.Adj (flipVertex assignment u) (flipVertex assignment v) := by
  classical
  constructor
  · intro h
    rintro ⟨c, a⟩ ⟨d, b⟩
    by_contra mismatch
    have invalid : Clause.invalid ((c, assignment c), (d, assignment d)) G H :=
      ⟨a, b, mismatch⟩
    simpa [Clause.satisfied] using h _ invalid
  · intro h clause
    rintro ⟨a, b, mismatch⟩
    by_contra unsatisfied
    simp only [Clause.satisfied, not_or, not_not] at unsatisfied
    apply mismatch
    simpa only [flipVertex, unsatisfied.1, unsatisfied.2] using
      h (clause.1.1, a) (clause.2.1, b)

theorem colorIso_iff_satisfiable (G H : SimpleGraph (C × Bool)) :
    (∃ e : G ≃g H, ∀ v, (e v).1 = v.1) ↔
      ∃ assignment : C → Bool,
        ∀ clause : Clause C, clause.invalid G H → clause.satisfied assignment := by
  constructor
  · rintro ⟨e, hcolor⟩
    have hflip := colorEquiv_eq_flip e.toEquiv hcolor
    refine ⟨fun c => (e (c, false)).2, (satisfies_iff_preserves_adj G H _).2 ?_⟩
    intro u v
    change G.Adj u v ↔ H.Adj (flipVertex (fun c => (e.toEquiv (c, false)).2) u)
      (flipVertex (fun c => (e.toEquiv (c, false)).2) v)
    rw [← hflip u, ← hflip v]
    exact e.map_rel_iff.symm
  · rintro ⟨assignment, satisfies⟩
    refine ⟨{
      toEquiv := (flipVertex_involutive assignment).toPerm _
      map_rel_iff' := fun {u v} => ((satisfies_iff_preserves_adj G H _).1 satisfies u v).symm
    }, fun _ => rfl⟩

private theorem invalid_iff_four_tests (clause : Clause C) (G H : SimpleGraph (C × Bool)) :
    clause.invalid G H ↔
      let mismatch := fun a b : Bool => ¬ (G.Adj (clause.1.1, a) (clause.2.1, b) ↔
        H.Adj (clause.1.1, flipBit clause.1.2 a) (clause.2.1, flipBit clause.2.2 b))
      mismatch false false ∨ mismatch false true ∨ mismatch true false ∨ mismatch true true := by
  simp only [Clause.invalid, Bool.exists_bool, or_assoc]

private theorem clause_card_bound [Fintype C] (formula : Finset (Clause C)) :
    formula.card ≤ 4 * (Fintype.card C) ^ 2 := by
  calc
    formula.card ≤ Fintype.card (Clause C) := Finset.card_le_univ _
    _ = 4 * (Fintype.card C) ^ 2 := by
      simp only [Clause, Fintype.card_prod, Fintype.card_bool, pow_two]
      ac_rfl

/-- Construct the clauses by enumerating the four flip choices for each ordered
pair of colors and testing at most four adjacencies in each graph per choice. -/
def clauses [Fintype C] [DecidableEq C] (G H : SimpleGraph (C × Bool))
    [DecidableRel G.Adj] [DecidableRel H.Adj] : Finset (Clause C) :=
  letI (clause : Clause C) : Decidable (clause.invalid G H) :=
    decidable_of_iff' _ (invalid_iff_four_tests clause G H)
  Finset.univ.filter (fun clause => clause.invalid G H)

@[simp] theorem mem_clauses [Fintype C] [DecidableEq C] (G H : SimpleGraph (C × Bool))
    [DecidableRel G.Adj] [DecidableRel H.Adj] (clause : Clause C) :
    clause ∈ clauses G H ↔ clause.invalid G H := by
  simp [clauses]

theorem clauses_card [Fintype C] [DecidableEq C] (G H : SimpleGraph (C × Bool))
    [DecidableRel G.Adj] [DecidableRel H.Adj] :
    (clauses G H).card ≤ 4 * (Fintype.card C) ^ 2 :=
  clause_card_bound _

theorem colorIso_iff_clauses_satisfiable [Fintype C] [DecidableEq C]
    (G H : SimpleGraph (C × Bool)) [DecidableRel G.Adj] [DecidableRel H.Adj] :
    (∃ e : G ≃g H, ∀ v, (e v).1 = v.1) ↔
      ∃ assignment : C → Bool, ∀ clause ∈ clauses G H, clause.satisfied assignment := by
  simpa only [mem_clauses] using colorIso_iff_satisfiable G H

/-!
## Two candidate images per vertex

This version does not impose color classes. A pair of choices is forbidden if it
identifies distinct source vertices or changes adjacency.
-/

/-- Forbid pairs of choices that violate injectivity or adjacency preservation. -/
def Clause.invalidCandidates (clause : Clause C) (candidate : C → Bool → C)
    (G H : SimpleGraph C) : Prop :=
  let image₁ := candidate clause.1.1 clause.1.2
  let image₂ := candidate clause.2.1 clause.2.2
  (clause.1.1 ≠ clause.2.1 ∧ image₁ = image₂) ∨
    ¬ (G.Adj clause.1.1 clause.2.1 ↔ H.Adj image₁ image₂)

/-- Enumerate all forbidden pairs of candidate choices. -/
def candidateClauses [Fintype C] [DecidableEq C] (candidate : C → Bool → C)
    (G H : SimpleGraph C) [DecidableRel G.Adj] [DecidableRel H.Adj] : Finset (Clause C) :=
  letI (clause : Clause C) : Decidable (clause.invalidCandidates candidate G H) :=
    inferInstanceAs (Decidable ((_ ∧ _) ∨ ¬ (_ ↔ _)))
  Finset.univ.filter (fun clause => clause.invalidCandidates candidate G H)

@[simp] theorem mem_candidateClauses [Fintype C] [DecidableEq C] (candidate : C → Bool → C)
    (G H : SimpleGraph C) [DecidableRel G.Adj] [DecidableRel H.Adj] (clause : Clause C) :
    clause ∈ candidateClauses candidate G H ↔ clause.invalidCandidates candidate G H := by
  simp [candidateClauses]

theorem candidateClauses_card [Fintype C] [DecidableEq C] (candidate : C → Bool → C)
    (G H : SimpleGraph C) [DecidableRel G.Adj] [DecidableRel H.Adj] :
    (candidateClauses candidate G H).card ≤ 4 * (Fintype.card C) ^ 2 :=
  clause_card_bound _

theorem candidateIso_iff_satisfiable [Finite C] (candidate : C → Bool → C)
    (G H : SimpleGraph C) :
    (∃ e : G ≃g H, ∀ v, ∃ bit, e v = candidate v bit) ↔
      ∃ assignment : C → Bool,
        ∀ clause : Clause C, clause.invalidCandidates candidate G H →
          clause.satisfied assignment := by
  classical
  constructor
  · rintro ⟨e, compatible⟩
    choose assignment ha using compatible
    refine ⟨assignment, fun clause invalid => ?_⟩
    by_contra unsatisfied
    simp only [Clause.satisfied, not_or, not_not] at unsatisfied
    simp only [Clause.invalidCandidates, ← unsatisfied.1, ← unsatisfied.2, ← ha] at invalid
    rcases invalid with ⟨hne, heq⟩ | mismatch
    · exact hne (e.injective heq)
    · exact mismatch e.map_rel_iff.symm
  · rintro ⟨assignment, satisfies⟩
    let f v := candidate v (assignment v)
    have valid (u v : C) : ¬ Clause.invalidCandidates ((u, assignment u), (v, assignment v))
        candidate G H := by
      intro invalid
      simpa [Clause.satisfied] using satisfies _ invalid
    have inj : Function.Injective f := by
      intro u v heq
      by_contra hne
      exact valid u v (Or.inl ⟨hne, heq⟩)
    have adj (u v : C) : G.Adj u v ↔ H.Adj (f u) (f v) := by
      by_contra mismatch
      exact valid u v (Or.inr mismatch)
    let e := Equiv.ofBijective f ⟨inj, Finite.surjective_of_injective inj⟩
    exact ⟨{ toEquiv := e, map_rel_iff' := fun {u v} => (adj u v).symm },
      fun v => ⟨assignment v, rfl⟩⟩

theorem candidateIso_iff_clauses_satisfiable [Fintype C] [DecidableEq C]
    (candidate : C → Bool → C) (G H : SimpleGraph C) [DecidableRel G.Adj] [DecidableRel H.Adj] :
    (∃ e : G ≃g H, ∀ v, ∃ bit, e v = candidate v bit) ↔
      ∃ assignment : C → Bool, ∀ clause ∈ candidateClauses candidate G H,
        clause.satisfied assignment := by
  simpa only [mem_candidateClauses] using candidateIso_iff_satisfiable candidate G H

/-- A candidate restriction that covers every isomorphism preserves uncolored
isomorphism. Coverage can come from any sound invariant of pointed graphs. -/
theorem iso_iff_candidateClauses_satisfiable [Fintype C] [DecidableEq C]
    (candidate : C → Bool → C) (G H : SimpleGraph C) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (covers : ∀ e : G ≃g H, ∀ v, ∃ bit, e v = candidate v bit) :
    Nonempty (G ≃g H) ↔
      ∃ assignment : C → Bool, ∀ clause ∈ candidateClauses candidate G H,
        clause.satisfied assignment := by
  rw [← candidateIso_iff_clauses_satisfiable]
  exact ⟨fun ⟨e⟩ => ⟨e, covers e⟩, fun ⟨e, _⟩ => ⟨e⟩⟩

/-- A pair that exhausts the matching signatures supplies the required coverage. -/
theorem iso_iff_signatureClauses_satisfiable [Fintype C] [DecidableEq C] {Signature : Type*}
    (candidate : C → Bool → C) (G H : SimpleGraph C) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (sourceSignature targetSignature : C → Signature)
    (invariant : ∀ (e : G ≃g H) v, sourceSignature v = targetSignature (e v))
    (exhaustive : ∀ u v, sourceSignature u = targetSignature v →
      ∃ bit, v = candidate u bit) :
    Nonempty (G ≃g H) ↔
      ∃ assignment : C → Bool, ∀ clause ∈ candidateClauses candidate G H,
        clause.satisfied assignment :=
  iso_iff_candidateClauses_satisfiable candidate G H
    (fun e v => exhaustive v (e v) (invariant e v))

end OMA.GraphIsomorphism.PairClasses
