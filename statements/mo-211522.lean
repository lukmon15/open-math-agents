import Mathlib

/-!
# Cycles covering the edges of the graph corresponding to the Van Kampen diagram of a presentation of a group

Source: https://mathoverflow.net/questions/211522
Credit: @jaredwilder

READING CHOICES (say every choice you made turning the source into Lean, one per line):
- Generators x_1..x_n are FreeGroup.of i for i : Fin n; relators r_1..r_m are a family r : Fin m → FreeGroup (Fin n).
- As the asker clarifies in the comments, Γ is a finite directed graph with edges labelled by generators in which every relator r_i is the label of at least one cycle.
- A cycle of the underlying undirected graph Γ_1 is a nonempty list of edges, each traversed forward or backward, consecutive steps matching at their endpoints, closing up, with no edge and no vertex repeated.
- The label of a cycle is the word read along it: x for an edge traversed along its direction, x⁻¹ against it.
- C is any set of cycles such that every edge lies on some cycle of C; R_1..R_k are the labels of the cycles in C.
- ⟨x | R⟩ is a presentation for G (the same generators, identity on generators) exactly when the normal closures of {R_j} and of {r_i} in the free group coincide.
-/

namespace OMA.S_mo_211522

/-- A finite directed graph with edges labelled by the generators `Fin n`. -/
structure LGraph (n : ℕ) where
  V : Type
  E : Type
  [fV : Fintype V]
  [fE : Fintype E]
  [dV : DecidableEq V]
  [dE : DecidableEq E]
  src : E → V
  tgt : E → V
  lab : E → Fin n

variable {n : ℕ}

/-- Where a step (edge, forward?) starts. -/
def LGraph.start (Γ : LGraph n) (s : Γ.E × Bool) : Γ.V := if s.2 then Γ.src s.1 else Γ.tgt s.1

/-- Where a step (edge, forward?) ends. -/
def LGraph.finish (Γ : LGraph n) (s : Γ.E × Bool) : Γ.V := if s.2 then Γ.tgt s.1 else Γ.src s.1

/-- A simple cycle of the underlying undirected graph. -/
def LGraph.IsCycle (Γ : LGraph n) (c : List (Γ.E × Bool)) : Prop :=
  c ≠ [] ∧ (c.map Prod.fst).Nodup ∧ (c.map Γ.start).Nodup ∧
    List.Chain' (fun s t => Γ.finish s = Γ.start t) c ∧
    c.getLast?.map Γ.finish = c.head?.map Γ.start

/-- The word read along a cycle. -/
def LGraph.label (Γ : LGraph n) (c : List (Γ.E × Bool)) : FreeGroup (Fin n) :=
  (c.map fun s => if s.2 then FreeGroup.of (Γ.lab s.1) else (FreeGroup.of (Γ.lab s.1))⁻¹).prod

/-- The exact claim of the source, same quantifiers, ranges and conventions. -/
theorem main : ∀ (n m : ℕ) (r : Fin m → FreeGroup (Fin n)) (Γ : LGraph n),
    (∀ i, ∃ c, Γ.IsCycle c ∧ Γ.label c = r i) →
    ∀ C : Set (List (Γ.E × Bool)), (∀ c ∈ C, Γ.IsCycle c) →
      (∀ e : Γ.E, ∃ c ∈ C, e ∈ c.map Prod.fst) →
      Subgroup.normalClosure (Γ.label '' C) = Subgroup.normalClosure (Set.range r) := by
  sorry

end OMA.S_mo_211522
