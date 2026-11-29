import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.List.OfFn

/-!
Match vertices by their signatures, then verify the resulting map. When
the target signatures are injective, there is at most one map to check.
-/

namespace GraphIsomorphismResearch

section SignatureMatch

variable {n : ℕ} {C : Type} [DecidableEq C]

/-- Find the first target vertex with the given signature. The source vertex
provides a fallback, which is checked against the signature before acceptance. -/
def signatureCandidate (S T : Fin n → C) (u : Fin n) : Fin n :=
  ((List.finRange n).find? fun v => decide (T v = S u)).getD u

theorem signatureCandidate_eq {S T : Fin n → C} (hT : Function.Injective T)
    {u v : Fin n} (h : T v = S u) : signatureCandidate S T u = v := by
  unfold signatureCandidate
  cases hf : (List.finRange n).find? (fun w => decide (T w = S u)) with
  | none =>
      exact ((List.find?_eq_none.mp hf) v (List.mem_finRange v) (decide_eq_true h)).elim
  | some w =>
      have hw : decide (T w = S u) = true :=
        List.find?_some (p := fun x => decide (T x = S u)) (a := w) hf
      exact hT ((of_decide_eq_true hw).trans h.symm)

variable (G H : SimpleGraph (Fin n)) [DecidableRel G.Adj] [DecidableRel H.Adj]

/-- Verify signature agreement, injectivity and adjacency for the candidate. -/
def signatureSearch (S T : Fin n → C) : Bool :=
  let candidate := signatureCandidate S T
  decide ((∀ u, T (candidate u) = S u) ∧
    (∀ u v, candidate u = candidate v → u = v) ∧
    ∀ u v, G.Adj u v ↔ H.Adj (candidate u) (candidate v))

theorem signatureSearch_sound (S T : Fin n → C)
    (h : signatureSearch G H S T = true) : Nonempty (G ≃g H) := by
  rw [signatureSearch, decide_eq_true_eq] at h
  let f := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (fun {u v} => h.2.1 u v))
  exact ⟨⟨f, fun {u v} => (h.2.2 u v).symm⟩⟩

theorem signatureSearch_complete (S T : Fin n → C) (hT : Function.Injective T)
    (hInv : ∀ (f : G ≃g H) u, T (f u) = S u)
    (h : Nonempty (G ≃g H)) : signatureSearch G H S T = true := by
  obtain ⟨f⟩ := h
  have hc : signatureCandidate S T = (f : Fin n → Fin n) :=
    funext fun u => signatureCandidate_eq hT (hInv f u)
  rw [signatureSearch, decide_eq_true_eq]
  simp only [hc]
  exact ⟨hInv f, fun _ _ huv => f.toEquiv.injective huv, fun _ _ => f.map_rel_iff.symm⟩

theorem signatureSearch_correct (S T : Fin n → C) (hT : Function.Injective T)
    (hInv : ∀ (f : G ≃g H) u, T (f u) = S u) :
    signatureSearch G H S T = true ↔ Nonempty (G ≃g H) :=
  ⟨signatureSearch_sound G H S T, signatureSearch_complete G H S T hT hInv⟩

end SignatureMatch

section DegreeSignature

variable {n : ℕ} (G H : SimpleGraph (Fin n)) [DecidableRel G.Adj] [DecidableRel H.Adj]

/-- The degree and the counts of neighbors of each possible degree. -/
def degreeSignature (u : Fin n) : ℕ × List ℕ :=
  (G.degree u, (List.finRange n).map fun d =>
    ((G.neighborFinset u).filter fun v => G.degree v = d.val).card)

theorem degreeSignature_invariant (f : G ≃g H) (u : Fin n) :
    degreeSignature H (f u) = degreeSignature G u := by
  have deg (v : Fin n) : G.degree v = H.degree (f v) := by
    rw [← G.card_neighborSet_eq_degree, ← H.card_neighborSet_eq_degree]
    exact Fintype.card_congr (f.mapNeighborSet v)
  unfold degreeSignature
  congr 1
  · exact (deg u).symm
  · symm
    apply List.map_congr_left
    intro d _
    apply Finset.card_bij (fun v _ => f v)
    · intro v hv
      simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hv ⊢
      exact ⟨f.map_rel_iff.mpr hv.1, (deg v).symm.trans hv.2⟩
    · intro v _ w _ h
      exact f.toEquiv.injective h
    · intro v hv
      refine ⟨f.symm v, ?_, RelIso.apply_symm_apply f v⟩
      simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hv ⊢
      constructor
      · apply f.map_rel_iff.mp
        simpa only [RelIso.apply_symm_apply f] using hv.1
      · rw [deg, RelIso.apply_symm_apply f]
        exact hv.2

theorem degreeSignature_search_correct (hH : Function.Injective (degreeSignature H)) :
    signatureSearch G H (degreeSignature G) (degreeSignature H) = true ↔ Nonempty (G ≃g H) :=
  signatureSearch_correct G H _ _ hH (degreeSignature_invariant G H)

end DegreeSignature

private def exampleEdges : List (Fin 6 × Fin 6) :=
  [(0, 1), (0, 2), (2, 3), (2, 4), (3, 4), (4, 5)]

/-- A triangle with a path of length two and a leaf attached at distinct vertices. -/
def signatureExample : SimpleGraph (Fin 6) where
  Adj u v := (min u v, max u v) ∈ exampleEdges
  symm := ⟨by
    intro u v h
    rwa [min_comm, max_comm]⟩
  loopless := ⟨by
    have h : ∀ u : Fin 6, (u, u) ∉ exampleEdges := by decide
    simpa using h⟩

instance : DecidableRel signatureExample.Adj :=
  fun u v => inferInstanceAs (Decidable ((min u v, max u v) ∈ exampleEdges))

example : signatureExample.degree 0 = signatureExample.degree 3 := by decide

theorem signatureExample_injective : Function.Injective (degreeSignature signatureExample) := by
  have h : ∀ u v : Fin 6, degreeSignature signatureExample u =
      degreeSignature signatureExample v → u = v := by decide
  exact fun {u v} => h u v

end GraphIsomorphismResearch
