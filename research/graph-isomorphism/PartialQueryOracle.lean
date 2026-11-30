import PartialAntipodalQuery
import PaletteNoOpposites

namespace GraphIsoResearch.PartialQueryOracle

open OMA.S_wpc_graph_isomorphism_in_p PartialAntipodalQuery PartialAntipodes

variable {n m : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
variable (H : SimpleGraph (Fin m)) [DecidableRel H.Adj]

def candidates (r : Fin n) : List (Fin m) :=
  if r ∈ exceptional G then exceptionalList H else
    (List.finRange m).filter (fun s => decide (s ∉ exceptional H))

theorem mem_candidates (r : Fin n) (s : Fin m) :
    s ∈ candidates G H r ↔ (s ∈ exceptional H ↔ r ∈ exceptional G) := by
  by_cases h : r ∈ exceptional G <;> simp [candidates,h]

theorem exceptional_queries (r : Fin n) (h : r ∈ exceptional G) :
    (candidates G H r).length = (exceptional H).card := by
  simp only [candidates,if_pos h,exceptionalList_length]

def word (r : Fin n) (s : Fin m) : List Bool :=
  delimit (TwinCompressedQuery.graphWord (numbered G r)) ++ TwinCompressedQuery.graphWord (numbered H s)

theorem word_eq (r : Fin n) (s : Fin m) :
    word G H r s = encodeGraphPair (query G r,query H s) := by
  rw [word,TwinCompressedQuery.graphWord_eq,TwinCompressedQuery.graphWord_eq]
  rfl

def test (r : Fin n) (oracle : List Bool → Bool) : Bool :=
  (candidates G H r).any (fun s => oracle (word G H r s))

theorem correct (r : Fin n) (oracle : List Bool → Bool)
    (good : ∀ s ∈ candidates G H r, oracle (word G H r s) = isIsomorphic (query G r,query H s)) :
    test G H r oracle = isIsomorphic (⟨n,G⟩,⟨m,H⟩) := by
  classical
  apply Bool.eq_iff_iff.mpr
  rw [test,List.any_eq_true]
  change _ ↔ decide (Nonempty (G ≃g H)) = true
  rw [decide_eq_true_eq,PartialAntipodalQuery.correct G H r]
  constructor
  · rintro ⟨s,hs,h⟩
    rw [good s hs] at h
    exact ⟨s,(mem_candidates G H r s).mp hs,of_decide_eq_true h⟩
  · rintro ⟨s,kind,h⟩
    have hs := (mem_candidates G H r s).mpr kind
    exact ⟨s,hs,(good s hs).trans (decide_eq_true h)⟩

/-- Prefer an exceptional root when one exists, so only exceptional targets
need to be tested. The empty source is decided without graph queries. -/
def chosenRoot (positive : 0 < n) : Fin n :=
  (exceptionalList G).headD ⟨0,positive⟩

theorem chosen_exceptional (positive : 0 < n) (h : (exceptional G).Nonempty) :
    chosenRoot G positive ∈ exceptional G := by
  obtain ⟨x,hx⟩ := h
  have mem := (mem_exceptionalList G x).mpr hx
  apply (mem_exceptionalList G _).mp
  unfold chosenRoot
  cases eq : exceptionalList G with
  | nil => simp [eq] at mem
  | cons a tail => simp

def decidePair (oracle : List Bool → Bool) : Bool :=
  if h : 0 < n then test G H (chosenRoot G h) oracle else decide (m = 0)

theorem decidePair_correct (oracle : List Bool → Bool)
    (good : ∀ z, oracle (encodeGraphPair z) = isIsomorphic z) :
    decidePair G H oracle = isIsomorphic (⟨n,G⟩,⟨m,H⟩) := by
  classical
  by_cases pos : 0 < n
  · rw [decidePair,dif_pos pos]
    exact correct G H _ oracle (fun s _ => (congrArg oracle (word_eq G H _ s)).trans (good _))
  · have z : n = 0 := by omega
    subst n
    rw [decidePair,dif_neg pos]
    apply Bool.eq_iff_iff.mpr
    simp only [isIsomorphic,decide_eq_true_eq]
    constructor
    · rintro rfl
      exact ⟨⟨Equiv.refl _,fun {x} => Fin.elim0 x⟩⟩
    · rintro ⟨e⟩
      simpa using (Fintype.card_congr e.toEquiv).symm

instance (r : Fin n) : DecidableRel (query G r).graph.Adj :=
  inferInstanceAs (DecidableRel (numbered G r).Adj)

instance (r : Fin n) : DecidableRel (code G r).Adj :=
  inferInstanceAs (DecidableRel (PaletteEncoding.palette ((system G).Slice r)
    (fun x => (system G).marked x.val)).Adj)

/-- Every produced ordinary-GI query has no complementary closed rows. -/
theorem query_no_opposites (r : Fin n) (u v : Fin (query G r).n) :
    ¬ LiftAntipodes.Opposite (query G r).graph u v := by
  intro h
  exact PaletteNoOpposites.no_opposite _ _ _ _
    (LiftRecognition.opposite_map (query G r).graph (code G r) (iso G r) h)

/-- It suffices for the oracle to be correct on graphs with no complementary rows. -/
theorem decidePair_correct_of_no_opposites (oracle : List Bool → Bool)
    (good : ∀ (A B : FiniteGraph) [DecidableRel A.graph.Adj] [DecidableRel B.graph.Adj],
      (∀ u v, ¬ LiftAntipodes.Opposite A.graph u v) →
      (∀ u v, ¬ LiftAntipodes.Opposite B.graph u v) →
      oracle (encodeGraphPair (A,B)) = isIsomorphic (A,B)) :
    decidePair G H oracle = isIsomorphic (⟨n,G⟩,⟨m,H⟩) := by
  classical
  by_cases pos : 0 < n
  · rw [decidePair,dif_pos pos]
    apply correct G H _ oracle
    intro s _hs
    rw [word_eq]
    exact good (query G _) (query H s) (query_no_opposites G _) (query_no_opposites H s)
  · have z : n = 0 := by omega
    subst n
    rw [decidePair,dif_neg pos]
    apply Bool.eq_iff_iff.mpr
    simp only [isIsomorphic,decide_eq_true_eq]
    constructor
    · rintro rfl
      exact ⟨⟨Equiv.refl _,fun {x} => Fin.elim0 x⟩⟩
    · rintro ⟨e⟩
      simpa using (Fintype.card_congr e.toEquiv).symm

end GraphIsoResearch.PartialQueryOracle
