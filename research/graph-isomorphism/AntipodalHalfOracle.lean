import AntipodalHalfQuery
import TwinCompressedQuery

namespace GraphIsoResearch.AntipodalHalfOracle

open OMA.S_wpc_graph_isomorphism_in_p AntipodalHalfQuery LiftAntipodes

variable {n m : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

def number (r : Fin n) := ((closedNeighbors G r).orderIsoOfFin rfl).toEquiv

def numbered (r : Fin n) : SimpleGraph (Fin (closedNeighbors G r).card) :=
  (subgraph G r).comap (number G r)

instance (r : Fin n) : DecidableRel (numbered G r).Adj :=
  fun x y => inferInstanceAs (Decidable (G.Adj (number G r x).val (number G r y).val))

def query (r : Fin n) : FiniteGraph := ⟨_,numbered G r⟩

def iso (r : Fin n) : (query G r).graph ≃g subgraph G r := SimpleGraph.Iso.comap _ _

theorem query_size (p : Pairing G) (r : Fin n) : (query G r).n * 2 = n := by
  simpa only [query, Half, Fintype.card_coe, Fintype.card_fin] using p.half_order r

variable (H : SimpleGraph (Fin m)) [DecidableRel H.Adj]

def word (r : Fin n) (s : Fin m) : List Bool :=
  delimit (TwinCompressedQuery.graphWord (numbered G r)) ++ TwinCompressedQuery.graphWord (numbered H s)

theorem word_correct (r : Fin n) (s : Fin m) :
    word G H r s = encodeGraphPair (query G r,query H s) := by
  rw [word,TwinCompressedQuery.graphWord_eq,TwinCompressedQuery.graphWord_eq]
  rfl

/-- One query for each target root and one fixed source root. If the source
is empty, equality of the orders decides the instance directly. -/
def test (oracle : List Bool → Bool) : Bool :=
  if pos : 0 < n then (List.finRange m).any (fun s => oracle (word G H ⟨0,pos⟩ s))
  else decide (m = 0)

theorem correct (p : Pairing G) (q : Pairing H) (oracle : List Bool → Bool)
    (good : ∀ r s, oracle (word G H r s) = isIsomorphic (query G r,query H s)) :
    test G H oracle = isIsomorphic (⟨n,G⟩,⟨m,H⟩) := by
  classical
  apply Bool.eq_iff_iff.mpr
  simp only [isIsomorphic,decide_eq_true_eq]
  by_cases pos : 0 < n
  · rw [test,dif_pos pos,List.any_eq_true]
    simp only [List.mem_finRange,true_and,good,isIsomorphic,decide_eq_true_eq]
    rw [p.correct H q ⟨0,pos⟩]
    apply exists_congr
    intro s
    exact ⟨fun ⟨e⟩ => ⟨(iso G _).symm.trans (e.trans (iso H _))⟩,
      fun ⟨e⟩ => ⟨(iso G _).trans (e.trans (iso H _).symm)⟩⟩
  · have z : n = 0 := by omega
    subst n
    rw [test,dif_neg pos,decide_eq_true_eq]
    constructor
    · rintro rfl
      exact ⟨⟨Equiv.refl _,fun {x} => Fin.elim0 x⟩⟩
    · rintro ⟨e⟩
      simpa using (Fintype.card_congr e.toEquiv).symm

end GraphIsoResearch.AntipodalHalfOracle
