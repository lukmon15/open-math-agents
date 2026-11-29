import TwinRankCompression
import Encoding
import Mathlib.Data.List.Dedup
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Algebra.BigOperators.Fin

/-! Deterministic numbering and ordinary graph words for twin rank compression. -/

namespace GraphIsoResearch.TwinCompressedQuery

open OMA.S_wpc_graph_isomorphism_in_p
open TrueTwinQuotient TwinRankCompression TwinWeightRanks

variable {n m : ℕ}
variable (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

/-- Stable list order obtained by deduplicating actual rows of the input. -/
def rows : List (RowClass G) :=
  ((List.finRange n).map (rowClass G)).dedup

theorem rows_nodup : (rows G).Nodup := List.nodup_dedup _

theorem rows_complete (c : RowClass G) : c ∈ rows G := by
  obtain ⟨v, rfl⟩ := row_surj G c
  exact List.mem_dedup.mpr (List.mem_map.mpr ⟨v, List.mem_finRange v, rfl⟩)

def rowNumbering : Fin (rows G).length ≃ RowClass G :=
  List.Nodup.getEquivOfForallMemList (rows G) (rows_nodup G) (rows_complete G)

def numberedOrder : ℕ :=
  ∑ i : Fin (rows G).length, copies G (rowNumbering G i)

def number : Fin (numberedOrder G) ≃ Vertex G :=
  finSigmaFinEquiv.symm.trans
    (Equiv.sigmaCongrLeft (β := fun c => Fin (copies G c)) (rowNumbering G))

theorem numberedOrder_eq_card : numberedOrder G = Fintype.card (Vertex G) := by
  simpa only [Fintype.card_fin] using Fintype.card_congr (number G)

theorem order_le : numberedOrder G ≤ n := by
  rw [numberedOrder_eq_card]
  simpa using TwinRankCompression.order_le G

theorem numbered_savings_one (c : RowClass G) :
    numberedOrder G ≤ n - (weight G c - copies G c) := by
  rw [numberedOrder_eq_card, TwinRankCompression.order]
  have h := sum_rank_le_one (weight G) (positive G) c
  rw [total_weight G, Fintype.card_fin] at h
  exact h

theorem numbered_savings_two {c d : RowClass G} (different : c ≠ d) :
    numberedOrder G ≤ n - ((weight G c - copies G c) + (weight G d - copies G d)) := by
  rw [numberedOrder_eq_card, TwinRankCompression.order]
  have h := sum_rank_le_two (weight G) (positive G) different
  rw [total_weight G, Fintype.card_fin] at h
  exact h

def numbered : SimpleGraph (Fin (numberedOrder G)) :=
  (graph G).comap (number G)

instance : DecidableRel (numbered G).Adj :=
  fun u v => inferInstanceAs (Decidable ((graph G).Adj (number G u) (number G v)))

def numberedIso : numbered G ≃g graph G := SimpleGraph.Iso.comap (number G) (graph G)

def query : FiniteGraph := ⟨numberedOrder G, numbered G⟩

/-- The exact official single-graph word with the supplied adjacency
decider used in place of classical choice. -/
def graphWord : List Bool :=
  delimit (Computability.encodeNat n) ++
    (List.finRange n).flatMap fun u =>
      (List.finRange n).map fun v => decide (G.Adj u v)

theorem graphWord_eq : graphWord G = encodeGraph ⟨n, G⟩ := by
  classical
  unfold graphWord encodeGraph adjBits
  apply congrArg (List.append (delimit (Computability.encodeNat n)))
  apply List.flatMap_congr
  intro u _
  apply List.map_congr_left
  intro v _
  exact decide_eq_decide.mpr Iff.rfl

variable (H : SimpleGraph (Fin m)) [DecidableRel H.Adj]

/-- A concrete query word for an ordinary graph-isomorphism oracle. -/
def pairWord : List Bool :=
  delimit (graphWord (numbered G)) ++ graphWord (numbered H)

theorem pairWord_eq : pairWord G H = encodeGraphPair (query G, query H) := by
  rw [pairWord, graphWord_eq, graphWord_eq]
  rfl

/-- Check the multiplicity spectra before invoking one ordinary GI query. -/
def decidePair (oracle : List Bool → Bool) : Bool :=
  decide (observed (weight G) = observed (weight H)) && oracle (pairWord G H)

theorem numbered_correct : Nonempty (G ≃g H) ↔
    observed (weight G) = observed (weight H) ∧ Nonempty (numbered G ≃g numbered H) := by
  rw [TwinRankCompression.correct G H]
  refine and_congr_right (fun _ => ?_)
  constructor
  · rintro ⟨e⟩
    exact ⟨(numberedIso G).trans (e.trans (numberedIso H).symm)⟩
  · rintro ⟨e⟩
    exact ⟨(numberedIso G).symm.trans (e.trans (numberedIso H))⟩

theorem decidePair_correct (oracle : List Bool → Bool)
    (oracleCorrect : ∀ p, oracle (encodeGraphPair p) = isIsomorphic p) :
    decidePair G H oracle = isIsomorphic (⟨n, G⟩, ⟨m, H⟩) := by
  classical
  apply Bool.eq_iff_iff.mpr
  simp only [decidePair, pairWord_eq, oracleCorrect, Bool.and_eq_true,
    decide_eq_true_eq, isIsomorphic]
  exact (numbered_correct G H).symm

end GraphIsoResearch.TwinCompressedQuery
