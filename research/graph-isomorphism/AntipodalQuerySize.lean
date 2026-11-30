import AntipodalHalfOracle
import LiftCounterMachine

namespace GraphIsoResearch.AntipodalQuerySize

open OMA.S_wpc_graph_isomorphism_in_p AntipodalHalfQuery AntipodalHalfOracle

variable {n m : ℕ}
variable (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
variable (H : SimpleGraph (Fin m)) [DecidableRel H.Adj]

def words (r : Fin n) := (List.finRange m).map (word G H r)

theorem query_count (r : Fin n) : (words G H r).length = m := by simp [words]

theorem test_words (hn : 0 < n) (oracle : List Bool → Bool) :
    test G H oracle = (words G H ⟨0,hn⟩).any oracle := by simp [test,hn,words,Function.comp_def]

/-- Payload and binary headers of each query in terms of the original orders. -/
theorem word_bound (p : Pairing G) (q : Pairing H) (r : Fin n) (s : Fin m) :
    (word G H r s).length ≤
      2*(n/2)^2 + (m/2)^2 + 4*(n/2) + 2*(m/2) + 4 := by
  have hg : (query G r).n = n/2 := by have h := query_size G p r; omega
  have hh : (query H s).n = m/2 := by have h := query_size H q s; omega
  rw [word_correct, encodeGraphPair_length]
  simp only [hg,hh]
  have ha := LiftCounterMachine.length_encodeNat_le (n/2)
  have hb := LiftCounterMachine.length_encodeNat_le (m/2)
  omega

theorem total_bits (p : Pairing G) (q : Pairing H) (r : Fin n) :
    ((words G H r).map List.length).sum ≤
      m * (2*(n/2)^2 + (m/2)^2 + 4*(n/2) + 2*(m/2) + 4) := by
  let bound := 2*(n/2)^2 + (m/2)^2 + 4*(n/2) + 2*(m/2) + 4
  have aux (ss : List (Fin m)) :
      (ss.map (fun s => (word G H r s).length)).sum ≤ ss.length * bound := by
    induction ss with
    | nil => simp
    | cons s ss ih =>
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
      have h : (word G H r s).length ≤ bound := word_bound G H p q r s
      omega
  simpa [words,Function.comp_def,bound] using aux (List.finRange m)

end GraphIsoResearch.AntipodalQuerySize
