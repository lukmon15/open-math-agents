import Encoding
import MachineColorQueries
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Num.Lemmas

namespace GraphIsoResearch.OrdinaryQueries

open OMA.S_wpc_graph_isomorphism_in_p MachineColorQueries Computability

variable {n : ℕ}

private abbrev order (c : Fin n → Fin (n+1)) := n + ∑ v, (2 + (c v).val)

/-- Number the roots first, then the leaves in blocks indexed by their root. -/
def indices (c : Fin n → Fin (n+1)) : Vertex c ≃ Fin (order c) :=
  ((Equiv.refl (Fin n)).sumCongr finSigmaFinEquiv).trans finSumFinEquiv

def ordinary (G : SimpleGraph (Fin n)) (c : Fin n → Fin (n+1)) : FiniteGraph :=
  ⟨order c, (gadget G c).comap (indices c).symm⟩

def ordinary_iso (G : SimpleGraph (Fin n)) (c : Fin n → Fin (n+1)) :
    (ordinary G c).graph ≃g gadget G c :=
  SimpleGraph.Iso.comap (indices c).symm (gadget G c)

theorem query_correct (G H : SimpleGraph (Fin n)) (c d : Fin n → Fin (n+1)) :
    Nonempty ((ordinary G c).graph ≃g (ordinary H d).graph) ↔
      ∃ f : G ≃g H, ∀ v, c v = d (f v) := by
  rw [← gadget_iso_iff_same_order]
  let e := ordinary_iso G c
  let f := ordinary_iso H d
  exact ⟨fun ⟨g⟩ => ⟨(e.symm.trans g).trans f⟩, fun ⟨g⟩ => ⟨(e.trans g).trans f.symm⟩⟩

theorem order_le (G : SimpleGraph (Fin n)) (c : Fin n → Fin (n+1)) :
    (ordinary G c).n ≤ n * (n + 3) := by
  simpa [ordinary, order, Vertex, Leaves] using gadget_vertex_count_le c

private theorem header_le (k : ℕ) : (encodeNat k).length ≤ k := by
  have h : ∀ p : PosNum, (encodePosNum p).length ≤ (p : ℕ) := by
    intro p
    induction p with
    | one => decide
    | bit0 p ih =>
      rw [encodePosNum, List.length_cons, PosNum.cast_bit0]
      have hp := PosNum.to_nat_pos p
      omega
    | bit1 p ih =>
      rw [encodePosNum, List.length_cons, PosNum.cast_bit1]
      omega
  have g : ∀ q : Num, (encodeNum q).length ≤ (q : ℕ) := by
    rintro (_|p)
    · decide
    · exact h p
  simpa [encodeNat, Num.to_of_nat] using g (k : Num)

/-- A pinned extension query stays polynomial even after writing the official
self-delimiting pair of adjacency matrices, including its numeric headers. -/
theorem query_bits_le (G H : SimpleGraph (Fin n)) (c d : Fin n → Fin (n+1)) :
    let B := n * (n+3)
    (encodeGraphPair (ordinary G c, ordinary H d)).length ≤ 3 * B^2 + 6 * B + 4 := by
  dsimp only
  rw [encodeGraphPair_length]
  simp only
  have hc := order_le G c
  have hd := order_le H d
  have bc := Nat.pow_le_pow_left hc 2
  have bd := Nat.pow_le_pow_left hd 2
  have h₁ := (header_le (ordinary G c).n).trans hc
  have h₂ := (header_le (ordinary H d).n).trans hd
  omega

end GraphIsoResearch.OrdinaryQueries
