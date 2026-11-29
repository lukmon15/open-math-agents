import CrownPromiseMachine
import Encoding
import Mathlib.Data.Set.Finite.List

namespace GraphIsoResearch.SmallPairExceptions

open OMA.S_wpc_graph_isomorphism_in_p

def bad : Set (List Bool) :=
  {word | ∃ p : FiniteGraph × FiniteGraph,
    encodeGraphPair p = word ∧ p.1.n ≤ 10 ∧ p.2.n ≤ 10 ∧ isIsomorphic p = false}

private def headerBound := (Finset.range 11).sup (fun i => (Computability.encodeNat i).length)

theorem finite_bad : bad.Finite := by
  apply (List.finite_length_le Bool (304 + 6*headerBound)).subset
  rintro word ⟨p,rfl,hg,hh,_⟩
  change (encodeGraphPair p).length ≤ _
  rw [encodeGraphPair_length]
  have header (i : ℕ) (hi : i ≤ 10) : (Computability.encodeNat i).length ≤ headerBound :=
    Finset.le_sup (f := fun j => (Computability.encodeNat j).length)
      (Finset.mem_range.mpr (by omega : i < 11))
  have g := header p.1.n hg
  have h := header p.2.n hh
  have g2 := Nat.pow_le_pow_left hg 2
  have h2 := Nat.pow_le_pow_left hh 2
  omega

noncomputable def exceptions : Finset (List Bool) := finite_bad.toFinset

theorem mem_iff (p : FiniteGraph × FiniteGraph) :
    encodeGraphPair p ∈ exceptions ↔ p.1.n ≤ 10 ∧ p.2.n ≤ 10 ∧ isIsomorphic p = false := by
  rw [exceptions, Set.Finite.mem_toFinset]
  constructor
  · rintro ⟨q,eq,rest⟩
    exact encodeGraphPair_injective eq ▸ rest
  · exact fun h => ⟨p,rfl,h⟩

noncomputable def corrected (p : FiniteGraph × FiniteGraph) : Bool := by
  classical
  exact MachineOrderGuard.equalOrder p && decide (encodeGraphPair p ∉ exceptions)

theorem correct (g h : FiniteGraph) (cg : g.graph.Connected) (ch : h.graph.Connected)
    (dg : ∀ u, 2 * (Nat.card (g.graph.neighborSet u) + 1) = g.n)
    (dh : ∀ v, 2 * (Nat.card (h.graph.neighborSet v) + 1) = h.n)
    (fg : g.graph.CliqueFree 3) (fh : h.graph.CliqueFree 3) :
    corrected (g,h) = isIsomorphic (g,h) := by
  classical
  by_cases size : g.n = h.n
  · by_cases small : g.n ≤ 10
    · have small' : h.n ≤ 10 := size ▸ small
      cases correct : isIsomorphic (g,h) <;>
        simp [corrected, MachineOrderGuard.equalOrder, mem_iff, small', size, correct]
    · have large : 10 < g.n := by omega
      have eq := CrownPromiseMachine.equalOrder_large g h cg ch dg dh large (size ▸ large) fg fh
      simpa [corrected, mem_iff, small] using eq
  · have noIso : ¬ Nonempty (g.graph ≃g h.graph) := fun ⟨e⟩ =>
      size (by simpa using e.card_eq)
    simp [corrected,MachineOrderGuard.equalOrder,size,isIsomorphic,noIso]

end GraphIsoResearch.SmallPairExceptions
