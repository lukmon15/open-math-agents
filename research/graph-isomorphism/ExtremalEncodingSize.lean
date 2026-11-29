import Encoding
import LiftCounterMachine

namespace GraphIsoResearch.ExtremalEncodingSize

open OMA.S_wpc_graph_isomorphism_in_p

private theorem order_bound_linear_in_matrix (n : ℕ) : 2 * (n+3)^2 ≤ 4*n^2+36 := by
  have h : (2 : ℤ) * ((n : ℤ)+3)^2 ≤ 4*(n : ℤ)^2+36 := by
    nlinarith [sq_nonneg ((n : ℤ)-3)]
  exact_mod_cast h

/-- A polynomial upper bound on the encoded output length, including both
binary order headers and the asymmetric outer-pair framing. -/
theorem pair_length_bound (g h G H : FiniteGraph)
    (hg : G.n ≤ 2 * (g.n+3)^2) (hh : H.n ≤ 2 * (h.n+3)^2) :
    (encodeGraphPair (G,H)).length ≤ (4 * (encodeGraphPair (g,h)).length + 94)^2 := by
  have hg' := hg.trans (order_bound_linear_in_matrix g.n)
  have hh' := hh.trans (order_bound_linear_in_matrix h.n)
  let L := (encodeGraphPair (g,h)).length
  let A := 2*G.n + H.n
  have hl : 2*g.n^2 + h.n^2 + 4 ≤ L := by
    dsimp [L]
    rw [encodeGraphPair_length]
    dsimp
    omega
  have hA : A ≤ 4*L+92 := by dsimp [A]; omega
  have hG : G.n ≤ A := by dsimp [A]; omega
  have hH : H.n ≤ A := by dsimp [A]; omega
  have sq : 2*G.n^2 + H.n^2 ≤ A^2 := by
    calc
      2*G.n^2 + H.n^2 = (2*G.n)*G.n + H.n*H.n := by ring
      _ ≤ (2*G.n)*A + H.n*A := Nat.add_le_add
        (Nat.mul_le_mul_left _ hG) (Nat.mul_le_mul_left _ hH)
      _ = A^2 := by dsimp [A]; ring
  have headerG := LiftCounterMachine.length_encodeNat_le G.n
  have headerH := LiftCounterMachine.length_encodeNat_le H.n
  have output : (encodeGraphPair (G,H)).length ≤ A^2 + 2*A + 4 := by
    rw [encodeGraphPair_length]
    dsimp [A] at *
    omega
  have sq' : A^2 ≤ (4*L+92)^2 := Nat.pow_le_pow_left hA 2
  change (encodeGraphPair (G,H)).length ≤ (4*L+94)^2
  have hpoly : (4*L+94)^2 = (4*L+92)^2 + 4*(4*L+92) + 4 := by ring
  rw [hpoly]
  omega

end GraphIsoResearch.ExtremalEncodingSize
