import Mathlib

/-!
# Smallest matrix covered by two random binary matrices

Source: https://mathoverflow.net/questions/83940
Credit: @ijohanne

Trinh Huynh's revised question asks whether, with high probability, the area of
every nonempty matrix covered by both random patterns grows superlinearly in
the area of one pattern.
-/

namespace OMA.S_mo_83940

abbrev BinaryMatrix (r c : ℕ) := Fin r → Fin c → Bool

/-- Every entry of the host lies in a copy of the pattern, with rows and
columns independently selected and ordered. -/
def Covers {n r c : ℕ} (pattern : BinaryMatrix n n) (host : BinaryMatrix r c) : Prop :=
  ∀ a b, ∃ (rows : Fin n ↪ Fin r) (cols : Fin n ↪ Fin c),
    a ∈ Set.range rows ∧ b ∈ Set.range cols ∧
      ∀ i j, host (rows i) (cols j) = pattern i j

/-- Ordered pairs of patterns that both cover a nonempty host of area at most
`bound`. -/
def smallHostPairs (n bound : ℕ) : Set (BinaryMatrix n n × BinaryMatrix n n) :=
  {p | ∃ (r c : ℕ) (host : BinaryMatrix r c),
    0 < r * c ∧ r * c ≤ bound ∧ Covers p.1 host ∧ Covers p.2 host}

/-- The fraction of all independent uniform pattern pairs having a host of
area at most a fixed multiple of the pattern area tends to zero. -/
theorem main :
    ∀ C : ℕ, Filter.Tendsto
      (fun n : ℕ => ((smallHostPairs n (C * n ^ 2)).ncard : ℝ) /
        Fintype.card (BinaryMatrix n n × BinaryMatrix n n))
      Filter.atTop (nhds 0) := by
  sorry

end OMA.S_mo_83940
