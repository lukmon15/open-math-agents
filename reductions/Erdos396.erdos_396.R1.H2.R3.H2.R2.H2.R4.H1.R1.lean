import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R4

-- Reduction Erdos396.erdos_396.R1.H2.R3.H2.R2.H2.R4.H1.R1 of step Erdos396.erdos_396.R1.H2.R3.H2.R2.H2.R4.H1
-- Credit: @bennybuoy

namespace OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R4_H1_R1

open Finset

-- Every prime surviving cancellation in a window term is small.
def H1 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∃ n : ℕ, k < n ∧
    (∀ p : ℕ, p.Prime → p ≤ 2 * k → p ^ ((k + 1) ^ 2) ∣ n + 1) ∧
    ∀ i : ℕ, i ≤ k → ∀ p : ℕ, p.Prime →
      p ∣ (n - i) / Nat.gcd (n - i) (Nat.centralBinom (n - i)) → p ≤ 2 * k

-- Cancelling the whole p-part requires at least its exponent in carries.
-- Removing trailing base-p zeroes preserves the carries under doubling.
def H2 : Prop :=
  ∀ m p : ℕ, 0 < m → p.Prime → p ∣ m →
    ¬ p ∣ m / Nat.gcd m (Nat.centralBinom m) →
    let u := m / p ^ padicValNat p m
    padicValNat p m ≤ ((Ico 1 (2 * u + 1)).filter
      fun j => p ^ j ≤ 2 * (u % p ^ j)).card

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R4.H1 := by
  intro hwin hcarry k hk
  obtain ⟨n, hn, hsmall, hres⟩ := hwin k hk
  refine ⟨n, hn, hsmall, ?_⟩
  intro p hp hlarge i hi hd
  apply hcarry (n - i) p (by omega) hp hd
  intro h
  exact (Nat.not_le_of_gt hlarge) (hres i hi p hp h)

end OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R4_H1_R1
