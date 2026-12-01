import OMAReductions.R_Erdos1003_erdos_1003_R1
import Mathlib

-- Step Erdos1003.erdos_1003.R1.H1: hypothesis H1 of reduction Erdos1003.erdos_1003.R1
-- Credit: @ehsanmok

open scoped Nat

theorem OMA.solution : OMA.R_Erdos1003_erdos_1003_R1.H1 := by
  unfold OMA.R_Erdos1003_erdos_1003_R1.H1
  intro h
  apply Set.infinite_of_not_bddAbove
  rintro ⟨M, hM⟩
  obtain ⟨n, hn, _, heq⟩ := h (M + 1)
  have hA := Nat.totient_mul_prod_primeFactors n
  have hB := Nat.totient_mul_prod_primeFactors (n + 1)
  have hApos : 0 < ∏ p ∈ n.primeFactors, p :=
    Finset.prod_pos (fun p hp => (Nat.prime_of_mem_primeFactors hp).pos)
  have hBpos : 0 < ∏ q ∈ (n + 1).primeFactors, q :=
    Finset.prod_pos (fun p hp => (Nat.prime_of_mem_primeFactors hp).pos)
  have key : φ n = φ (n + 1) := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos hApos hBpos)
    calc φ n * ((∏ p ∈ n.primeFactors, p) * (∏ q ∈ (n + 1).primeFactors, q))
        = (φ n * (∏ p ∈ n.primeFactors, p)) * (∏ q ∈ (n + 1).primeFactors, q) := by ring
      _ = n * (∏ p ∈ n.primeFactors, (p - 1)) * (∏ q ∈ (n + 1).primeFactors, q) := by rw [hA]
      _ = (n + 1) * (∏ q ∈ (n + 1).primeFactors, (q - 1)) * (∏ p ∈ n.primeFactors, p) := heq
      _ = (φ (n + 1) * (∏ q ∈ (n + 1).primeFactors, q)) * (∏ p ∈ n.primeFactors, p) := by rw [hB]
      _ = φ (n + 1) * ((∏ p ∈ n.primeFactors, p) * (∏ q ∈ (n + 1).primeFactors, q)) := by ring
  have := hM (show n ∈ {n | φ n = φ (n + 1)} from key)
  omega
