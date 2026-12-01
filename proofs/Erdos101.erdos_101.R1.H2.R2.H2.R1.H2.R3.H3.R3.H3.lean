import OMAReductions.R_Erdos101_erdos_101_R1_H2_R2_H2_R1_H2_R3_H3_R3
import Mathlib

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R2_H2_R1_H2_R3_H3_R3.H3 := by
  intro F
  rw [MvPolynomial.totalDegree]
  refine Finset.sup_le ?_
  intro m hm
  have hne : MvPolynomial.coeff m (MvPolynomial.pderiv 0 F) ≠ 0 :=
    (MvPolynomial.mem_support_iff).mp hm
  rw [MvPolynomial.coeff_pderiv] at hne
  have hcoeff : MvPolynomial.coeff (m + Finsupp.single 0 1) F ≠ 0 :=
    (mul_ne_zero_iff.mp hne).1
  have hmem : m + Finsupp.single 0 1 ∈ F.support :=
    (MvPolynomial.mem_support_iff).mpr hcoeff
  have hsum : ((m + Finsupp.single 0 1).sum fun _ e => e) =
      (m.sum fun _ e => e) + 1 := by
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
      Finsupp.sum_single_index (by simp)]
  have hle := MvPolynomial.le_totalDegree hmem
  rw [hsum] at hle
  exact Nat.le_of_succ_le (by simpa [Nat.succ_eq_add_one] using hle)
