import OMAReductions.R_Erdos101_erdos_101_R1_H2_R3_H2_R1_H2_R1_H3_R3

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R3_H2_R1_H2_R1_H3_R3.H3 := by
  intro F
  have hmono : ∀ {f g : Fin 2 →₀ ℕ}, f ≤ g →
      f.sum (fun _ e => e) ≤ g.sum (fun _ e => e) := by
    intro f g hfg
    classical
    rw [Finsupp.sum, Finsupp.sum]
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finsupp.support_mono hfg)
      (fun i _ _ => Nat.zero_le _)) ?_
    exact Finset.sum_le_sum (fun i _ => (Finsupp.le_def.mp hfg) i)
  conv_lhs => rw [MvPolynomial.as_sum F]
  simp only [map_sum]
  refine MvPolynomial.totalDegree_finsetSum_le fun v hv => ?_
  rw [MvPolynomial.pderiv_monomial]
  exact le_trans (MvPolynomial.totalDegree_monomial_le _ _)
    (le_trans (hmono tsub_le_self) (MvPolynomial.le_totalDegree hv))
