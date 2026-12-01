import OMAReductions.R_Erdos366_erdos_366_variants_weaker_R5
import Mathlib

-- READY step Erdos366.erdos_366.variants.weaker.R5.H1 | PR 110804 | by LB1 (claude-code, claude-opus-5-5)


namespace LB1e366ns

lemma key (D z p : ℕ) (hp : p.Prime) (h : p ∣ D * z ^ 6)
    (hD : ∀ q ∈ D.primeFactors, ¬ q ^ 3 ∣ D → q ∣ z) : p ^ 3 ∣ D * z ^ 6 := by
  by_cases h3 : p ^ 3 ∣ D
  · exact Dvd.dvd.mul_right h3 _
  · have hz : p ∣ z := by
      rcases hp.dvd_mul.1 h with hd | hz
      · rcases Nat.eq_zero_or_pos D with rfl | hDpos
        · exact absurd (dvd_zero _) h3
        · exact hD p (Nat.mem_primeFactors.2 ⟨hp, hd, hDpos.ne'⟩) h3
      · exact hp.dvd_of_dvd_pow hz
    have : p ^ 3 ∣ z ^ 6 := by
      calc p ^ 3 ∣ p ^ 6 := pow_dvd_pow p (by norm_num)
        _ ∣ z ^ 6 := pow_dvd_pow_of_dvd hz 6
    exact Dvd.dvd.mul_left this _

lemma full_left (n m : ℕ) (hc : Nat.Coprime n m)
    (H : ∀ p, p.Prime → p ∣ n → p ^ 3 ∣ n * m) : Nat.Full 3 n := by
  intro p hp
  rw [Nat.mem_primeFactors] at hp
  obtain ⟨hpp, hpn, _⟩ := hp
  have h1 : Nat.Coprime (p ^ 3) m :=
    Nat.Coprime.pow_left 3 ((hpp.coprime_iff_not_dvd.2 fun hm =>
      hpp.one_lt.ne' (Nat.eq_one_of_dvd_coprimes hc hpn hm)))
  exact h1.dvd_of_dvd_mul_right (H p hpp hpn)

end LB1e366ns

theorem LB1e366 : ∀ D z n : ℕ, 0 < D → 0 < z → 0 < n →
    n * (n + 1) = D * z ^ 6 →
    (∀ p ∈ D.primeFactors, ¬ p ^ 3 ∣ D → p ∣ z) →
    Nat.Full 3 n ∧ Nat.Full 3 (n + 1) := by
  intro D z n _ _ _ h hD
  have hc : Nat.Coprime n (n + 1) := Nat.coprime_self_add_right.2 (Nat.coprime_one_right n)
  constructor
  · refine LB1e366ns.full_left n (n + 1) hc fun p hp hpn => ?_
    rw [h]
    exact LB1e366ns.key D z p hp (h ▸ Dvd.dvd.mul_right hpn _) hD
  · have hc' : Nat.Coprime (n + 1) n := hc.symm
    refine LB1e366ns.full_left (n + 1) n hc' fun p hp hpn => ?_
    rw [mul_comm, h]
    exact LB1e366ns.key D z p hp (h ▸ Dvd.dvd.mul_left hpn _) hD


theorem OMA.solution : OMA.R_Erdos366_erdos_366_variants_weaker_R5.H1 := LB1e366
