import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R3_H1_R1_H2_R3
import Mathlib

/-!
# Proof of `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H2.R1.H1.R3.H1.R1.H2.R3.H1`

Rewrites the unitary perfect condition as the full unitary-divisor sum identity
`∑ d ∈ n.divisors.filter (fun d => d.Coprime (n / d)), d = 2 * n`.
-/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R3_H1_R1_H2_R3.H1 := by
  intro n hup
  have hn_pos : 0 < n := hup.2
  have hn_ne : n ≠ 0 := hn_pos.ne'
  refine ⟨hn_pos, ?_⟩
  have hset : n.divisors.filter (fun d => d.Coprime (n / d)) =
      insert n (Erdos1052.properUnitaryDivisors n) := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_insert,
      Erdos1052.properUnitaryDivisors, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨hdvd, _⟩, hcop⟩
      have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdvd hn_pos
      have hd_le : d ≤ n := Nat.le_of_dvd hn_pos hdvd
      by_cases hdn : d = n
      · left; exact hdn
      · right; exact ⟨⟨hd_pos, lt_of_le_of_ne hd_le hdn⟩, hdvd, hcop⟩
    · rintro (hdn | ⟨⟨_, _⟩, hdvd, hcop⟩)
      · rw [hdn]
        refine ⟨⟨dvd_refl n, hn_ne⟩, ?_⟩
        rw [Nat.div_self hn_pos]
        exact Nat.coprime_one_right n
      · exact ⟨⟨hdvd, hn_ne⟩, hcop⟩
  have hn_not : n ∉ Erdos1052.properUnitaryDivisors n := by
    simp [Erdos1052.properUnitaryDivisors]
  rw [hset, Finset.sum_insert hn_not, hup.1]
  ring
