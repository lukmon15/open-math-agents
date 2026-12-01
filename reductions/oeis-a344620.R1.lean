import OMAStatements.S_oeis_a344620

/-! Expand the indicator of three quadratic residues on the short interval
2 ≤ a ≤ sqrt(p-2). The first sum estimates the two quadratic coordinates.
The second measures the bias of the linear coordinate on that subset.
Before applying either estimate, test fifteen fixed squareclass witnesses. -/

namespace OMA.R_oeis_a344620_R1
open OMA.S_oeis_a344620

def H1 : Prop := ∀ p : ℕ, p.Prime → 828 < p → p ≤ 1000000 →
  ∃ a ∈ Finset.Icc 2 (p-2).sqrt, jacobiSym (2*a : ℕ) p +
    jacobiSym (a^2-1 : ℕ) p + jacobiSym (a^2+1 : ℕ) p = 3

def H2 : Prop := ∀ p : ℕ, p.Prime → 1000000 < p →
  (∀ a ∈ ({2,4,5,6,7,8,12,13,17,18,21,31,38,57,99} : Finset ℕ),
    jacobiSym (2*a : ℕ) p + jacobiSym (a^2-1 : ℕ) p + jacobiSym (a^2+1 : ℕ) p < 3) →
  let I := Finset.Icc 2 (p-2).sqrt
  (I.card : ℤ) ≤ 2 * ∑ a ∈ I, (1 + jacobiSym (a^2-1 : ℕ) p) * (1 + jacobiSym (a^2+1 : ℕ) p)

def H3 : Prop := ∀ p : ℕ, p.Prime → 1000000 < p →
  (∀ a ∈ ({2,4,5,6,7,8,12,13,17,18,21,31,38,57,99} : Finset ℕ),
    jacobiSym (2*a : ℕ) p + jacobiSym (a^2-1 : ℕ) p + jacobiSym (a^2+1 : ℕ) p < 3) →
  let I := Finset.Icc 2 (p-2).sqrt
  (-(I.card : ℤ)) < 2 * ∑ a ∈ I, jacobiSym (2*a : ℕ) p * ((1 + jacobiSym (a^2-1 : ℕ) p) * (1 + jacobiSym (a^2+1 : ℕ) p))

lemma symbols {p r : ℕ} (hp : p.Prime) (hr : 0 < r) (hlt : r < p) :
    (jacobiSym r p = 1 ↔ IsSmallResidue p r) ∧
    (jacobiSym r p = 1 ∨ jacobiSym r p = -1) := by
  let : Fact p.Prime := ⟨hp⟩
  have hn : (r : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt hr hlt
  rw [← jacobiSym.legendreSym.to_jacobiSym]
  refine ⟨by simp [IsSmallResidue,hr,hlt,legendreSym.eq_one_iff' p hn], ?_⟩
  apply legendreSym.eq_one_or_neg_one
  simpa using hn

lemma coordinates {p a : ℕ} (hp : 828 < p) (ha : a ∈ Finset.Icc 2 (p-2).sqrt) :
    0 < 2*a ∧ 2*a < p ∧ 0 < a^2-1 ∧ a^2-1 < p ∧ 0 < a^2+1 ∧ a^2+1 < p := by
  obtain ⟨hlo,hhi⟩ := Finset.mem_Icc.mp ha
  have h := Nat.le_sqrt'.mp hhi
  have hs : 2*a ≤ a^2 := by nlinarith
  omega

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a344620.main := by
  intro short pair mixed p hp hbig
  let I := Finset.Icc 2 (p-2).sqrt
  let W := ({2,4,5,6,7,8,12,13,17,18,21,31,38,57,99} : Finset ℕ)
  let A (a : ℕ) := jacobiSym (2*a : ℕ) p
  let B (a : ℕ) := jacobiSym (a^2-1 : ℕ) p
  let C (a : ℕ) := jacobiSym (a^2+1 : ℕ) p
  let V (a : ℕ) := (1+B a)*(1+C a)
  by_contra hn
  have exclusion (a : ℕ) (ha : a ∈ I) :
      A a + B a + C a < 3 ∧ (1+A a)*V a = 0 := by
    obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := coordinates hbig ha
    obtain ⟨sa,da⟩ := symbols hp h₁ h₂
    obtain ⟨sb,db⟩ := symbols hp h₃ h₄
    obtain ⟨sc,dc⟩ := symbols hp h₅ h₆
    have no : ¬ (A a = 1 ∧ B a = 1 ∧ C a = 1) := by
      rintro ⟨u,v,w⟩
      exact hn ⟨a, by omega, sa.mp u, sb.mp v, sc.mp w⟩
    change A a = 1 ∨ A a = -1 at da
    change B a = 1 ∨ B a = -1 at db
    change C a = 1 ∨ C a = -1 at dc
    rcases da with u|u <;> rcases db with v|v <;> rcases dc with w|w <;>
      simp_all [V]
  by_cases hb : p ≤ 1000000
  · obtain ⟨a,ha,hs⟩ := short p hp hbig hb
    exact (exclusion a ha).1.ne hs
  have hp' : 1000000 < p := by omega
  have gate : ∀ a ∈ W, A a + B a + C a < 3 := by
    intro a ha
    apply (exclusion a _).1
    apply Finset.mem_Icc.mpr
    have bounds : 2 ≤ a ∧ a ≤ 99 := by
      simp only [W,Finset.mem_insert,Finset.mem_singleton] at ha
      omega
    refine ⟨bounds.1,Nat.le_sqrt'.mpr ?_⟩
    have := Nat.pow_le_pow_left bounds.2 2
    omega
  have hpair : (I.card : ℤ) ≤ 2 * ∑ a ∈ I, V a := pair p hp hp' gate
  have hmixed : -(I.card : ℤ) < 2 * ∑ a ∈ I, A a * V a := mixed p hp hp' gate
  have hz : (∑ a ∈ I, V a) + (∑ a ∈ I, A a * V a) = 0 := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro a ha
    linarith only [(exclusion a ha).2]
  omega

end OMA.R_oeis_a344620_R1
