import OMAStatements.S_mo_495190
import Mathlib

/-! MathOverflow 495190 (https://mathoverflow.net/questions/495190).
In a cyclic group of prime power order, the nongenerators form one proper
subgroup. Apply this to the prime factors of the least positive generator
representative: one prime factor still generates. This proves the bounded
prime requirement, not just Dirichlet's unbounded version, when the totient
is a power of two. What remains are the odd and even mixed-totient moduli.
Formalization by @AndrewG179 (OpenAI assistant); bounded sanity check by iw-5. -/

namespace OMA.R_mo_495190_R1

def H1 : Prop := ∀ p k : ℕ, p.Prime → Odd p → 0 < k →
  (¬ ∃ t : ℕ, (p^k).totient = 2^(t+1)) →
  ∃ q : ℕ, q.Prime ∧ q < p^k ∧ orderOf (q : ZMod (p^k)) = (p^k).totient

def H2 : Prop := ∀ p k : ℕ, p.Prime → Odd p → 0 < k →
  (¬ ∃ t : ℕ, (2*p^k).totient = 2^(t+1)) →
  ∃ q : ℕ, q.Prime ∧ q < 2*p^k ∧ orderOf (q : ZMod (2*p^k)) = (2*p^k).totient

theorem prime_factor_detect {n a e : ℕ} (ha : 0 < a)
    (h : (a : ZMod n)^e ≠ 1) : ∃ q : ℕ, q.Prime ∧ q ∣ a ∧ (q : ZMod n)^e ≠ 1 := by
  induction a using Nat.recOnMul with
  | zero => omega
  | one => simp at h
  | prime p hp => exact ⟨p,hp,dvd_rfl,h⟩
  | mul a b ia ib =>
    rw [Nat.cast_mul, mul_pow] at h
    by_cases h1 : (a : ZMod n)^e = 1
    · obtain ⟨q,hq,hd,hn⟩ := ib (Nat.pos_of_mul_pos_left ha) (by simpa [h1] using h)
      exact ⟨q,hq,dvd_mul_of_dvd_right hd _,hn⟩
    · obtain ⟨q,hq,hd,hn⟩ := ia (Nat.pos_of_mul_pos_right ha) h1
      exact ⟨q,hq,dvd_mul_of_dvd_left hd _,hn⟩

theorem extract_prime (n t : ℕ) [NeZero n] (hn : 1 < n)
    (hc : IsCyclic (ZMod n)ˣ) (ht : n.totient = 2^(t+1)) :
    ∃ q : ℕ, q.Prime ∧ q < n ∧ orderOf (q : ZMod n) = n.totient := by
  obtain ⟨u,hu⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp hc
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient] at hu
  let a := (u : ZMod n).val
  have ea : (a : ZMod n) = u := ZMod.natCast_zmod_val _
  have cop := (ZMod.isUnit_iff_coprime a n).mp (ea ▸ u.isUnit)
  have ha : 0 < a := by
    by_contra! h
    have hzero : a = 0 := by omega
    have hone : n = 1 := by simpa [hzero] using cop
    omega
  have ho : orderOf (a : ZMod n) = n.totient := by rw [ea, orderOf_units,hu]
  have hneq : (a : ZMod n) ^ (2^t) ≠ 1 := by
    intro h
    have H := orderOf_dvd_of_pow_eq_one h
    rw [ho,ht] at H
    have := Nat.le_of_dvd (by positivity : 0 < 2^t) H
    rw [pow_succ] at this
    have : 0 < 2^t := by positivity
    omega
  obtain ⟨q,hq,hd,hh⟩ := prime_factor_detect ha hneq
  have hqn := cop.coprime_dvd_left hd
  have he : (q : ZMod n) ^ (2^(t+1)) = 1 := by
    rw [← ht]
    simpa using (ZMod.natCast_eq_natCast_iff _ _ n).2 (Nat.ModEq.pow_totient hqn)
  exact ⟨q,hq,lt_of_le_of_lt (Nat.le_of_dvd ha hd) (ZMod.val_lt _), by rw [ht]; exact orderOf_eq_prime_pow hh he⟩

theorem main : H1 → H2 → type_of% @OMA.S_mo_495190.main := by
  intro h1 h2 n h
  rcases h with rfl | ⟨p,k,hp,hodd,hk,rfl|rfl⟩
  · refine ⟨3, by decide, by decide, ?_⟩
    have h : orderOf (3 : ZMod 4) = 2^(0+1) := orderOf_eq_prime_pow (by decide) (by decide)
    rw [show Nat.totient 4 = 2^(0+1) by decide]; exact h
  · by_cases H : ∃ t : ℕ, (p^k).totient = 2^(t+1)
    · obtain ⟨t,ht⟩ := H
      have hn := Nat.one_lt_pow hk.ne' hp.one_lt
      have : NeZero (p^k) := ⟨by omega⟩
      exact extract_prime _ t hn (ZMod.isCyclic_units_of_prime_pow p hp (by obtain ⟨v,hv⟩ := hodd; omega) k) ht
    · exact h1 p k hp hodd hk H
  · by_cases H : ∃ t : ℕ, (2*p^k).totient = 2^(t+1)
    · obtain ⟨t,ht⟩ := H
      have hn := Nat.one_lt_pow hk.ne' hp.one_lt
      have : NeZero (2*p^k) := ⟨by omega⟩
      apply extract_prime _ t (by omega) _ ht
      exact (ZMod.isCyclic_units_two_mul_iff_of_odd _ hodd.pow).mpr
        (ZMod.isCyclic_units_of_prime_pow p hp (by obtain ⟨v,hv⟩ := hodd; omega) k)
    · exact h2 p k hp hodd hk H

end OMA.R_mo_495190_R1
