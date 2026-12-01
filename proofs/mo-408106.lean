import OMAStatements.S_mo_408106
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.Rat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Source: https://mathoverflow.net/questions/408106.
The earlier formal proof is credited to @Solfanbtc. -/

namespace OMA.Mo408106Proof

open Finset OMA.S_mo_408106

private def repunit : ℕ → ℕ
  | 0 => 0
  | n+1 => 4*repunit n+1

private theorem repunit_eq (n : ℕ) : repunit n = (4^n-1)/3 := by
  have h : ∀ n : ℕ, 4^n = 3*repunit n+1 := by
    intro n
    induction n with
    | zero => decide
    | succ n ih => rw [pow_succ,ih,repunit]; omega
  rw [h]
  omega

private lemma doubleIndex (p q : ℕ) : 2^p * (2*q) = 2^(p+1)*q := by
  rw [pow_succ]
  ring

private theorem reduce_bit {m : ℤ} {a : ℕ → ℤ} (ha : Satisfies m a) (p q : ℕ) :
    a (2^p*(2*q+1)) = ((p : ℤ)+1)*m*a (2^p*q) - a (2^(p+1)*q) := by
  induction p generalizing q with
  | zero => simpa using ha.2.1 q
  | succ p ih =>
    rw [ha.2.2]
    have hh := ih (2*q)
    rw [show 2*(2*q)+1=4*q+1 by omega, doubleIndex, doubleIndex] at hh
    rw [hh]
    push_cast
    ring

private theorem repunit_step {m : ℤ} {a : ℕ → ℤ} (ha : Satisfies m a) (n p : ℕ) :
    a (2^p * repunit (n+1)) =
      ((p : ℤ)+1)*m*a (2^(p+1)*repunit n) - a (2^(p+2)*repunit n) := by
  rw [repunit, show 4*repunit n+1=2*(2*repunit n)+1 by omega, reduce_bit ha,
    doubleIndex, doubleIndex]

private theorem asc_head (a k : ℕ) :
    a.ascFactorial (k+1) = a*(a+1).ascFactorial k := by
  rw [Nat.ascFactorial_succ, Nat.succ_ascFactorial]

private def term (m : ℤ) (n p j : ℕ) : ℤ :=
  (-1 : ℤ)^j * m^(n-j) * (n.choose j : ℤ) *
    ((p+j+1).ascFactorial (n-j) : ℤ)

private theorem term_out (m : ℤ) (n p j : ℕ) (h : n < j) : term m n p j = 0 := by
  simp [term, Nat.choose_eq_zero_of_lt h]

private theorem term_top (m : ℤ) (n p : ℕ) : term m n p n = (-1 : ℤ)^n := by
  simp [term]

private theorem term_head (m : ℤ) (n p : ℕ) :
    term m (n+1) p 0 = ((p : ℤ)+1)*m*term m n (p+1) 0 := by
  simp [term, pow_succ, asc_head]
  ring

private theorem term_middle (m : ℤ) (n p k : ℕ) (hk : k ≤ n) :
    term m (n+1) p (k+1) =
      ((p : ℤ)+1)*m*term m n (p+1) (k+1) - term m n (p+2) k := by
  by_cases hk' : k < n
  · let d := n-(k+1)
    have h₁ : n+1-(k+1)=d+1 := by dsimp [d]; omega
    have h₂ : n-k=d+1 := by dsimp [d]; omega
    have ha : (p+(k+1)+1).ascFactorial (d+1) =
        (p+k+2)*(p+1+(k+1)+1).ascFactorial d := by
      rw [asc_head, show p+(k+1)+1=p+k+2 by omega,
        show p+k+2+1=p+1+(k+1)+1 by omega]
    have hb : (p+2+k+1).ascFactorial (d+1) =
        (p+n+2)*(p+1+(k+1)+1).ascFactorial d := by
      rw [Nat.ascFactorial_succ]
      have hd : p+2+k+1+d=p+n+2 := by dsimp [d]; omega
      rw [hd, show p+2+k+1=p+1+(k+1)+1 by omega]
    have hchooseNat := Nat.choose_succ_right_eq n k
    have hchoose :
        (n.choose (k+1) : ℤ)*((k : ℤ)+1) = (n.choose k : ℤ)*((n : ℤ)-k) := by
      exact_mod_cast hchooseNat
    unfold term
    simp only [h₁,h₂,ha,hb,pow_succ m d,pow_succ (-1 : ℤ) k,Nat.choose_succ_succ]
    push_cast
    linear_combination -((-1 : ℤ)^k*m^d*m*
      ((p+1+(k+1)+1).ascFactorial d : ℤ))*hchoose
  · have he : k=n := by omega
    subst k
    rw [term_top, term_top, term_out _ _ _ _ (Nat.lt_succ_self _), mul_zero, zero_sub]
    rw [pow_succ]
    ring

private def closed (m : ℤ) (n p : ℕ) : ℤ :=
  ∑ j ∈ range (n+1), term m n p j

private theorem closed_step (m : ℤ) (n p : ℕ) :
    closed m (n+1) p = ((p : ℤ)+1)*m*closed m n (p+1) - closed m n (p+2) := by
  unfold closed
  rw [sum_range_succ' (fun j => term m (n+1) p j) (n+1), term_head]
  rw [sum_congr rfl (fun j hj => term_middle m n p j (Nat.lt_succ_iff.1 (mem_range.1 hj))),
    sum_sub_distrib, ← mul_sum]
  have hg :
      (∑ j ∈ range (n+1), term m n (p+1) (j+1)) + term m n (p+1) 0 =
        ∑ j ∈ range (n+1), term m n (p+1) j := by
    rw [sum_range_succ' (fun j => term m n (p+1) j) n,
      sum_range_succ (fun j => term m n (p+1) (j+1)) n,
      term_out _ _ _ _ (Nat.lt_succ_self _),add_zero]
  rw [← hg]
  ring

private theorem repunit_closed {m : ℤ} {a : ℕ → ℤ} (ha : Satisfies m a) (n p : ℕ) :
    a (2^p*repunit n) = closed m n p := by
  induction n generalizing p with
  | zero => simp [repunit,closed,term,ha.1]
  | succ n ih => rw [repunit_step ha, closed_step, ih, ih]

private theorem closed_laguerre (m : ℤ) (hm : m ≠ 0) (n : ℕ) :
    (closed m n 0 : ℚ) = (m : ℚ)^n * n.factorial * laguerre n (1/(m : ℚ)) := by
  unfold closed laguerre
  push_cast
  rw [mul_sum]
  apply sum_congr rfl
  intro j hj
  have hj' : j ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hj)
  have hf : (j.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
  have hm' : (m : ℚ) ≠ 0 := by exact_mod_cast hm
  have hmul : (j.factorial : ℚ)*((j+1).ascFactorial (n-j) : ℚ) = (n.factorial : ℚ) := by
    exact_mod_cast (Nat.factorial_mul_ascFactorial j (n-j)).trans
      (congrArg Nat.factorial (Nat.add_sub_of_le hj'))
  have hp : (m : ℚ)^n = (m : ℚ)^(n-j)*(m : ℚ)^j := by
    rw [←pow_add,Nat.sub_add_cancel hj']
  unfold term
  push_cast
  rw [zero_add,←hmul,hp,←neg_div,div_pow]
  field_simp [hf,hm']

end OMA.Mo408106Proof

open OMA.Mo408106Proof OMA.S_mo_408106 in
theorem OMA.solution : type_of% @OMA.S_mo_408106.main := by
  intro m a hm ha n
  rw [← repunit_eq]
  have h := repunit_closed ha n 0
  simp only [pow_zero,one_mul] at h
  rw [h,closed_laguerre m (ne_of_gt hm)]
