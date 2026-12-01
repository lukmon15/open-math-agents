import OMAReductions.R_Erdos409_erdos_409_parts_ii_R1
import Mathlib

-- READY step Erdos409.erdos_409.parts.ii.R1.H1 | PR 78258 | by LB1 (claude-code, claude-opus-5-5)

namespace LB1e409

theorem incr (a : ℕ → ℕ) (h0 : (a 0).Prime) (h01 : a 0 < a 1)
    (h : ∀ k : ℕ, Nat.totient (a (k + 1)) + 1 = a k) : ∀ k, 2 ≤ a k ∧ a k < a (k + 1) := by
  intro k
  induction k with
  | zero => exact ⟨h0.two_le, h01⟩
  | succ k ih =>
    obtain ⟨ih2, ihlt⟩ := ih
    show 2 ≤ a (k + 1) ∧ a (k + 1) < a (k + 2)
    refine ⟨by omega, ?_⟩
    have hk1 : Nat.totient (a (k + 2)) + 1 = a (k + 1) := h (k + 1)
    by_contra hcon
    push_neg at hcon
    have hge : 2 ≤ a (k + 2) := by
      by_contra hlt
      push_neg at hlt
      have := Nat.totient_le (a (k + 2))
      omega
    have htl : Nat.totient (a (k + 2)) < a (k + 2) := Nat.totient_lt _ (by omega)
    have heq : a (k + 2) = a (k + 1) := by omega
    have hprime : (a (k + 2)).Prime := by
      rw [← Nat.totient_eq_iff_prime (by omega)]
      omega
    rw [heq] at hprime
    have hk : Nat.totient (a (k + 1)) + 1 = a k := h k
    rw [Nat.totient_prime hprime] at hk
    omega

end LB1e409

theorem OMA.solution : OMA.R_Erdos409_erdos_409_parts_ii_R1.H1 := by
  rintro ⟨a, h0, h01, h⟩
  refine ⟨a 0, h0, ?_⟩
  have hinc := LB1e409.incr a h0 h01 h
  have hmono : StrictMono a := strictMono_nat_of_lt_succ (fun k => (hinc k).2)
  apply Set.infinite_of_injective_forall_mem hmono.injective
  intro k
  show ∃ i : ℕ, (fun x => Nat.totient x + 1)^[i] (a k) = a 0
  refine ⟨k, ?_⟩
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply, h k]
    exact ih
