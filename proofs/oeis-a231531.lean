import OMAStatements.S_oeis_a231531
import Mathlib

open OMA.S_oeis_a231531 Finset

theorem OMA.solution : type_of% @OMA.S_oeis_a231531.main := by
  intro p hp
  rcases hp.eq_two_or_odd' with rfl | ⟨h, rfl⟩
  · exact ⟨3, by decide, by decide⟩
  refine ⟨2 * h, by have := hp.two_le; omega, ?_⟩
  let f (k : ℕ) : GaussianInt := ⟨k, 1⟩
  have e : ∏ k ∈ Icc 1 (2 * h), f k = ∏ k ∈ Icc 1 h, f k * f (2 * h + 1 - k) := by
    rw [prod_mul_distrib, show Icc 1 (2 * h) = Icc 1 h ∪ Icc (h + 1) (2 * h) by ext; simp; omega,
      prod_union (disjoint_left.2 fun k a b => by simp at a b; omega)]
    congr 1
    exact prod_nbij' (2 * h + 1 - ·) (2 * h + 1 - ·) (by simp; omega) (by simp; omega)
      (by simp; omega) (by simp; omega) fun a ha => by simp at ha; congr; omega
  show _ ∣ (∏ k ∈ Icc 1 (2 * h), f k).im
  rw [e]
  exact prod_induction _ (fun z : GaussianInt => ((2 * h + 1 : ℕ) : ℤ) ∣ z.im)
    (fun a b ha hb => by rw [Zsqrtd.im_mul]; exact dvd_add (dvd_mul_of_dvd_right hb _) (dvd_mul_of_dvd_left ha _))
    (by simp) fun k hk => ⟨1, by simp at hk; simp [f, Nat.cast_sub (by omega : k ≤ 2 * h + 1)]⟩
