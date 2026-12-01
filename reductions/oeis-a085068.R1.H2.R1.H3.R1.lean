import OMAReductions.R_oeis_a085068_R1_H2_R1
import Mathlib

/-!
Reduction of oeis-a085068.R1.H2.R1.H3 (the class n = 81b+59).

Split b modulo 9. Five residue classes have affine 5- or 6-step ceiling chains proved here.
The four classes b = 9t+r for r ∈ {0, 1, 4, 6} (n = 729t+{59, 140, 383, 545}) are left.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a085068_R1_H2_R1_H3_R1

/-- The class b = 9t + 0 (n = 729t + 59). -/
def H1 : Prop := ∀ t : ℕ, ∃ k : ℕ, 1 ≤ k ∧
  ∃ m : ℤ, (OMA.S_oeis_a085068.step^[k]) ((729 * t + 59 : ℕ) : ℚ) = (m : ℚ)

/-- The class b = 9t + 1 (n = 729t + 140). -/
def H2 : Prop := ∀ t : ℕ, ∃ k : ℕ, 1 ≤ k ∧
  ∃ m : ℤ, (OMA.S_oeis_a085068.step^[k]) ((729 * t + 140 : ℕ) : ℚ) = (m : ℚ)

/-- The class b = 9t + 4 (n = 729t + 383). -/
def H3 : Prop := ∀ t : ℕ, ∃ k : ℕ, 1 ≤ k ∧
  ∃ m : ℤ, (OMA.S_oeis_a085068.step^[k]) ((729 * t + 383 : ℕ) : ℚ) = (m : ℚ)

/-- The class b = 9t + 6 (n = 729t + 545). -/
def H4 : Prop := ∀ t : ℕ, ∃ k : ℕ, 1 ≤ k ∧
  ∃ m : ℤ, (OMA.S_oeis_a085068.step^[k]) ((729 * t + 545 : ℕ) : ℚ) = (m : ℚ)


lemma step_ceil (c : ℤ) (q : ℚ) (h1 : (c : ℚ) - 1 < q) (h2 : q ≤ (c : ℚ)) :
    OMA.S_oeis_a085068.step q = 4 / 3 * (c : ℚ) := by
  unfold OMA.S_oeis_a085068.step
  rw [Int.ceil_eq_iff.mpr ⟨h1, h2⟩]

lemma chain5 (n : ℕ) (c1 c2 c3 c4 : ℤ)
    (h1a : (c1 : ℚ) - 1 < 4 / 3 * (n : ℚ)) (h1b : 4 / 3 * (n : ℚ) ≤ (c1 : ℚ))
    (h2a : (c2 : ℚ) - 1 < 4 / 3 * (c1 : ℚ)) (h2b : 4 / 3 * (c1 : ℚ) ≤ (c2 : ℚ))
    (h3a : (c3 : ℚ) - 1 < 4 / 3 * (c2 : ℚ)) (h3b : 4 / 3 * (c2 : ℚ) ≤ (c3 : ℚ))
    (h4a : (c4 : ℚ) - 1 < 4 / 3 * (c3 : ℚ)) (h4b : 4 / 3 * (c3 : ℚ) ≤ (c4 : ℚ)) :
    (OMA.S_oeis_a085068.step^[5]) (n : ℚ) = 4 / 3 * (c4 : ℚ) := by
  have h : (OMA.S_oeis_a085068.step^[5]) (n : ℚ) = OMA.S_oeis_a085068.step
      (OMA.S_oeis_a085068.step (OMA.S_oeis_a085068.step
        (OMA.S_oeis_a085068.step (OMA.S_oeis_a085068.step (n : ℚ))))) := rfl
  rw [h, OMA.R_oeis_a085068_R1.step_natCast, step_ceil c1 _ h1a h1b, step_ceil c2 _ h2a h2b,
    step_ceil c3 _ h3a h3b, step_ceil c4 _ h4a h4b]

lemma chain6 (n : ℕ) (c1 c2 c3 c4 c5 : ℤ)
    (h1a : (c1 : ℚ) - 1 < 4 / 3 * (n : ℚ)) (h1b : 4 / 3 * (n : ℚ) ≤ (c1 : ℚ))
    (h2a : (c2 : ℚ) - 1 < 4 / 3 * (c1 : ℚ)) (h2b : 4 / 3 * (c1 : ℚ) ≤ (c2 : ℚ))
    (h3a : (c3 : ℚ) - 1 < 4 / 3 * (c2 : ℚ)) (h3b : 4 / 3 * (c2 : ℚ) ≤ (c3 : ℚ))
    (h4a : (c4 : ℚ) - 1 < 4 / 3 * (c3 : ℚ)) (h4b : 4 / 3 * (c3 : ℚ) ≤ (c4 : ℚ))
    (h5a : (c5 : ℚ) - 1 < 4 / 3 * (c4 : ℚ)) (h5b : 4 / 3 * (c4 : ℚ) ≤ (c5 : ℚ)) :
    (OMA.S_oeis_a085068.step^[6]) (n : ℚ) = 4 / 3 * (c5 : ℚ) := by
  have h : (OMA.S_oeis_a085068.step^[6]) (n : ℚ) = OMA.S_oeis_a085068.step
      (OMA.S_oeis_a085068.step (OMA.S_oeis_a085068.step (OMA.S_oeis_a085068.step
        (OMA.S_oeis_a085068.step (OMA.S_oeis_a085068.step (n : ℚ)))))) := rfl
  rw [h, OMA.R_oeis_a085068_R1.step_natCast, step_ceil c1 _ h1a h1b, step_ceil c2 _ h2a h2b,
    step_ceil c3 _ h3a h3b, step_ceil c4 _ h4a h4b, step_ceil c5 _ h5a h5b]

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a085068_R1_H2_R1.H3 := by
  intro h1 h2 h3 h4 b
  obtain ⟨t, r, hr, rfl⟩ : ∃ t r, r < 9 ∧ b = 9 * t + r :=
    ⟨b / 9, b % 9, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod b 9).symm⟩
  interval_cases r
  · obtain ⟨k, hk, m, hm⟩ := h1 t
    exact ⟨k, hk, m, by rw [← hm]; congr 2; ring⟩
  · obtain ⟨k, hk, m, hm⟩ := h2 t
    exact ⟨k, hk, m, by rw [← hm]; congr 2; ring⟩
  · refine ⟨5, by norm_num, 3072 * t + 936, ?_⟩
    rw [show (81 * (9 * t + 2) + 59 : ℕ) = 729 * t + 221 by ring]
    rw [chain5 (729 * t + 221) (972 * t + 295) (1296 * t + 394) (1728 * t + 526) (2304 * t + 702)
      (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)]
    push_cast; ring
  · refine ⟨6, by norm_num, 4096 * t + 1704, ?_⟩
    rw [show (81 * (9 * t + 3) + 59 : ℕ) = 729 * t + 302 by ring]
    rw [chain6 (729 * t + 302) (972 * t + 403) (1296 * t + 538) (1728 * t + 718) (2304 * t + 958) (3072 * t + 1278)
      (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)]
    push_cast; ring
  · obtain ⟨k, hk, m, hm⟩ := h3 t
    exact ⟨k, hk, m, by rw [← hm]; congr 2; ring⟩
  · refine ⟨5, by norm_num, 3072 * t + 1960, ?_⟩
    rw [show (81 * (9 * t + 5) + 59 : ℕ) = 729 * t + 464 by ring]
    rw [chain5 (729 * t + 464) (972 * t + 619) (1296 * t + 826) (1728 * t + 1102) (2304 * t + 1470)
      (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)]
    push_cast; ring
  · obtain ⟨k, hk, m, hm⟩ := h4 t
    exact ⟨k, hk, m, by rw [← hm]; congr 2; ring⟩
  · refine ⟨6, by norm_num, 4096 * t + 3524, ?_⟩
    rw [show (81 * (9 * t + 7) + 59 : ℕ) = 729 * t + 626 by ring]
    rw [chain6 (729 * t + 626) (972 * t + 835) (1296 * t + 1114) (1728 * t + 1486) (2304 * t + 1982) (3072 * t + 2643)
      (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)]
    push_cast; ring
  · refine ⟨5, by norm_num, 3072 * t + 2984, ?_⟩
    rw [show (81 * (9 * t + 8) + 59 : ℕ) = 729 * t + 707 by ring]
    rw [chain5 (729 * t + 707) (972 * t + 943) (1296 * t + 1258) (1728 * t + 1678) (2304 * t + 2238)
      (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)]
    push_cast; ring

end OMA.R_oeis_a085068_R1_H2_R1_H3_R1
