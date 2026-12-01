import OMAReductions.R_oeis_a303399_R1

/-!
# Descent for Sun's two-powers-of-five and two-triangular-numbers conjecture

Write T(c) = c(c+1)/2. If n has a representation, 5n+1 has one with both
exponents increased by one. The triangular indices c ≥ d become c+2d+1
and 2c-d. This removes the entire class n ≡ 1 modulo 5 by strong induction.

A gap t after removing the two powers is represented whenever 4t+1 is a
sum of two squares. The remaining hypotheses concern the two nonzero square
classes and the two nonsquare classes of 4n+1 modulo 5. Both omit numbers
already represented by the exponent pair (0,0).
-/

namespace OMA.R_oeis_a303399_R1_H2_R1

/-- For the square classes of 4 * n + 1 modulo five, find an exponent pair whose
remaining gap is a sum of two triangular numbers whenever the pair (0, 0) fails. -/
def H1 : Prop := ∀ n : Nat, 1000 < n → (n % 5 = 0 ∨ n % 5 = 2) →
    (¬ ∃ x y : Nat, 4 * (n - 2) + 1 = x * x + y * y) →
    ∃ a b t x y : Nat, a ≤ b ∧ n = 5 ^ a + 5 ^ b + t ∧ 4 * t + 1 = x * x + y * y

/-- The corresponding exponent selection for the nonsquare classes. -/
def H2 : Prop := ∀ n : Nat, 1000 < n → (n % 5 = 3 ∨ n % 5 = 4) →
    (¬ ∃ x y : Nat, 4 * (n - 2) + 1 = x * x + y * y) →
    ∃ a b t x y : Nat, a ≤ b ∧ n = 5 ^ a + 5 ^ b + t ∧ 4 * t + 1 = x * x + y * y

theorem twice_triangle (n : Nat) : 2 * (n * (n + 1) / 2) = n * (n + 1) := by
  let k := n / 2
  have hn : n = 2 * k ∨ n + 1 = 2 * (k + 1) := by
    dsimp [k]
    omega
  have hd : 2 ∣ n * (n + 1) := by
    rcases hn with h | h
    · exact ⟨k * (n + 1), by rw [h]; grind⟩
    · exact ⟨n * (k + 1), by rw [h]; grind⟩
  exact Nat.mul_div_cancel' hd

/-- Multiplication by five sends a sum of two triangular numbers to another such sum after adding one. -/
theorem triangle_lift (c d : Nat) (hd : d ≤ c) :
    (c + 2 * d + 1) * (c + 2 * d + 2) / 2 + (2 * c - d) * (2 * c - d + 1) / 2 =
      5 * (c * (c + 1) / 2 + d * (d + 1) / 2) + 1 := by
  have h₁ := twice_triangle (c + 2 * d + 1)
  have h₂ := twice_triangle (2 * c - d)
  have h₃ := twice_triangle c
  have h₄ := twice_triangle d
  obtain ⟨e, he⟩ : ∃ e, c = d + e := ⟨c - d, by omega⟩
  have hsub : 2 * c - d = d + 2 * e := by omega
  rw [hsub] at h₂ ⊢
  have halg : (c + 2 * d + 1) * (c + 2 * d + 2) + (d + 2 * e) * (d + 2 * e + 1) =
      5 * (c * (c + 1) + d * (d + 1)) + 2 := by
    rw [he]
    grind
  omega

theorem squares_to_triangles (t x y : Nat) (hxy : 4 * t + 1 = x * x + y * y) (hy : y ≤ x) :
    ∃ c d : Nat, t = c * (c + 1) / 2 + d * (d + 1) / 2 := by
  have odd : (x + y) % 2 = 1 := by
    have hh : (x * x + y * y) % 2 = 1 := by rw [← hxy]; omega
    rw [Nat.add_mod, Nat.mul_mod x, Nat.mul_mod y] at hh
    rw [Nat.add_mod]
    rcases Nat.mod_two_eq_zero_or_one x with hx | hx <;>
      rcases Nat.mod_two_eq_zero_or_one y with hy' | hy' <;> simp [hx, hy'] at *
  let c := (x + y) / 2
  let d := (x - y) / 2
  have hc : x + y = 2 * c + 1 := by dsimp [c]; omega
  have hd : x = y + (2 * d + 1) := by dsimp [d]; omega
  have h₁ := twice_triangle c
  have h₂ := twice_triangle d
  refine ⟨c, d, ?_⟩
  have hc' : c = y + d := by omega
  have halg : x * x + y * y = 2 * (c * (c + 1) + d * (d + 1)) + 1 := by rw [hd, hc']; grind
  omega

set_option maxRecDepth 4000 in
set_option maxHeartbeats 8000000 in
/-- Search for both exponents and one triangular index. Recover the other using
integer square root, then check all four witnesses by substitution. -/
theorem small_representations (n : Nat) (hn : 2 ≤ n) (hn' : n ≤ 1000) :
    ∃ a b c d : Nat, a ≤ b ∧ n = 5 ^ a + 5 ^ b + c * (c + 1) / 2 + d * (d + 1) / 2 := by
  let tri := fun k : Nat => k * (k + 1) / 2
  let index := fun v : Nat => ((8 * v + 1).sqrt - 1) / 2
  let test := fun (m a b c : Nat) =>
    let base := 5 ^ a + 5 ^ b + tri c
    let d := index (m - base)
    decide (a ≤ b ∧ m = base + tri d)
  let search := fun m => (List.range 5).any fun a =>
    (List.range 5).any fun b => (List.range 45).any fun c => test m a b c
  have cert : ∀ m : Fin 1001, 2 ≤ m.val → search m.val = true := by decide +kernel
  have found := cert ⟨n, by omega⟩ hn
  change (List.range 5).any _ = true at found
  obtain ⟨a, _, ha⟩ := List.any_eq_true.mp found
  obtain ⟨b, _, hb⟩ := List.any_eq_true.mp ha
  obtain ⟨c, _, hc⟩ := List.any_eq_true.mp hb
  exact ⟨a, b, c, index (n - (5 ^ a + 5 ^ b + tri c)), of_decide_eq_true hc⟩

theorem from_two_squares (t : Nat) (ht : ∃ x y : Nat, 4 * t + 1 = x * x + y * y) :
    ∃ c d : Nat, t = c * (c + 1) / 2 + d * (d + 1) / 2 := by
  obtain ⟨x, y, h⟩ := ht
  by_cases order : y ≤ x
  · exact squares_to_triangles t x y h order
  · exact squares_to_triangles t y x (h.trans (Nat.add_comm _ _)) (by omega)

theorem lift_ordered (a b c d : Nat) (hab : a ≤ b) (hd : d ≤ c) :
    ∃ A B C D : Nat, A ≤ B ∧
      5 * (5 ^ a + 5 ^ b + c * (c + 1) / 2 + d * (d + 1) / 2) + 1 =
        5 ^ A + 5 ^ B + C * (C + 1) / 2 + D * (D + 1) / 2 := by
  refine ⟨a + 1, b + 1, c + 2 * d + 1, 2 * c - d, by omega, ?_⟩
  have h := triangle_lift c d hd
  rw [Nat.pow_succ, Nat.pow_succ]
  rw [show c + 2 * d + 1 + 1 = c + 2 * d + 2 by omega]
  omega

theorem lift_representation (n : Nat)
    (hn : ∃ a b c d : Nat, a ≤ b ∧ n = 5 ^ a + 5 ^ b + c * (c + 1) / 2 + d * (d + 1) / 2) :
    ∃ a b c d : Nat, a ≤ b ∧ 5 * n + 1 = 5 ^ a + 5 ^ b + c * (c + 1) / 2 + d * (d + 1) / 2 := by
  obtain ⟨a, b, c, d, hab, rfl⟩ := hn
  by_cases order : d ≤ c
  · exact lift_ordered a b c d hab order
  · rw [Nat.add_right_comm (5 ^ a + 5 ^ b) (c * (c + 1) / 2) (d * (d + 1) / 2)]
    exact lift_ordered a b d c hab (by omega)

theorem main : H1 → H2 → OMA.R_oeis_a303399_R1.H2 := by
  intro h₁ h₂ n hn
  suffices all : ∀ m : Nat, 2 ≤ m →
      ∃ a b c d : Nat, a ≤ b ∧ m = 5 ^ a + 5 ^ b + c * (c + 1) / 2 + d * (d + 1) / 2 by
    exact all n (by omega)
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro hm
    by_cases small : m ≤ 1000
    · exact small_representations m hm small
    by_cases multiple : m % 5 = 1
    · have lifted := lift_representation (m / 5) (ih (m / 5) (by omega) (by omega))
      rwa [show 5 * (m / 5) + 1 = m by omega] at lifted
    by_cases base : ∃ x y : Nat, 4 * (m - 2) + 1 = x * x + y * y
    · obtain ⟨c, d, hcd⟩ := from_two_squares (m - 2) base
      exact ⟨0, 0, c, d, by decide, by simp only [Nat.pow_zero]; omega⟩
    have rem : ∃ a b t x y : Nat, a ≤ b ∧ m = 5 ^ a + 5 ^ b + t ∧ 4 * t + 1 = x * x + y * y := by
      by_cases square : m % 5 = 0 ∨ m % 5 = 2
      · exact h₁ m (by omega) square base
      · exact h₂ m (by omega) (by omega) base
    obtain ⟨a, b, t, x, y, hab, hgap, hs⟩ := rem
    obtain ⟨c, d, hcd⟩ := from_two_squares t ⟨x, y, hs⟩
    exact ⟨a, b, c, d, hab, by omega⟩

end OMA.R_oeis_a303399_R1_H2_R1
