import OMAReductions.R_oeis_a039824_R1_H1_R1

/-!
# Quadratic ranges for the coefficients of Stephan's product

Pair the factors indexed by `i` and `i+1` after setting aside `1+X`.
Their even part is one stride-two interval plus a translated rectangle.
The odd part consists of two stride-two intervals. Convolution preserves
reflected coefficient comparisons, with a strict contribution from the
longest interval. From degrees 7 and 8 this gives a forward center
`floor((n²+35)/4)` and a backward center `floor((n²-n+4)/2)`.
Consequently all maxima in the original search interval lie strictly between
the forward center and `n²` minus the backward center. On the remaining band
it suffices to propagate weak decreases and exclude adjacent maximal ties.
For `7 ≤ n ≤ 64`, the original number of distinct values equals `n²-3`.
This finite theorem uses positional evaluation with no carries and an
endpoint scan which certifies injectivity even across the maximum.

Source: https://oeis.org/A039824
-/

namespace OMA.R_oeis_a039824_R1_H1_R1_H1_R1

open Finset Polynomial OMA.S_oeis_a039824

section Windows

variable {W : (ℤ → ℕ) → ℕ → ℤ → ℕ}
variable (hw : ∀ p d k, W p d k = ∑ j ∈ range (d+1), p (k-2*(j:ℤ)))
include hw

lemma window_right (p : ℤ → ℕ) (d : ℕ) (k : ℤ) :
    W p (d+1) k = W p d k + p (k-2*(d+1:ℕ)) := by
  simp [hw, sum_range_succ]

lemma window_left (p : ℤ → ℕ) (d : ℕ) (k : ℤ) :
    W p (d+1) k = W p d (k-2) + p k := by
  rw [hw, hw, sum_range_succ']
  simp only [Nat.cast_add, Nat.cast_one, mul_zero, sub_zero, Nat.cast_zero]
  congr 1
  apply sum_congr rfl
  intro j _
  congr 1
  ring

/-- Pair entries leaving and entering two translates of a stride-two interval.
  The second conclusion records which individual strict comparisons survive. -/
theorem window_comparison (p : ℤ → ℕ) (C : ℤ)
    (h : ∀ a b : ℤ, a ≤ b → a%2 = b%2 → a+b ≤ 2*C → p a ≤ p b)
    (d : ℕ) (a b : ℤ) (hab : a ≤ b) (hp : a%2=b%2) (hc : a+b ≤ 2*(C+d)) :
    W p d a ≤ W p d b ∧
    (∀ j : ℕ, j ≤ d → a+2*j < b → p (a-2*d+2*j) < p (b-2*j) → W p d a < W p d b) := by
  induction d generalizing a b with
  | zero =>
    simp only [hw, zero_add, sum_range_one, Nat.cast_zero, mul_zero, sub_zero]
    exact ⟨h a b hab hp (by omega), by intro j hj _ hjp; simpa [show j = 0 by omega] using hjp⟩
  | succ d ih =>
    by_cases he : a = b
    · subst b
      exact ⟨le_rfl, by intro j hj hlt; omega⟩
    have hab' : a ≤ b-2 := by omega
    have hind := ih a (b-2) hab' (by omega) (by omega)
    have hedge := h (a-2*(d+1:ℕ)) b (by omega) (by omega) (by omega)
    rw [window_right hw p d a, window_left hw p d b]
    refine ⟨Nat.add_le_add hind.1 hedge, ?_⟩
    intro j hj hjb heq
    cases j with
    | zero =>
      exact Nat.add_lt_add_of_le_of_lt hind.1 (by simpa using heq)
    | succ j =>
      have e := hind.2 j (by omega) (by omega) (by
        convert heq using 1 <;> congr 1 <;> push_cast <;> ring)
      exact Nat.add_lt_add_of_lt_of_le e hedge

end Windows

section PairComparison

variable {W : (ℤ → ℕ) → ℕ → ℤ → ℕ}
variable (hw : ∀ p d k, W p d k = ∑ j ∈ range (d+1), p (k-2*(j:ℤ)))
variable {Good : (ℤ → ℕ) → ℤ → Prop}
variable (hg : ∀ p C, Good p C ↔ ∀ a b : ℤ, a ≤ b → a%2 = b%2 → a+b ≤ 2*C →
  p a ≤ p b ∧ (a < b → 2 ≤ b → b ≤ 2*C → p a < p b))

include hw in
lemma window_weak (p : ℤ → ℕ) (C : ℤ)
    (h : ∀ a b : ℤ, a ≤ b → a%2 = b%2 → a+b ≤ 2*C → p a ≤ p b) (d : ℕ) :
    ∀ a b : ℤ, a ≤ b → a%2 = b%2 → a+b ≤ 2*(C+d) → W p d a ≤ W p d b :=
  fun a b h₁ h₂ h₃ => (window_comparison hw p C h d a b h₁ h₂ h₃).1

include hw hg in
/-- The long even interval supplies a strict contribution. Shorter intervals may
    have either parity of starting point and only need to contribute weakly. -/
theorem paired_comparison (p q : ℤ → ℕ) (C s u v z : ℤ) (i : ℕ) (hi : 2 ≤ i)
    (hgood : Good p C) (_hC : 2 ≤ C) (hCs : s < C) (hs : s ≤ 2*i)
    (hu : s ≤ u+(i:ℤ)-1) (hv : s ≤ v+i) (hz : s ≤ z+2*i-3)
    (hq : ∀ k, q k = W p (2*i) k + W p (i-1) (k-u) + W p i (k-v) +
      W (W p (i-2)) (i-1) (k-z)) : Good q (C+s) := by
  apply (hg _ _).2
  have h := (hg _ _).1 hgood
  have weak (a b : ℤ) (h₁ : a ≤ b) (h₂ : a%2=b%2) (h₃ : a+b ≤ 2*C) := (h a b h₁ h₂ h₃).1
  intro a b hab hp hc
  have main := window_comparison hw p C weak (2*i) a b hab hp (by omega)
  have x := window_weak hw p C weak (i-1) (a-u) (b-u) (by omega) (by omega) (by omega)
  have y := window_weak hw p C weak i (a-v) (b-v) (by omega) (by omega) (by omega)
  have t := window_weak hw (W p (i-2)) (C+(i-2:ℕ)) (window_weak hw p C weak (i-2))
    (i-1) (a-z) (b-z) (by omega) (by omega) (by omega)
  rw [hq a, hq b]
  constructor
  · omega
  intro hlt hlo hhi
  let j := ((max 0 (b-2*C)+1)/2).toNat
  have je : (j:ℤ) = (max 0 (b-2*C)+1)/2 := Int.toNat_of_nonneg (by omega)
  have hj : j ≤ 2*i := by omega
  have hjb : a+2*j < b := by omega
  have hpair := h (a-2*(2*i:ℕ)+2*j) (b-2*j) (by omega) (by omega) (by omega)
  have sharp := main.2 j hj hjb (hpair.2 (by omega) (by omega) (by omega))
  omega

include hw in
lemma window_reflect (p : ℤ → ℕ) (d : ℕ) (N k : ℤ) :
    W p d (N-k) = W (fun j => p (N-j)) d (k+2*d) := by
  rw [hw, hw, ← sum_range_reflect (fun j : ℕ => p (N-(k+2*d-2*j))) (d+1)]
  apply sum_congr rfl
  intro j hj
  have := mem_range.mp hj
  congr 1
  omega

end PairComparison

section Factors

variable {G F : ℕ → ℕ[X]}
variable (gg : ∀ n, G n = ∑ j ∈ range n, X^(2*j))
variable (ff : ∀ n, F n = 1 + ∑ j ∈ range n, X^(2*j+1))

include gg in
lemma geom_right (n : ℕ) : G (n+1) = G n + X^(2*n) := by
  simp [gg, sum_range_succ]

include gg in
lemma geom_left (n : ℕ) : G (n+1) = 1 + X^2 * G n := by
  rw [gg, gg, sum_range_succ', mul_sum, add_comm]
  simp only [mul_zero, pow_zero]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [← pow_add]
  congr 1
  omega

include gg in
lemma geom_double (n : ℕ) : G (2*n) = G n * (1+X^(2*n)) := by
  rw [show 2*n = n+n by omega, gg, sum_range_add, ← gg, mul_add, mul_one]
  congr 1
  rw [gg, sum_mul]
  apply sum_congr rfl
  intro j _
  rw [← pow_add]
  congr 1
  omega

include gg ff in
lemma factor_geom (n : ℕ) : F n = 1+X*G n := by
  rw [ff, gg, mul_sum]
  congr 1
  apply sum_congr rfl
  intro j _
  rw [pow_succ, mul_comm]

include gg ff in
/-- The even part of a pair of factors consists of a full interval and a
    translated rectangle. The two remaining intervals give its odd part. -/
theorem pair_intervals (i : ℕ) (hi : 2 ≤ i) :
    F i * F (i+1) = G (2*i+1) + X*G i + X*G (i+1) + X^4*G (i-1)*G i := by
  have shape : G (i+1) = (1+X^(2*i)) + X^2*G (i-1) := by
    rw [geom_right gg i]
    have e := geom_left gg (i-1)
    rw [Nat.sub_add_cancel (show 1 ≤ i by omega)] at e
    rw [e]
    ring
  rw [factor_geom gg ff i, factor_geom gg ff (i+1), geom_left gg (2*i), geom_double gg i]
  rw [shape]
  ring

end Factors

section Coefficients

variable {V : ℕ[X] → ℤ → ℕ}
variable (vv : ∀ p k, V p k = if k < 0 then 0 else p.coeff k.toNat)
variable {W : (ℤ → ℕ) → ℕ → ℤ → ℕ}
variable (hw : ∀ p d k, W p d k = ∑ j ∈ range (d+1), p (k-2*(j:ℤ)))
variable {G F : ℕ → ℕ[X]}
variable (gg : ∀ n, G n = ∑ j ∈ range n, X^(2*j))
variable (ff : ∀ n, F n = 1 + ∑ j ∈ range n, X^(2*j+1))

include vv in
lemma extended_add (p q : ℕ[X]) (k : ℤ) : V (p+q) k = V p k + V q k := by
  by_cases h : k < 0 <;> simp [vv, h]

include vv in
lemma extended_shift (p : ℕ[X]) (d : ℕ) (k : ℤ) : V (p*X^d) k = V p (k-d) := by
  rw [vv, vv, coeff_mul_X_pow']
  split_ifs <;> first | rfl | omega | (congr 1; omega)

include vv hw gg in
lemma geom_window (p : ℕ[X]) (d : ℕ) : V (p*G (d+1)) = W (V p) d := by
  funext k
  induction d with
  | zero => simp [gg, hw]
  | succ d ih =>
    rw [geom_right gg (d+1), mul_add, extended_add vv, ih, extended_shift vv, window_right hw]
    push_cast
    rfl

include vv hw gg ff in
lemma pair_coefficient (p : ℕ[X]) (i : ℕ) (hi : 2 ≤ i) (k : ℤ) :
    V (p*(F i*F (i+1))) k = W (V p) (2*i) k + W (V p) (i-1) (k-1) +
      W (V p) i (k-1) + W (W (V p) (i-2)) (i-1) (k-4) := by
  have e : p*(F i*F (i+1)) = p*G (2*i+1) + (p*G i)*X^1 +
      (p*G (i+1))*X^1 + (p*G (i-1)*G i)*X^4 := by
    rw [pair_intervals gg ff i hi]
    ring
  have first (t : ℕ[X]) : V (t*G i) = W (V t) (i-1) := by
    simpa [Nat.sub_add_cancel (show 1 ≤ i by omega)] using geom_window vv hw gg t (i-1)
  have second : V (p*G (i-1)) = W (V p) (i-2) := by
    simpa [show i-2+1 = i-1 by omega] using geom_window vv hw gg p (i-2)
  rw [e, extended_add vv, extended_add vv, extended_add vv, extended_shift vv,
    extended_shift vv, extended_shift vv, geom_window vv hw gg, first, geom_window vv hw gg,
    first, second]
  norm_num

include hw in
lemma mirrored_window (p : ℤ → ℕ) (d : ℕ) (M k : ℤ) :
    W p d (M+2*d-k) = W (fun j => p (M-j)) d k := by
  convert window_reflect hw p d M (k-2*d) using 1 <;> congr 1 <;> ring

include hw in
lemma pair_reflection (p q : ℤ → ℕ) (i : ℕ) (hi : 2 ≤ i) (M : ℤ)
    (hq : ∀ k, q k = W p (2*i) k + W p (i-1) (k-1) + W p i (k-1) +
      W (W p (i-2)) (i-1) (k-4)) (k : ℤ) :
    let r := fun j => p (M-j)
    q (M+4*i-k) = W r (2*i) k + W r (i-1) (k-(2*i+1)) +
      W r i (k-(2*i-1)) + W (W r (i-2)) (i-1) (k-2) := by
  dsimp only
  rw [hq]
  have e : (fun j => W p (i-2) (M+2*(i-2:ℕ)-j)) = W (fun j => p (M-j)) (i-2) :=
    funext (mirrored_window hw p (i-2) M)
  rw [show M+4*i-k = M+2*(2*i:ℕ)-k by omega, mirrored_window hw]
  rw [show M+2*(2*i:ℕ)-k-1 = M+2*(i-1:ℕ)-(k-(2*i+1)) by omega, mirrored_window hw]
  rw [show M+2*(i-1:ℕ)-(k-(2*i+1)) = M+2*i-(k-(2*i-1)) by omega, mirrored_window hw]
  rw [show M+2*(2*i:ℕ)-k-4 = (M+2*(i-2:ℕ))+2*(i-1:ℕ)-(k-2) by omega,
    mirrored_window hw, e]

end Coefficients

section Seeds

lemma horner_coefficient (l : List ℕ) (k : ℕ) :
    (l.foldr (fun (c : ℕ) (q : ℕ[X]) => (c : ℕ[X])+X*q) 0).coeff k = l[k]?.getD 0 := by
  induction l generalizing k with
  | nil => simp
  | cons c l ih =>
    cases k with
    | zero => simp [coeff_natCast_ite]
    | succ k => simp [coeff_natCast_ite, coeff_X_mul, ih]

variable {Good : (ℤ → ℕ) → ℤ → Prop}
variable (hg : ∀ p C, Good p C ↔ ∀ a b : ℤ, a ≤ b → a%2 = b%2 → a+b ≤ 2*C →
  p a ≤ p b ∧ (a < b → 2 ≤ b → b ≤ 2*C → p a < p b))

include hg in
lemma finite_comparison (p : ℤ → ℕ) (c : ℕ) (f : Fin (2*c+1) → ℕ)
    (hneg : ∀ k, k < 0 → p k = 0) (ht : ∀ i : Fin (2*c+1), p i.val = f i)
    (hpos : ∀ j : Fin (2*c+1), 2 ≤ j.val → 0 < f j)
    (test : ∀ i j : Fin (2*c+1), i.val < j.val → i.val%2 = j.val%2 →
      i.val+j.val ≤ 2*c → f i ≤ f j ∧ (2 ≤ j.val → f i < f j)) : Good p c := by
  apply (hg _ _).2
  intro a b hab hp hC
  by_cases eq : a = b
  · subst b
    exact ⟨le_rfl, by omega⟩
  by_cases hb : b < 0
  · simp [hneg b hb, hneg a (by omega), show ¬ (2:ℤ) ≤ b by omega]
  by_cases high : 2*(c:ℤ) < b
  · simp [hneg a (by omega), show ¬ b ≤ 2*c by omega]
  let j : Fin (2*c+1) := ⟨b.toNat, by omega⟩
  have bj : (j.val:ℤ) = b := Int.toNat_of_nonneg (by omega)
  have ej : p b = f j := bj ▸ ht j
  by_cases ha : a < 0
  · rw [hneg a ha, ej]
    exact ⟨Nat.zero_le _, fun _ h _ => hpos j (by omega)⟩
  let i : Fin (2*c+1) := ⟨a.toNat, by omega⟩
  have ai : (i.val:ℤ) = a := Int.toNat_of_nonneg (by omega)
  have ei : p a = f i := ai ▸ ht i
  have htst := test i j (by omega) (by omega) (by omega)
  rw [ei, ej]
  exact ⟨htst.1, fun _ h _ => htst.2 (by omega)⟩

variable {V : ℕ[X] → ℤ → ℕ}
variable (vv : ∀ p k, V p k = if k < 0 then 0 else p.coeff k.toNat)

include vv hg in
lemma seed_forward (p : ℕ[X]) (l : List ℕ) (c : ℕ)
    (h : p = l.foldr (fun (a : ℕ) (q : ℕ[X]) => (a:ℕ[X])+X*q) 0)
    (pos : ∀ j : Fin (2*c+1), 2 ≤ j.val → 0 < l[j.val]?.getD 0)
    (test : ∀ i j : Fin (2*c+1), i.val < j.val → i.val%2 = j.val%2 → i.val+j.val ≤ 2*c →
      l[i.val]?.getD 0 ≤ l[j.val]?.getD 0 ∧ (2 ≤ j.val → l[i.val]?.getD 0 < l[j.val]?.getD 0)) :
    Good (V p) c := by
  apply finite_comparison hg (V p) c (fun i => l[i.val]?.getD 0) _ _ pos test
  · intro k hk
    simp [vv, hk]
  · intro i
    rw [vv, if_neg (by omega), h, horner_coefficient]
    rfl

include vv hg in
lemma seed_backward (p : ℕ[X]) (l : List ℕ) (D c : ℕ) (len : l.length = D+1)
    (hc : 2*c ≤ D) (h : p = l.foldr (fun (a : ℕ) (q : ℕ[X]) => (a:ℕ[X])+X*q) 0)
    (pos : ∀ j : Fin (2*c+1), 2 ≤ j.val → 0 < l[D-j.val]?.getD 0)
    (test : ∀ i j : Fin (2*c+1), i.val < j.val → i.val%2 = j.val%2 → i.val+j.val ≤ 2*c →
      l[D-i.val]?.getD 0 ≤ l[D-j.val]?.getD 0 ∧
      (2 ≤ j.val → l[D-i.val]?.getD 0 < l[D-j.val]?.getD 0)) :
    Good (fun k => V p (D-k)) c := by
  apply finite_comparison hg _ c (fun i => l[D-i.val]?.getD 0) _ _ pos test
  · intro k hk
    rw [vv, if_neg (by omega), h, horner_coefficient, List.getElem?_eq_none (by omega)]
    rfl
  · intro i
    have := i.isLt
    rw [vv, if_neg (by omega), h, horner_coefficient]
    congr 2
    omega

end Seeds

section InitialProducts

variable {V : ℕ[X] → ℤ → ℕ}
variable (vv : ∀ p k, V p k = if k < 0 then 0 else p.coeff k.toNat)
variable {Good : (ℤ → ℕ) → ℤ → Prop}
variable (hg : ∀ p C, Good p C ↔ ∀ a b : ℤ, a ≤ b → a%2 = b%2 → a+b ≤ 2*C →
  p a ≤ p b ∧ (a < b → 2 ≤ b → b ≤ 2*C → p a < p b))
variable {F B : ℕ → ℕ[X]}
variable (ff : ∀ n, F n = 1 + ∑ j ∈ range n, X^(2*j+1))
variable (b1 : B 1 = 1) (bs : ∀ n, 1 ≤ n → B (n+1) = B n * F (n+1))

/-- The remaining product after removing the factor `1+X`. -/
lemma tail_product_exists (F : ℕ → ℕ[X]) : ∃ B : ℕ → ℕ[X], B 1 = 1 ∧
    ∀ n, 1 ≤ n → B (n+1) = B n * F (n+1) := by
  refine ⟨fun n => ∏ i ∈ Icc 2 n, F i, by simp, ?_⟩
  intro n hn
  exact prod_Icc_succ_top (by omega) F

include ff b1 bs in
lemma restore_first_factor (n : ℕ) (hn : 1 ≤ n) : P n = (1+X)*B n := by
  induction n, hn using Nat.le_induction with
  | base => simp [P, b1]
  | succ n hn ih => rw [OMA.R_oeis_a039824_R1.product_step ff, bs n hn, ih, mul_assoc]

include vv hg ff b1 bs in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 12000 in
lemma seed_7 : Good (V (B 7)) 21 ∧ Good (fun k => V (B 7) (48-k)) 23 := by
  let l : List ℕ := [1, 6, 15, 26, 45, 71, 101, 144, 191, 248, 315, 382,
    465, 540, 627, 706, 781, 858, 908, 974, 991, 1036, 1021, 1031,
    997, 959, 925, 831, 815, 669, 681, 497, 538, 338, 399, 208,
    275, 114, 174, 54, 99, 21, 49, 6, 20, 1, 6, 0,
    1]
  have h : B 7 = l.foldr (fun (c : ℕ) (p : ℕ[X]) => (c:ℕ[X])+X*p) 0 := by
    rw [bs 6 (by decide), bs 5 (by decide), bs 4 (by decide), bs 3 (by decide), bs 2 (by decide), bs 1 (by decide), b1]
    norm_num [ff, sum_range_succ, l, List.foldr]
    ring
  exact ⟨seed_forward hg vv (B 7) l 21 h (by decide) (by decide),
    seed_backward hg vv (B 7) l 48 23 (by decide) (by decide) h (by decide) (by decide)⟩

include vv hg ff b1 bs in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 12000 in
lemma seed_8 : Good (V (B 8)) 28 ∧ Good (fun k => V (B 8) (63-k)) 31 := by
  let l : List ℕ := [1, 7, 21, 42, 77, 132, 204, 306, 438, 601, 810, 1050,
    1342, 1673, 2044, 2466, 2904, 3398, 3883, 4407, 4914, 5415, 5909, 6330,
    6772, 7064, 7411, 7546, 7750, 7734, 7745, 7616, 7393, 7214, 6734, 6575,
    5844, 5765, 4821, 4858, 3769, 3927, 2781, 3036, 1927, 2236, 1245, 1560,
    743, 1023, 404, 624, 196, 349, 82, 175, 28, 76, 7, 27,
    1, 7, 0, 1]
  have h : B 8 = l.foldr (fun (c : ℕ) (p : ℕ[X]) => (c:ℕ[X])+X*p) 0 := by
    rw [bs 7 (by decide), bs 6 (by decide), bs 5 (by decide), bs 4 (by decide), bs 3 (by decide), bs 2 (by decide), bs 1 (by decide), b1]
    norm_num [ff, sum_range_succ, l, List.foldr]
    ring
  exact ⟨seed_forward hg vv (B 8) l 28 h (by decide) (by decide),
    seed_backward hg vv (B 8) l 63 31 (by decide) (by decide) h (by decide) (by decide)⟩

end InitialProducts

section Induction

variable {W : (ℤ → ℕ) → ℕ → ℤ → ℕ}
variable (hw : ∀ p d k, W p d k = ∑ j ∈ range (d+1), p (k-2*(j:ℤ)))
variable {Good : (ℤ → ℕ) → ℤ → Prop}
variable (hg : ∀ p C, Good p C ↔ ∀ a b : ℤ, a ≤ b → a%2 = b%2 → a+b ≤ 2*C →
  p a ≤ p b ∧ (a < b → 2 ≤ b → b ≤ 2*C → p a < p b))
variable {V : ℕ[X] → ℤ → ℕ}
variable (vv : ∀ p k, V p k = if k < 0 then 0 else p.coeff k.toNat)
variable {G F B : ℕ → ℕ[X]}
variable (gg : ∀ n, G n = ∑ j ∈ range n, X^(2*j))
variable (ff : ∀ n, F n = 1 + ∑ j ∈ range n, X^(2*j+1))
variable (b1 : B 1 = 1) (bs : ∀ n, 1 ≤ n → B (n+1) = B n * F (n+1))

include hg in
lemma smaller_center (p : ℤ → ℕ) {a b : ℤ} (h : Good p b) (hle : a ≤ b) : Good p a := by
  apply (hg _ _).2
  intro u v huv hp hc
  have e := (hg _ _).1 h u v huv hp (by omega)
  exact ⟨e.1, fun h₁ h₂ h₃ => e.2 h₁ h₂ (by omega)⟩

include hw hg vv gg ff bs in
lemma advance_centers (n : ℕ) (hn : 1 ≤ n) (C D : ℤ) (hC : n+1 < C) (hD : 2*n+1 < D)
    (front : Good (V (B n)) C) (back : Good (fun k => V (B n) ((n:ℤ)^2-1-k)) D) :
    Good (V (B (n+2))) (C+(n+1)) ∧
    Good (fun k => V (B (n+2)) (((n+2:ℕ):ℤ)^2-1-k)) (D+(2*n+1)) := by
  let i := n+1
  have hi : 2 ≤ i := by dsimp [i]; omega
  have prod : B (n+2) = B n * (F i*F (i+1)) := by
    rw [bs (n+1) (by omega), bs n hn, mul_assoc]
  have spec (k : ℤ) := (congrArg (fun p => V p k) prod).trans (pair_coefficient vv hw gg ff (B n) i hi k)
  constructor
  · change Good (V (B (n+2))) (C+(i:ℤ))
    apply paired_comparison hw hg _ _ C i 1 1 4 i hi front <;> first | exact spec | (try dsimp [i] at *; omega)
  · let M := (n:ℤ)^2-1
    have refl := pair_reflection hw _ _ i hi M spec
    have deg : ((n+2:ℕ):ℤ)^2-1 = M+4*i := by dsimp [M,i]; ring
    rw [deg]
    apply paired_comparison hw hg _ _ D (2*n+1) (2*i+1) (2*i-1) 2 i hi back <;>
      first | exact refl | (try dsimp [i] at *; omega)

include hw hg vv gg ff b1 bs in
/-- The lower and upper estimates use the same pair of factors viewed from
    opposite ends. The second center is within a linear term of half the degree. -/
theorem quadratic_centers (n : ℕ) (hn : 7 ≤ n) :
    Good (V (B n)) (((n^2+35)/4:ℕ):ℤ) ∧
    Good (fun k => V (B n) ((n:ℤ)^2-1-k)) (((n^2-n+4)/2:ℕ):ℤ) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases seven : n = 7
    · subst n
      exact seed_7 vv hg ff b1 bs
    by_cases eight : n = 8
    · subst n
      have e := seed_8 vv hg ff b1 bs
      exact ⟨smaller_center hg _ e.1 (by decide), smaller_center hg _ e.2 (by decide)⟩
    obtain ⟨m, rfl⟩ : ∃ m, n = m+2 := ⟨n-2, by omega⟩
    have hm : 7 ≤ m := by omega
    have ih' := ih m (by omega) hm
    have big : 7*m ≤ m^2 := by simpa [sq] using Nat.mul_le_mul_right m hm
    have e := advance_centers hw hg vv gg ff bs m (by omega) _ _ (by omega) (by omega) ih'.1 ih'.2
    have f : (m+2)^2+35 = m^2+35+4*(m+1) := by ring
    have g : (m+2)^2-m.succ.succ+4 = m^2-m+4+2*(2*m+1) := by
      rw [show (m+2)^2 = m^2+4*m+4 by ring]
      omega
    have f' : ((m+2)^2+35)/4 = (m^2+35)/4+(m+1) := by omega
    have g' : ((m+2)^2-(m+2)+4)/2 = (m^2-m+4)/2+(2*m+1) := by omega
    rw [f', g']
    push_cast
    exact e

end Induction

/-- Record the two reflected inequalities on the product with its first factor
    removed. Coefficients at negative degrees are extended by zero. -/
theorem tail_comparisons (n : ℕ) (hn : 7 ≤ n) : ∃ p : ℤ → ℕ,
    (∀ k : ℕ, (P n).coeff k = p k+p ((k:ℤ)-1)) ∧
    (let c : ℤ := ((n^2+35)/4:ℕ)
     ∀ a b : ℤ, a ≤ b → a%2 = b%2 → a+b ≤ 2*c →
       p a ≤ p b ∧ (a < b → 2 ≤ b → b ≤ 2*c → p a < p b)) ∧
    (let c : ℤ := ((n^2-n+4)/2:ℕ)
     let r := fun k : ℤ => p (((n^2:ℕ):ℤ)-1-k)
     ∀ a b : ℤ, a ≤ b → a%2 = b%2 → a+b ≤ 2*c →
       r a ≤ r b ∧ (a < b → 2 ≤ b → b ≤ 2*c → r a < r b)) := by
  let F (i : ℕ) : ℕ[X] := 1 + ∑ j ∈ range i, X^(2*j+1)
  let G (i : ℕ) : ℕ[X] := ∑ j ∈ range i, X^(2*j)
  let W (p : ℤ → ℕ) (d : ℕ) (k : ℤ) := ∑ j ∈ range (d+1), p (k-2*(j:ℤ))
  let V (p : ℕ[X]) (k : ℤ) := if k < 0 then 0 else p.coeff k.toNat
  let Good (p : ℤ → ℕ) (C : ℤ) : Prop := ∀ a b : ℤ, a ≤ b → a%2=b%2 → a+b ≤ 2*C →
    p a ≤ p b ∧ (a < b → 2 ≤ b → b ≤ 2*C → p a < p b)
  obtain ⟨B, b1, bs⟩ := tail_product_exists F
  have t := quadratic_centers (W:=W) (Good:=Good) (V:=V) (G:=G) (F:=F)
    (fun _ _ _ => rfl) (fun _ _ => Iff.rfl) (fun _ _ => rfl) (fun _ => rfl)
    (fun _ => rfl) b1 bs n hn
  refine ⟨V (B n), ?_, t.1, ?_⟩
  · intro k
    have e : P n = B n + B n*X^1 := by
      rw [restore_first_factor (F:=F) (fun _ => rfl) b1 bs n (by omega)]
      ring
    calc
      (P n).coeff k = V (P n) k := by simp [V]
      _ = V (B n) k+V (B n) ((k:ℤ)-1) := by
        rw [e, extended_add (V:=V) (fun _ _ => rfl), extended_shift (V:=V) (fun _ _ => rfl)]
        rfl
  · simpa only [Nat.cast_pow] using t.2

/-- Interleaving adjacent entries turns a reflected comparison on each
    parity into an ordinary strict comparison. -/
lemma interleaved_reflection (p : ℤ → ℕ) (C a b : ℤ)
    (h : ∀ u v : ℤ, u ≤ v → u%2=v%2 → u+v ≤ 2*C →
      p u ≤ p v ∧ (u < v → 2 ≤ v → v ≤ 2*C → p u < p v))
    (ha : 0 ≤ a) (hab : a < b) (hb : 2 ≤ b) (hc : a+b ≤ 2*C) :
    p a+p (a-1) < p b+p (b-1) := by
  by_cases par : a%2=b%2
  · have x := h a b (by omega) par (by omega)
    have y := h (a-1) (b-1) (by omega) (by omega) (by omega)
    have sharp := x.2 hab hb (by omega)
    omega
  · have x := h a (b-1) (by omega) (by omega) (by omega)
    have y := h (a-1) b (by omega) (by omega) (by omega)
    have sharp := y.2 (by omega) hb (by omega)
    omega

/-- Comparisons can cross the rising cutoff whenever the midpoint of their
    degrees remains in the controlled range. -/
theorem front_reflection (n i j : ℕ) (hn : 7 ≤ n) (hij : i < j)
    (hc : i+j ≤ 2*((n^2+35)/4)) : (P n).coeff i < (P n).coeff j := by
  by_cases small : j ≤ 1
  · exact OMA.R_oeis_a039824_R1_H1_R1.front_increasing n i j hij (by omega)
  obtain ⟨p, coeff, front, _⟩ := tail_comparisons n hn
  dsimp only at front
  rw [coeff i, coeff j]
  exact interleaved_reflection p _ i j front (by omega) (by omega) (by omega) (by omega)

/-- The same midpoint comparison holds at the leading end. -/
theorem back_reflection (n i j : ℕ) (hn : 7 ≤ n) (hi : 1 ≤ i) (ij : i < j)
    (hj : j ≤ n^2) (hc : i+j ≤ 2*((n^2-n+4)/2)) :
    (P n).coeff (n^2-i) < (P n).coeff (n^2-j) := by
  obtain ⟨p, coeff, _, back⟩ := tail_comparisons n hn
  let r (k : ℤ) := p (((n^2:ℕ):ℤ)-1-k)
  have co (k : ℕ) (hk : k ≤ n^2) : (P n).coeff (n^2-k) = r k+r ((k:ℤ)-1) := by
    rw [coeff]
    change _ = p (((n^2:ℕ):ℤ)-1-k) + p (((n^2:ℕ):ℤ)-1-((k:ℤ)-1))
    rw [show (((n^2:ℕ):ℤ)-1-(k:ℤ)) = ((n^2-k:ℕ):ℤ)-1 by omega,
      show (((n^2:ℕ):ℤ)-1-((k:ℤ)-1)) = ((n^2-k:ℕ):ℤ) by omega, add_comm]
  rw [co i (by omega), co j hj]
  exact interleaved_reflection r _ i j back (by omega) (by omega) (by omega) (by omega)

/-- Strict increase includes the step leaving the front center. -/
theorem front_step (n k : ℕ) (hn : 7 ≤ n) (hk : k ≤ (n^2+35)/4) :
    (P n).coeff k < (P n).coeff (k+1) := by
  by_cases h : k = 0
  · exact OMA.R_oeis_a039824_R1_H1_R1.front_increasing n k (k+1) (by omega) (by omega)
  obtain ⟨p, coeff, front, _⟩ := tail_comparisons n hn
  dsimp only at front
  have t := front ((k:ℤ)-1) ((k:ℤ)+1) (by omega) (by omega) (by omega)
  have ts := t.2 (by omega) (by omega) (by omega)
  rw [coeff k, coeff (k+1)]
  push_cast
  rw [add_sub_cancel_right]
  omega

/-- Read from the top degree downwards, the coefficients strictly increase from
    index 1 through the reverse center plus one. -/
theorem backward_step (n t : ℕ) (hn : 7 ≤ n) (ht : 1 ≤ t) (hc : t ≤ (n^2-n+4)/2)
    (hd : t+1 ≤ n^2) : (P n).coeff (n^2-t) < (P n).coeff (n^2-(t+1)) := by
  obtain ⟨p, coeff, _, back⟩ := tail_comparisons n hn
  dsimp only at back
  have e := back ((t:ℤ)-1) ((t:ℤ)+1) (by omega) (by omega) (by omega)
  have es := e.2 (by omega) (by omega) (by omega)
  rw [coeff, coeff]
  have a : ((n^2-t:ℕ):ℤ) = ((n^2:ℕ):ℤ)-1-((t:ℤ)-1) := by omega
  have b : ((n^2-(t+1):ℕ):ℤ)-1 = ((n^2:ℕ):ℤ)-1-((t:ℤ)+1) := by omega
  have c : ((n^2-t:ℕ):ℤ)-1 = ((n^2-(t+1):ℕ):ℤ) := by omega
  rw [b, ← c, a]
  omega

/-- Every maximizing degree lies in an explicit interval; no uniqueness
    assumption is needed. -/
theorem peak_location (n m : ℕ) (hn : 7 ≤ n) (hm : m ≤ n^2-5)
    (peak : ∀ k : ℕ, k ≤ n^2-5 → (P n).coeff k ≤ (P n).coeff m) :
    (n^2+35)/4 < m ∧ m < n^2-(n^2-n+4)/2 := by
  have big : 49 ≤ n^2 := by nlinarith
  constructor
  · by_contra! e
    have s := front_step n m hn e
    have := peak (m+1) (by omega)
    omega
  · by_contra! e
    have h := backward_step n (n^2-m) hn (by omega) (by omega) (by omega)
    have x : n^2-(n^2-m) = m := by omega
    have y := peak (n^2-(n^2-m+1)) (by omega)
    rw [x] at h
    omega

section FiniteRows

/-- Remove a lower endpoint of the interval and increase the lower bound for
    the remaining values. Successful termination certifies injectivity. -/
lemma peel_sound (a : ℕ → ℕ) (T : ℕ → ℕ → ℕ → Bool)
    (base : ∀ l v, T 0 l v = decide (v ≤ a l))
    (step : ∀ d l v, T (d+1) l v = if a l < a (l+d+1) then
        decide (v ≤ a l) && T d (l+1) (a l+1)
      else decide (v ≤ a (l+d+1)) && T d l (a (l+d+1)+1))
    (d l v : ℕ) (ok : T d l v = true) :
    (∀ k ∈ Set.Icc l (l+d), v ≤ a k) ∧ Set.InjOn a (Set.Icc l (l+d)) := by
  induction d generalizing l v with
  | zero =>
    rw [base, decide_eq_true_eq] at ok
    simpa using ok
  | succ d ih =>
    rw [step] at ok
    split at ok <;> simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
    · obtain ⟨lower, inj⟩ := ih (l+1) (a l+1) ok.2
      have rem (k : ℕ) (h : k ∈ Set.Icc l (l+(d+1))) (hne : k ≠ l) : k ∈ Set.Icc (l+1) (l+1+d) :=
        ⟨by have := h.1; omega, by have := h.2; omega⟩
      constructor
      · intro k hk
        by_cases he : k=l
        · simpa [he] using ok.1
        · exact ok.1.trans ((Nat.le_succ _).trans (lower k (rem k hk he)))
      · intro i hi j hj he
        by_cases ei : i=l
        · by_contra hne
          have := lower j (rem j hj (by omega))
          subst i
          omega
        by_cases ej : j=l
        · have := lower i (rem i hi ei)
          subst j
          omega
        exact inj (rem i hi ei) (rem j hj ej) he
    · obtain ⟨lower, inj⟩ := ih l (a (l+d+1)+1) ok.2
      have rem (k : ℕ) (h : k ∈ Set.Icc l (l+(d+1))) (hne : k ≠ l+d+1) : k ∈ Set.Icc l (l+d) :=
        ⟨h.1, by have := h.2; omega⟩
      constructor
      · intro k hk
        by_cases he : k=l+d+1
        · simpa [he] using ok.1
        · exact ok.1.trans ((Nat.le_succ _).trans (lower k (rem k hk he)))
      · intro i hi j hj he
        by_cases ei : i=l+d+1
        · by_contra hne
          have := lower j (rem j hj (by omega))
          rw [ei] at he
          omega
        by_cases ej : j=l+d+1
        · have := lower i (rem i hi ei)
          rw [ej] at he
          omega
        exact inj (rem i hi ei) (rem j hj ej) he

end FiniteRows

/-- With a base exceeding every coefficient, evaluation encodes the coefficient
    vector without carries. Dividing once by the base evaluates `divX`. -/
theorem coefficient_digit (b : ℕ) (hb : 0 < b) (k : ℕ) (p : ℕ[X])
    (bound : ∀ j, p.coeff j < b) : (p.eval b / b^k) % b = p.coeff k := by
  induction k generalizing p with
  | zero =>
    have e := congrArg (fun q : ℕ[X] => q.eval b) (divX_mul_X_add p)
    simp only [eval_add, eval_mul, eval_X, eval_C] at e
    rw [pow_zero, Nat.div_one, ← e, Nat.mul_comm (p.divX.eval b) b, Nat.mul_add_mod, Nat.mod_eq_of_lt (bound 0)]
  | succ k ih =>
    have e := congrArg (fun q : ℕ[X] => q.eval b) (divX_mul_X_add p)
    simp only [eval_add, eval_mul, eval_X, eval_C] at e
    have hd : p.eval b / b = p.divX.eval b := by
      rw [← e, Nat.mul_comm (p.divX.eval b) b, add_comm, Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt (bound 0), zero_add]
    rw [pow_succ', ← Nat.div_div_eq_div_mul, hd, ih _ (fun j => by rw [coeff_divX]; exact bound _), coeff_divX]

lemma coefficient_le_mass (p : ℕ[X]) (k : ℕ) : p.coeff k ≤ p.eval 1 := by
  by_cases h : k ≤ p.natDegree
  · rw [eval_eq_sum_range]
    simp only [one_pow, mul_one]
    exact single_le_sum (fun j _ => Nat.zero_le (p.coeff j)) (mem_range.mpr (by omega))
  · simp [coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < k)]

lemma total_mass (n : ℕ) : (P n).eval 1 = (n+1).factorial := by
  induction n with
  | zero => simp [P]
  | succ n ih =>
    rw [OMA.R_oeis_a039824_R1.product_step
      (factor := fun i => 1 + ∑ j ∈ range i, (X:ℕ[X])^(2*j+1)) (fun _ => rfl), eval_mul, ih,
      Nat.factorial_succ (n+1)]
    simp [eval_add, eval_finsetSum, mul_comm, Nat.add_comm]

theorem product_at_base (b n : ℕ) (hb : 2 ≤ b) : (P n).eval b =
    ∏ i ∈ range n, (1+b*((b^(2*(i+1))-1)/(b^2-1))) := by
  induction n with
  | zero => simp [P]
  | succ n ih =>
    rw [OMA.R_oeis_a039824_R1.product_step
      (factor := fun i => 1 + ∑ j ∈ range i, (X:ℕ[X])^(2*j+1)) (fun _ => rfl), eval_mul, ih, prod_range_succ]
    simp only [eval_add, eval_one, eval_finsetSum, eval_pow, eval_X]
    congr 2
    calc
      (∑ j ∈ range (n+1), b^(2*j+1)) = b*(∑ j ∈ range (n+1), (b^2)^j) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro j _
        rw [pow_succ, pow_mul, mul_comm]
      _ = _ := by rw [Nat.geomSum_eq (show 2 ≤ b^2 by nlinarith), ← pow_mul]

/-- Extract any coefficient of the original product directly from a binary
    shift of its value at `2^w`. -/
theorem packed_coefficient (n w k : ℕ) (hbase : 2 ≤ 2^w) (hwidth : (n+1).factorial < 2^w) :
    let b : ℕ := 2^w
    let z := ∏ i ∈ range n, (1+b*((b^(2*(i+1))-1)/(b^2-1)))
    (z >>> (w*k)) % b = (P n).coeff k := by
  dsimp only
  rw [← product_at_base _ _ hbase, Nat.shiftRight_eq_div_pow, pow_mul]
  exact coefficient_digit _ (by omega) k _ (fun j =>
    (coefficient_le_mass (P n) j).trans_lt ((total_mass n).symm ▸ hwidth))

/-- First isolate a small block of binary digits. This bounds the size of
    intermediate integers when checking a whole row of coefficients. -/
theorem block_digit (z w s k : ℕ) (hs : 0 < s) :
    let block := (z >>> (w*s*(k/s))) % 2^(w*s)
    (block >>> (w*(k%s))) % 2^w = (z >>> (w*k)) % 2^w := by
  dsimp only
  simp only [Nat.shiftRight_eq_div_pow]
  have hr := Nat.mod_lt k hs
  have power : (2:ℕ)^(w*s) = 2^(w*(k%s)) * 2^(w*(s-k%s)) := by
    rw [← pow_add, ← Nat.mul_add, Nat.add_sub_of_le hr.le]
  have dvd : (2:ℕ)^w ∣ 2^(w*(s-k%s)) :=
    pow_dvd_pow _ (by simpa only [Nat.mul_one] using Nat.mul_le_mul_left w (show 1 ≤ s-k%s by omega))
  rw [power, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ dvd, Nat.div_div_eq_div_mul, ← pow_add]
  rw [show w*s*(k/s)+w*(k%s) = w*k by
    calc w*s*(k/s)+w*(k%s) = w*((k%s)+s*(k/s)) := by ring
         _ = w*k := by rw [Nat.mod_add_div]]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 24000 in
/-- Check the full distinct-value conjecture, including comparisons across
    the maximum, for each input in the indicated finite range. -/
theorem exact_small_values (n : ℕ) (hn : 7 ≤ n) (hmax : n ≤ 64) : a n = n^2-3 := by
  let b : ℕ := 2^320
  let z (n : ℕ) := ∏ i ∈ range n, (1+b*((b^(2*(i+1))-1)/(b^2-1)))
  let val (n k : ℕ) :=
    let block := ((z n) >>> ((320*16)*(k/16))) % (2^(320*16))
    (block >>> (320*(k%16))) % b
  let T (c : ℕ → ℕ) : ℕ → ℕ → ℕ → Bool := Nat.rec (fun l v => decide (v ≤ c l))
    (fun d rest l v => if c l < c (l+d+1) then decide (v ≤ c l) && rest (l+1) (c l+1)
      else decide (v ≤ c (l+d+1)) && rest l (c (l+d+1)+1))
  have ok : T (val n) (n^2-5) 0 0 = true := by
    by_cases lim0 : n ≤ 28
    · have batch : ∀ t : Fin 22, let m := 7+t.val; T (val m) (m^2-5) 0 0 = true := by decide +kernel
      let t : Fin 22 := ⟨n-7, by omega⟩
      have h : 7+t.val = n := by dsimp [t]; omega
      simpa only [h] using batch t
    by_cases lim1 : n ≤ 40
    · have batch : ∀ t : Fin 12, let m := 29+t.val; T (val m) (m^2-5) 0 0 = true := by decide +kernel
      let t : Fin 12 := ⟨n-29, by omega⟩
      have h : 29+t.val = n := by dsimp [t]; omega
      simpa only [h] using batch t
    by_cases lim2 : n ≤ 48
    · have batch : ∀ t : Fin 8, let m := 41+t.val; T (val m) (m^2-5) 0 0 = true := by decide +kernel
      let t : Fin 8 := ⟨n-41, by omega⟩
      have h : 41+t.val = n := by dsimp [t]; omega
      simpa only [h] using batch t
    by_cases lim3 : n ≤ 52
    · have batch : ∀ t : Fin 4, let m := 49+t.val; T (val m) (m^2-5) 0 0 = true := by decide +kernel
      let t : Fin 4 := ⟨n-49, by omega⟩
      have h : 49+t.val = n := by dsimp [t]; omega
      simpa only [h] using batch t
    by_cases lim4 : n ≤ 56
    · have batch : ∀ t : Fin 4, let m := 53+t.val; T (val m) (m^2-5) 0 0 = true := by decide +kernel
      let t : Fin 4 := ⟨n-53, by omega⟩
      have h : 53+t.val = n := by dsimp [t]; omega
      simpa only [h] using batch t
    by_cases lim5 : n ≤ 60
    · have batch : ∀ t : Fin 4, let m := 57+t.val; T (val m) (m^2-5) 0 0 = true := by decide +kernel
      let t : Fin 4 := ⟨n-57, by omega⟩
      have h : 57+t.val = n := by dsimp [t]; omega
      simpa only [h] using batch t
    have batch : ∀ t : Fin 4, let m := 61+t.val; T (val m) (m^2-5) 0 0 = true := by decide +kernel
    let t : Fin 4 := ⟨n-61, by omega⟩
    have h : 61+t.val = n := by dsimp [t]; omega
    simpa only [h] using batch t
  have sound := (peel_sound (val n) (T (val n)) (fun _ _ => rfl) (fun _ _ _ => rfl)
    (n^2-5) 0 0 ok).2
  have digits (k : ℕ) : val n k = (P n).coeff k := by
    have bound : (65:ℕ).factorial < 2^320 := by decide +kernel
    have hw : (n+1).factorial < 2^320 := (Nat.factorial_le (Nat.succ_le_succ hmax)).trans_lt bound
    exact (block_digit (z n) 320 16 k (by decide)).trans (packed_coefficient n 320 k (by decide +kernel) hw)
  apply (OMA.R_oeis_a039824_R1.core_iff n hn).2
  simpa only [Nat.zero_add, funext digits] using sound

/-- Inside the central interval, a weakly falling adjacent pair is followed by
    another weakly falling pair. -/
def H1 : Prop :=
  ∀ n k : ℕ, 65 ≤ n → (n^2+35)/4 < k → k+2 < n^2-(n^2-n+4)/2 →
    (P n).coeff (k+1) ≤ (P n).coeff k → (P n).coeff (k+2) ≤ (P n).coeff (k+1)

/-- An adjacent tie in the central interval is strictly below some coefficient
    in the interval on which the original problem takes a maximum. -/
def H2 : Prop :=
  ∀ n k : ℕ, 65 ≤ n → (n^2+35)/4 < k → k+1 < n^2-(n^2-n+4)/2 →
    (P n).coeff k = (P n).coeff (k+1) →
    ∃ t : ℕ, t ≤ n^2-5 ∧ (P n).coeff k < (P n).coeff t

/-- Positive log-concavity on just the central interval suffices for H1. -/
theorem propagation_of_log_concavity
    (h : ∀ n k : ℕ, 65 ≤ n → (n^2+35)/4 < k → k+2 < n^2-(n^2-n+4)/2 →
      (P n).coeff k * (P n).coeff (k+2) ≤ ((P n).coeff (k+1))^2) : H1 := by
  intro n k hn lo hi fall
  have big : 7*n ≤ n^2 := by simpa [sq] using Nat.mul_le_mul_right n (show 7 ≤ n by omega)
  have pos := OMA.R_oeis_a039824_R1.interior_lower
    (factor := fun i => 1 + ∑ j ∈ range i, (X:ℕ[X])^(2*j+1)) (fun _ => rfl)
    n (by omega) (k+1) (by omega) (by omega)
  have t := h n k hn lo hi
  rw [sq] at t
  have m := Nat.mul_le_mul_right ((P n).coeff (k+2)) fall
  by_contra! rise
  have s := Nat.mul_lt_mul_of_pos_left rise (show 0 < (P n).coeff (k+1) by omega)
  omega

lemma descending_run (c : ℕ → ℕ) {k m : ℕ} (km : k < m) (first : c (k+1) ≤ c k)
    (propagates : ∀ j, k ≤ j → j+2 ≤ m → c (j+1) ≤ c j → c (j+2) ≤ c (j+1)) :
    c m ≤ c (k+1) := by
  have step (j : ℕ) (hj : k ≤ j) : j+1 ≤ m → c (j+1) ≤ c j := by
    induction j, hj using Nat.le_induction with
    | base => exact fun _ => first
    | succ j hj ih => exact fun h => propagates j hj h (ih (by omega))
  have go (j : ℕ) (hj : k+1 ≤ j) : j ≤ m → c j ≤ c (k+1) := by
    induction j, hj using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ j hj ih => exact fun h => (step j (by omega) h).trans (ih (by omega))
  exact go m km le_rfl

/-- Above the finite verification range, the two central hypotheses imply
    strict increase up to every maximum. -/
theorem increasing_to_peak (h₁ : H1) (h₂ : H2) (n m : ℕ) (hn : 65 ≤ n) (hm : m ≤ n^2-5)
    (peak : ∀ k : ℕ, k ≤ n^2-5 → (P n).coeff k ≤ (P n).coeff m)
    (i j : ℕ) (ij : i < j) (jm : j ≤ m) : (P n).coeff i < (P n).coeff j := by
  have loc := peak_location n m (by omega) hm peak
  have up (k : ℕ) (km : k < m) : (P n).coeff k < (P n).coeff (k+1) := by
    by_cases early : k ≤ (n^2+35)/4
    · exact front_step n k (by omega) early
    by_contra! fall
    have end_le := descending_run (P n).coeff km fall
      (fun t kt tm => h₁ n t hn (by omega) (by omega))
    have begin_le := peak k (by omega)
    have eq : (P n).coeff k = (P n).coeff (k+1) := by omega
    obtain ⟨t, ht, larger⟩ := h₂ n k hn (by omega) (by omega) eq
    have := peak t ht
    omega
  induction j, ij using Nat.le_induction with
  | base => exact up i (by omega)
  | succ j hj ih => exact (ih (by omega)).trans (up j (by omega))

theorem main : H1 → H2 → OMA.R_oeis_a039824_R1_H1_R1.H1 := by
  intro h₁ h₂ n m i j hn hm peak hi hj _
  by_cases small : n ≤ 64
  · have distinct := (OMA.R_oeis_a039824_R1.core_iff n hn).1 (exact_small_values n hn small)
    intro e
    have eq : i = j := distinct ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ e
    omega
  · exact (increasing_to_peak h₁ h₂ n m (by omega) hm peak i j hi hj).ne

end OMA.R_oeis_a039824_R1_H1_R1_H1_R1
