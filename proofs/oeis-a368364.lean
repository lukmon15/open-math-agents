import OMAStatements.S_oeis_a368364

/-!
Proof of the A368364 generating function. For b >= 2, k >= 3, N = b^k, a start s in the window
[N - b^2, N - 1] is written s = b*w + v with u = b^(k-1) - w in [1, b] and v < b. One comma step
from such s either crosses N, ends the sequence, or moves to the state (u - v - 1, v - 1)
(or to a state with last digit b - 1, which always crosses). By strong induction on u the
failing states are exactly those with v + 2 <= b and u = (n^2+3n)/2 + n*i, v = i + n for some
n >= 1. This gives a bijection with the pairs (n, i), n >= 1, (n^2+3n)/2 + n*i <= b, minus the
pair (1, b - 2), and the generating function follows by comparing coefficients.
-/

namespace OMA.Aux_oeis_a368364
open OMA.S_oeis_a368364 PowerSeries
open scoped Classical PowerSeries.WithPiTopology

theorem seq_succ' (b s j : ℕ) :
    commaSeq b s (j + 1) = (commaNext b s).bind (fun y => commaSeq b y j) := by
  induction j generalizing s with
  | zero => simp [commaSeq]
  | succ j ih =>
    rw [commaSeq, ih, Option.bind_assoc]
    rfl

theorem reaches_iff (b s N : ℕ) :
    Reaches b s N ↔ N ≤ s ∨ ∃ y, commaNext b s = some y ∧ Reaches b y N := by
  constructor
  · rintro ⟨j, x, hj, hx⟩
    cases j with
    | zero =>
      simp [commaSeq] at hj
      subst hj; exact Or.inl hx
    | succ j =>
      rw [seq_succ'] at hj
      right
      cases h : commaNext b s with
      | none => simp [h] at hj
      | some y =>
        simp only [h, Option.bind_some] at hj
        exact ⟨y, rfl, j, x, hj, hx⟩
  · rintro (h | ⟨y, hy, j, x, hj, hx⟩)
    · exact ⟨0, s, rfl, h⟩
    · refine ⟨j + 1, x, ?_, hx⟩
      rw [seq_succ', hy, Option.bind_some, hj]

theorem lead_hi {b k z : ℕ} (hb : 2 ≤ b) (hk : 1 ≤ k) (h1 : (b - 1) * b ^ (k - 1) ≤ z)
    (h2 : z < b ^ k) : leadDigit b z = b - 1 := by
  have hpos : 0 < b ^ (k - 1) := by positivity
  have hk' : b ^ k = b * b ^ (k - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hlog : Nat.log b z = k - 1 := by
    apply Nat.log_eq_of_pow_le_of_lt_pow
    · calc b ^ (k - 1) = 1 * b ^ (k - 1) := (one_mul _).symm
        _ ≤ (b - 1) * b ^ (k - 1) := Nat.mul_le_mul_right _ (by omega)
        _ ≤ z := h1
    · rw [show k - 1 + 1 = k by omega]; exact h2
  unfold leadDigit
  rw [hlog]
  apply Nat.div_eq_of_lt_le h1
  rw [show b - 1 + 1 = b by omega, ← hk']; exact h2

theorem lead_lo {b k z : ℕ} (hb : 2 ≤ b) (h1 : b ^ k ≤ z) (h2 : z < 2 * b ^ k) :
    leadDigit b z = 1 := by
  have hpos : 0 < b ^ k := by positivity
  have hlog : Nat.log b z = k := by
    apply Nat.log_eq_of_pow_le_of_lt_pow h1
    rw [pow_succ]
    calc z < 2 * b ^ k := h2
      _ ≤ b ^ k * b := by rw [mul_comm]; exact Nat.mul_le_mul_left _ hb
  unfold leadDigit
  rw [hlog]
  apply Nat.div_eq_of_lt_le (by omega) (by omega)

/-- basic bounds in the window -/
theorem window {b k x : ℕ} (hb : 2 ≤ b) (hk : 3 ≤ k) (hx1 : b ^ k - b ^ 2 ≤ x) :
    (b - 1) * b ^ (k - 1) ≤ x ∧ b ^ 2 ≤ b ^ k ∧ b * (x % b) + b ≤ b ^ 2 := by
  have hk' : b ^ k = b * b ^ (k - 1) := by
    rw [← pow_succ']; congr 1; omega
  have h2 : b ^ 2 ≤ b ^ (k - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have h3 : (b - 1) * b ^ (k - 1) = b * b ^ (k - 1) - b ^ (k - 1) := by
    rw [Nat.sub_mul, one_mul]
  have h4 : b ^ (k - 1) ≤ b * b ^ (k - 1) := Nat.le_mul_of_pos_left _ (by omega)
  have h5 : b ^ 2 ≤ b ^ k := Nat.pow_le_pow_right (by omega) (by omega)
  have h6 : b * (x % b + 1) ≤ b * b := Nat.mul_le_mul_left _ (Nat.mod_lt _ (by omega))
  have h7 : b ^ 2 = b * b := sq b
  refine ⟨?_, h5, ?_⟩
  · rw [h3]; omega
  · rw [mul_add, mul_one] at h6; omega

theorem next_cross {b k x : ℕ} (hb : 2 ≤ b) (hk : 3 ≤ k) (hx1 : b ^ k - b ^ 2 ≤ x)
    (hx2 : x < b ^ k) (h : b ^ k ≤ x + b * (x % b) + 1) :
    commaNext b x = some (x + b * (x % b) + 1) := by
  obtain ⟨w1, w2, w3⟩ := window hb hk hx1
  have hA : Admissible b x 1 := ⟨le_refl _, by omega, lead_lo hb h (by omega)⟩
  have hex : ∃ y, Admissible b x y := ⟨1, hA⟩
  unfold commaNext
  rw [dif_pos hex]
  congr 2
  rw [Nat.find_eq_iff]
  refine ⟨hA, fun n hn hn' => ?_⟩
  have := hn'.1; omega

theorem next_go {b k x : ℕ} (hb : 2 ≤ b) (hk : 3 ≤ k) (hx1 : b ^ k - b ^ 2 ≤ x)
    (h : x + b * (x % b) + (b - 1) < b ^ k) :
    commaNext b x = some (x + b * (x % b) + (b - 1)) := by
  obtain ⟨w1, w2, w3⟩ := window hb hk hx1
  have hA : Admissible b x (b - 1) :=
    ⟨by omega, by omega, lead_hi hb (by omega) (by omega) h⟩
  have hex : ∃ y, Admissible b x y := ⟨b - 1, hA⟩
  unfold commaNext
  rw [dif_pos hex]
  congr 2
  rw [Nat.find_eq_iff]
  refine ⟨hA, fun n hn hn' => ?_⟩
  obtain ⟨a1, a2, a3⟩ := hn'
  rw [lead_hi (k := k) hb (by omega) (by omega) (by omega)] at a3
  omega

theorem next_stop {b k x : ℕ} (hb : 2 ≤ b) (hk : 3 ≤ k) (hx1 : b ^ k - b ^ 2 ≤ x)
    (h1 : x + b * (x % b) + 1 < b ^ k) (h2 : b ^ k ≤ x + b * (x % b) + (b - 1)) :
    commaNext b x = none := by
  obtain ⟨w1, w2, w3⟩ := window hb hk hx1
  have hex : ¬ ∃ y, Admissible b x y := by
    rintro ⟨y, a1, a2, a3⟩
    by_cases hy : x + b * (x % b) + y < b ^ k
    · rw [lead_hi (k := k) hb (by omega) (by omega) hy] at a3
      omega
    · rw [lead_lo (k := k) hb (by omega) (by omega)] at a3
      omega
  unfold commaNext
  rw [dif_neg hex]

theorem reaches_step {b x y N : ℕ} (hx : x < N) (h : commaNext b x = some y) :
    Reaches b x N ↔ Reaches b y N := by
  rw [reaches_iff b x N, h]
  constructor
  · rintro (h1 | ⟨z, hz, hr⟩)
    · omega
    · cases hz; exact hr
  · intro hr; exact Or.inr ⟨y, rfl, hr⟩

theorem not_reaches_stop {b x N : ℕ} (hx : x < N) (h : commaNext b x = none) :
    ¬ Reaches b x N := by
  rw [reaches_iff b x N, h]
  rintro (h1 | ⟨z, hz, hr⟩)
  · omega
  · cases hz

/-- triangular-type numbers (n^2+3n)/2 -/
theorem T_succ (n : ℕ) : ((n + 1) ^ 2 + 3 * (n + 1)) / 2 = (n ^ 2 + 3 * n) / 2 + n + 2 := by
  have : (n + 1) ^ 2 = n ^ 2 + 2 * n + 1 := by ring
  rw [this]; omega

theorem T_ge {n : ℕ} (hn : 1 ≤ n) : n + 1 ≤ (n ^ 2 + 3 * n) / 2 := by
  have : n ≤ n ^ 2 := by nlinarith
  omega

theorem T_ge2 {n : ℕ} (hn : 2 ≤ n) : n + 2 ≤ (n ^ 2 + 3 * n) / 2 := by
  have : 2 * n ≤ n ^ 2 := by nlinarith
  omega

/-- the failing states -/
def P (b u v : ℕ) : Prop :=
  v + 2 ≤ b ∧ ∃ n i, 1 ≤ n ∧ u = (n ^ 2 + 3 * n) / 2 + n * i ∧ v = i + n

theorem P_lt {b u v : ℕ} (h : P b u v) : v + 1 ≤ u := by
  obtain ⟨_, n, i, hn, rfl, rfl⟩ := h
  have := T_ge hn
  have : i ≤ n * i := Nat.le_mul_of_pos_left _ hn
  omega

theorem P_v {b u v : ℕ} (h : P b u v) : 1 ≤ v ∧ v + 2 ≤ b := by
  obtain ⟨h1, n, i, hn, rfl, rfl⟩ := h
  exact ⟨by omega, h1⟩

theorem P_base {b v : ℕ} : P b (v + 1) v ↔ 1 ≤ v ∧ v + 2 ≤ b := by
  constructor
  · exact P_v
  · rintro ⟨h1, h2⟩
    refine ⟨h2, 1, v - 1, le_refl _, ?_, ?_⟩
    · norm_num; omega
    · omega

theorem P_rec {b u v : ℕ} (h1 : v + 2 ≤ u) (h2 : u ≤ b) (h3 : 1 ≤ v) :
    P b u v ↔ P b (u - v - 1) (v - 1) := by
  constructor
  · rintro ⟨hb, n, i, hn, hu, hv⟩
    rcases Nat.lt_or_ge n 2 with hn2 | hn2
    · have : n = 1 := by omega
      subst this
      norm_num at hu
      omega
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      refine ⟨by omega, m, i, by omega, ?_, by omega⟩
      rw [T_succ, add_mul, one_mul] at hu
      omega
  · rintro ⟨hb, m, i, hm, hu, hv⟩
    refine ⟨by omega, m + 1, i, by omega, ?_, by omega⟩
    rw [T_succ, add_mul, one_mul]
    omega

theorem mod_eq {b w v : ℕ} (hv : v < b) : (b * w + v) % b = v := by
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hv]

theorem cross_state {b k M u w v : ℕ} (hb : 2 ≤ b) (hk : 3 ≤ k) (hN : b ^ k = b * M)
    (hwu : w + u = M) (hu1 : 1 ≤ u) (hub : u ≤ b) (hv : v < b)
    (hc : u ≤ v ∨ (u = v + 1 ∧ v + 1 = b)) : Reaches b (b * w + v) (b ^ k) := by
  have hmod := mod_eq (w := w) hv
  have hbM : b * M = b * w + b * u := by rw [← hwu, mul_add]
  have hbu1 : b * 1 ≤ b * u := Nat.mul_le_mul_left _ hu1
  have hbub : b * u ≤ b * b := Nat.mul_le_mul_left _ hub
  have hsq : b ^ 2 = b * b := sq b
  have hcr : b ^ k ≤ b * w + v + b * ((b * w + v) % b) + 1 := by
    rw [hmod]
    rcases hc with hc | ⟨rfl, hc⟩
    · have : b * u ≤ b * v := Nat.mul_le_mul_left _ hc
      omega
    · have : b * (v + 1) = b * v + b := by ring
      omega
  rw [reaches_iff, next_cross hb hk (by omega) (by omega) hcr]
  exact Or.inr ⟨_, rfl, 0, _, rfl, hcr⟩

theorem core {b k M : ℕ} (hb : 2 ≤ b) (hk : 3 ≤ k) (hN : b ^ k = b * M) :
    ∀ u w v, w + u = M → 1 ≤ u → u ≤ b → v < b →
      (¬ Reaches b (b * w + v) (b ^ k) ↔ P b u v) := by
  intro u
  induction u using Nat.strong_induction_on with
  | _ u ih =>
  intro w v hwu hu1 hub hv
  have hmod := mod_eq (w := w) hv
  have hbM : b * M = b * w + b * u := by rw [← hwu, mul_add]
  have hbu1 : b * 1 ≤ b * u := Nat.mul_le_mul_left _ hu1
  have hbub : b * u ≤ b * b := Nat.mul_le_mul_left _ hub
  have hsq : b ^ 2 = b * b := sq b
  have hx1 : b ^ k - b ^ 2 ≤ b * w + v := by omega
  have hx2 : b * w + v < b ^ k := by omega
  by_cases hc : u ≤ v ∨ (u = v + 1 ∧ v + 1 = b)
  · have hr := cross_state hb hk hN hwu hu1 hub hv hc
    simp only [hr, not_true_eq_false, false_iff]
    intro hP
    have := P_lt hP
    have := P_v hP
    omega
  · rcases Nat.lt_or_ge u (v + 2) with hlt | hge
    · -- u = v + 1
      have hu : u = v + 1 := by omega
      subst hu
      have hbv : b * (v + 1) = b * v + b := by ring
      rcases Nat.eq_zero_or_pos v with hv0 | hv0
      · subst hv0
        have hgo : b * w + 0 + b * ((b * w + 0) % b) + (b - 1) < b ^ k := by
          rw [hmod]; omega
        rw [reaches_step hx2 (next_go hb hk hx1 hgo)]
        have hr := cross_state (u := 1) (w := w) (v := b - 1) hb hk hN hwu (le_refl _)
          (by omega) (by omega) (by omega)
        rw [hmod, mul_zero, add_zero, add_zero]
        simp only [hr, not_true_eq_false, false_iff]
        intro hP; have := P_v hP; omega
      · have hs1 : b * w + v + b * ((b * w + v) % b) + 1 < b ^ k := by
          rw [hmod]; omega
        have hs2 : b ^ k ≤ b * w + v + b * ((b * w + v) % b) + (b - 1) := by
          rw [hmod]; omega
        have hnr := not_reaches_stop hx2 (next_stop hb hk hx1 hs1 hs2)
        simp only [hnr, not_false_eq_true, true_iff]
        exact P_base.2 ⟨hv0, by omega⟩
    · -- u ≥ v + 2
      have hbv : b * (v + 2) ≤ b * u := Nat.mul_le_mul_left _ hge
      have hbv' : b * (v + 2) = b * v + 2 * b := by ring
      have hgo : b * w + v + b * ((b * w + v) % b) + (b - 1) < b ^ k := by
        rw [hmod]; omega
      rw [reaches_step hx2 (next_go hb hk hx1 hgo), hmod]
      rcases Nat.eq_zero_or_pos v with hv0 | hv0
      · subst hv0
        have hr := cross_state (u := u) (w := w) (v := b - 1) hb hk hN hwu hu1
          hub (by omega) (by omega)
        rw [mul_zero, add_zero, add_zero]
        simp only [hr, not_true_eq_false, false_iff]
        intro hP; have := P_v hP; omega
      · have he : b * w + v + b * v + (b - 1) = b * (w + v + 1) + (v - 1) := by
          have : b * (w + v + 1) = b * w + b * v + b := by ring
          omega
        rw [he, P_rec hge hub hv0]
        exact ih (u - v - 1) (by omega) (w + v + 1) (v - 1) (by omega) (by omega)
          (by omega) (by omega)

def Rset (b : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (b + 1)) ×ˢ (Finset.range (b + 1))).filter
    (fun p => 1 ≤ p.1 ∧ (p.1 ^ 2 + 3 * p.1) / 2 + p.1 * p.2 ≤ b)

theorem two_T (n : ℕ) : 2 * ((n ^ 2 + 3 * n) / 2) = n ^ 2 + 3 * n := by
  apply Nat.two_mul_div_two_of_even
  have := Nat.even_mul_succ_self n
  rw [show n ^ 2 + 3 * n = n * (n + 1) + 2 * n by ring]
  exact this.add (even_two_mul n)

theorem T_inj {n1 i1 n2 i2 : ℕ}
    (e1 : (n1 ^ 2 + 3 * n1) / 2 + n1 * i1 = (n2 ^ 2 + 3 * n2) / 2 + n2 * i2)
    (e2 : i1 + n1 = i2 + n2) : n1 = n2 ∧ i1 = i2 := by
  have h1 := two_T n1
  have h2 := two_T n2
  have e1' : 2 * ((n1 ^ 2 + 3 * n1) / 2) + 2 * n1 * i1 =
      2 * ((n2 ^ 2 + 3 * n2) / 2) + 2 * n2 * i2 := by
    rw [mul_assoc, mul_assoc, ← mul_add, ← mul_add, e1]
  set T1 := (n1 ^ 2 + 3 * n1) / 2
  set T2 := (n2 ^ 2 + 3 * n2) / 2
  have key : ((n1 : ℤ) - n2) * (3 + 2 * i2 + n2 - n1) = 0 := by
    have e1z : (2 * T1 + 2 * n1 * i1 : ℤ) = 2 * T2 + 2 * n2 * i2 := by exact_mod_cast e1'
    have h1z : (2 * T1 : ℤ) = n1 ^ 2 + 3 * n1 := by exact_mod_cast h1
    have h2z : (2 * T2 : ℤ) = n2 ^ 2 + 3 * n2 := by exact_mod_cast h2
    have e2z : (i1 + n1 : ℤ) = i2 + n2 := by exact_mod_cast e2
    linear_combination e1z - h1z + h2z - 2 * (n1 : ℤ) * e2z
  rcases mul_eq_zero.1 key with h | h
  · have : n1 = n2 := by omega
    exact ⟨this, by omega⟩
  · omega

theorem count {b k : ℕ} (hb : 2 ≤ b) (hk : 3 ≤ k) : A b k + 1 = (Rset b).card := by
  set M := b ^ (k - 1) with hMdef
  have hN : b ^ k = b * M := by
    rw [hMdef, ← pow_succ']; congr 1; omega
  have hbM : b ≤ M := by
    calc b = b ^ 1 := (pow_one b).symm
      _ ≤ M := Nat.pow_le_pow_right (by omega) (by omega)
  have hsq : b ^ 2 = b * b := sq b
  have hmem : ((1 : ℕ), b - 2) ∈ Rset b := by
    simp only [Rset, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    norm_num; omega
  have hcard : A b k = ((Rset b).erase (1, b - 2)).card := by
    unfold A
    symm
    apply Finset.card_bij
      (fun p _ => b * (M - ((p.1 ^ 2 + 3 * p.1) / 2 + p.1 * p.2)) + (p.2 + p.1))
    · rintro ⟨n, i⟩ hp
      simp only [Rset, Finset.mem_erase, Finset.mem_filter, Finset.mem_product,
        Finset.mem_range, ne_eq, Prod.mk.injEq] at hp
      obtain ⟨hne, ⟨hn1, hi1⟩, hn, hu⟩ := hp
      set u := (n ^ 2 + 3 * n) / 2 + n * i with hudef
      have hni : i ≤ n * i := Nat.le_mul_of_pos_left _ hn
      have hT := T_ge hn
      have hv2 : i + n + 2 ≤ b := by
        rcases Nat.lt_or_ge n 2 with hn2 | hn2
        · have : n = 1 := by omega
          subst this
          norm_num at hudef
          omega
        · have := T_ge2 hn2
          omega
      have hwu : (M - u) + u = M := by omega
      have hcore := core hb hk hN u (M - u) (i + n) hwu (by omega) hu (by omega)
      have hP : P b u (i + n) := ⟨hv2, n, i, hn, rfl, rfl⟩
      have hbu : b * u ≤ b * b := Nat.mul_le_mul_left _ hu
      have hbu1 : b * 1 ≤ b * u := Nat.mul_le_mul_left _ (by omega)
      have hsplit : b * M = b * (M - u) + b * u := by rw [← mul_add, hwu]
      simp only [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨by omega, by omega⟩, hcore.2 hP⟩
    · rintro ⟨n1, i1⟩ hp1 ⟨n2, i2⟩ hp2 heq
      simp only [Rset, Finset.mem_erase, Finset.mem_filter, Finset.mem_product,
        Finset.mem_range, ne_eq, Prod.mk.injEq] at hp1 hp2
      obtain ⟨-, ⟨hn1, hi1⟩, hn1', hu1⟩ := hp1
      obtain ⟨-, ⟨hn2, hi2⟩, hn2', hu2⟩ := hp2
      simp only at heq
      have hv1 : i1 + n1 < b := by
        have := T_ge hn1'; have : i1 ≤ n1 * i1 := Nat.le_mul_of_pos_left _ hn1'; omega
      have hv2 : i2 + n2 < b := by
        have := T_ge hn2'; have : i2 ≤ n2 * i2 := Nat.le_mul_of_pos_left _ hn2'; omega
      have hmod := congrArg (· % b) heq
      simp only [mod_eq hv1, mod_eq hv2] at hmod
      have hdiv := congrArg (· / b) heq
      simp only [Nat.mul_add_div (by omega : 0 < b), Nat.div_eq_of_lt hv1,
        Nat.div_eq_of_lt hv2] at hdiv
      have := T_inj (by omega) hmod
      simp [this.1, this.2]
    · intro s hs
      simp only [Finset.mem_filter, Finset.mem_Icc] at hs
      obtain ⟨⟨hs1, hs2⟩, hnr⟩ := hs
      have hdm := Nat.div_add_mod s b
      have hvb : s % b < b := Nat.mod_lt _ (by omega)
      have hw1 : s / b < M := by
        rw [Nat.div_lt_iff_lt_mul (by omega)]
        rw [hN] at hs2
        have : 0 < b * M := by positivity
        rw [mul_comm]; omega
      have hw2 : M - b ≤ s / b := by
        rw [Nat.le_div_iff_mul_le (by omega)]
        have : (M - b) * b = b * M - b * b := by
          rw [Nat.sub_mul, mul_comm]
        rw [hN] at hs1
        omega
      have hwu : s / b + (M - s / b) = M := by omega
      have hcore := core hb hk hN (M - s / b) (s / b) (s % b) hwu (by omega) (by omega) hvb
      rw [hdm] at hcore
      obtain ⟨hv2, n, i, hn, hu, hv⟩ := hcore.1 hnr
      refine ⟨(n, i), ?_, ?_⟩
      · simp only [Rset, Finset.mem_erase, Finset.mem_filter, Finset.mem_product,
          Finset.mem_range, ne_eq, Prod.mk.injEq]
        have : i ≤ n * i := Nat.le_mul_of_pos_left _ hn
        refine ⟨by omega, ⟨by omega, by omega⟩, hn, by omega⟩
      · simp only
        rw [← hu, ← hv, show M - (M - s / b) = s / b by omega, hdm]
  rw [hcard, Finset.card_erase_of_mem hmem]
  have : 0 < (Rset b).card := Finset.card_pos.2 ⟨_, hmem⟩
  omega

theorem inv_geom {n : ℕ} (hn : 1 ≤ n) :
    ((1 : PowerSeries ℚ) - X ^ n)⁻¹ = PowerSeries.mk (fun j => if n ∣ j then 1 else 0) := by
  symm
  rw [PowerSeries.eq_inv_iff_mul_eq_one]
  · rw [mul_sub, mul_one]
    ext j
    rw [map_sub, coeff_mul_X_pow', coeff_mk, coeff_one]
    by_cases hj : n ≤ j
    · rw [if_pos hj, coeff_mk]
      have hj0 : j ≠ 0 := by omega
      rw [if_neg hj0]
      have : n ∣ j ↔ n ∣ j - n := by
        conv_lhs => rw [show j = j - n + n by omega]
        exact Nat.dvd_add_self_right
      by_cases h : n ∣ j
      · rw [if_pos h, if_pos (this.1 h)]; ring
      · rw [if_neg h, if_neg (fun h' => h (this.2 h'))]; ring
    · rw [if_neg hj, sub_zero]
      by_cases hj0 : j = 0
      · subst hj0; simp
      · rw [if_neg hj0, if_neg]
        intro h
        exact hj (Nat.le_of_dvd (by omega) h)
  · simp
    rw [zero_pow (by omega)]
    norm_num

theorem coeff_summand (n j : ℕ) :
    coeff j (summand n) = if n = 0 then 0 else
      if (n ^ 2 + 3 * n) / 2 ≤ j then (if n ∣ j - (n ^ 2 + 3 * n) / 2 then 1 else 0) else 0 := by
  unfold summand
  by_cases hn : n = 0
  · simp [hn]
  · rw [if_neg hn, if_neg hn, inv_geom (by omega), coeff_X_pow_mul']
    split_ifs <;> simp_all

theorem coeff_tsum (j : ℕ) :
    coeff j (∑' n : ℕ, summand n) = ∑ n ∈ Finset.range (j + 1), coeff j (summand n) := by
  have hs : HasSum summand
      (PowerSeries.mk fun d => ∑ n ∈ Finset.range (d + 1), coeff d (summand n)) := by
    rw [PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]
    intro d
    rw [coeff_mk]
    apply hasSum_sum_of_ne_finset_zero
    intro n hn
    rw [Finset.mem_range] at hn
    rw [coeff_summand, if_neg (by omega)]
    have := T_ge (n := n) (by omega)
    rw [if_neg (by omega)]
  rw [hs.tsum_eq, coeff_mk]

theorem single_count {n m B : ℕ} (hn : 1 ≤ n) (hB : m < B) :
    (∑ i ∈ Finset.range B, if 1 ≤ n ∧ (n ^ 2 + 3 * n) / 2 + n * i = m then 1 else 0 : ℕ) =
      if (n ^ 2 + 3 * n) / 2 ≤ m then (if n ∣ m - (n ^ 2 + 3 * n) / 2 then 1 else 0) else 0 := by
  split_ifs with h1 h2
  · obtain ⟨q, hq⟩ := h2
    rw [Finset.sum_eq_single q]
    · rw [if_pos ⟨hn, by omega⟩]
    · intro i _ hi
      rw [if_neg]
      rintro ⟨-, h⟩
      apply hi
      have : n * i = n * q := by omega
      exact Nat.eq_of_mul_eq_mul_left (by omega) this
    · intro hq'
      exfalso; apply hq'
      rw [Finset.mem_range]
      have : q ≤ n * q := Nat.le_mul_of_pos_left _ hn
      omega
  · apply Finset.sum_eq_zero
    intro i _
    rw [if_neg]
    rintro ⟨-, h⟩
    exact h2 ⟨i, by omega⟩
  · apply Finset.sum_eq_zero
    intro i _
    rw [if_neg]
    rintro ⟨-, h⟩
    omega

theorem card_Rset (t : ℕ) : (Rset t).card =
    ∑ n ∈ Finset.range (t + 1), ∑ i ∈ Finset.range (t + 1),
      (if 1 ≤ n ∧ (n ^ 2 + 3 * n) / 2 + n * i ≤ t then 1 else 0 : ℕ) := by
  rw [Rset, Finset.card_filter, Finset.sum_product]

theorem card_Rset_ext (t : ℕ) : (Rset t).card =
    ∑ n ∈ Finset.range (t + 2), ∑ i ∈ Finset.range (t + 2),
      (if 1 ≤ n ∧ (n ^ 2 + 3 * n) / 2 + n * i ≤ t then 1 else 0 : ℕ) := by
  rw [card_Rset, Finset.sum_range_succ _ (t + 1)]
  have h0 : (∑ i ∈ Finset.range (t + 2),
      (if 1 ≤ t + 1 ∧ ((t + 1) ^ 2 + 3 * (t + 1)) / 2 + (t + 1) * i ≤ t then 1 else 0 : ℕ)) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    rw [if_neg]
    have := T_ge (n := t + 1) (by omega)
    omega
  rw [h0, add_zero]
  apply Finset.sum_congr rfl
  intro n _
  rw [Finset.sum_range_succ _ (t + 1), if_neg, add_zero]
  rintro ⟨hn, h⟩
  have : t + 1 ≤ n * (t + 1) := Nat.le_mul_of_pos_left _ hn
  omega

theorem card_Rset_succ (t : ℕ) : (Rset (t + 1)).card = (Rset t).card +
    ∑ n ∈ Finset.range (t + 2), (if n = 0 then 0 else
      if (n ^ 2 + 3 * n) / 2 ≤ t + 1 then
        (if n ∣ t + 1 - (n ^ 2 + 3 * n) / 2 then 1 else 0) else 0 : ℕ) := by
  rw [card_Rset (t + 1), card_Rset_ext t, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro n _
  by_cases hn : n = 0
  · subst hn; simp
  · rw [if_neg hn, ← single_count (B := t + 2) (by omega) (by omega), ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    split_ifs <;> omega

theorem gf : ∀ k : ℕ, 3 ≤ k →
    PowerSeries.mk (fun n => if 2 ≤ n then (A n k : ℚ) else 0) =
      ((∑' n : ℕ, summand n) - X ^ 2) * (1 - X)⁻¹ := by
  intro k hk
  rw [PowerSeries.eq_mul_inv_iff_mul_eq (by simp)]
  have hA : ∀ t, (if 2 ≤ t then (A t k : ℚ) else 0) =
      ((Rset t).card : ℚ) - (if 2 ≤ t then 1 else 0) := by
    intro t
    split_ifs with ht
    · have := count (b := t) ht hk
      rw [← this]; push_cast; ring
    · have : (Rset t).card = 0 := by
        interval_cases t <;> decide
      rw [this]; simp
  have hc : ∀ t, ((Rset (t + 1)).card : ℚ) - (Rset t).card =
      coeff (t + 1) (∑' n, summand n) := by
    intro t
    rw [card_Rset_succ, coeff_tsum]
    push_cast
    rw [add_sub_cancel_left]
    apply Finset.sum_congr rfl
    intro n _
    rw [coeff_summand]
  ext t
  rw [mul_sub, mul_one, map_sub, map_sub, coeff_X_pow]
  cases t with
  | zero => simp [coeff_tsum, coeff_summand]
  | succ s =>
    rw [coeff_succ_mul_X, coeff_mk, coeff_mk, hA, hA, ← hc s]
    rcases Nat.lt_or_ge s 2 with hs | hs
    · interval_cases s <;> simp <;> ring
    · rw [if_pos (by omega), if_pos hs, if_neg (by omega)]
      ring

end OMA.Aux_oeis_a368364

open OMA.S_oeis_a368364 in
theorem OMA.solution : type_of% @OMA.S_oeis_a368364.main := by
  exact OMA.Aux_oeis_a368364.gf

-- The statement statements/oeis-a368364.lean is now merged upstream; this proof was re-checked against it (tools/check.sh: accepted).
