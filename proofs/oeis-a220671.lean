import OMAStatements.S_oeis_a220671

namespace OMA.A220671aux

open Polynomial

noncomputable def u : ℕ → ℤ[X]
  | 0 => 0
  | 1 => 1
  | k + 2 => (2 - X) * u (k + 1) - u k

noncomputable def FF (a b y : ℤ[X]) : ℤ[X] := a*b^4*y^5 - 6*a*b^4*y^4 + 10*a*b^4*y^3 - 3*a*b^4*y^2 - 2*a*b^2*y^3 + 4*a*b^2*y^2 - 4*a*b^2*y + 6*a*y - 8*a + b^5*y^4 - 4*b^5*y^3 + 3*b^5*y^2 - b^3*y^4 + 4*b^3*y^3 - 6*b^3*y^2 + 4*b^3*y + 3*b*y^2 - 10*b*y + 8*b + 6*y - 8

noncomputable def GG (a b y : ℤ[X]) : ℤ[X] := -a*b^2*y^3 + 4*a*b^2*y^2 - 3*a*b^2*y - 2*a*b*y^2 + 6*a*b*y + a*y + 2*a - b^3*y^2 + 3*b^3*y + b*y^2 - 4*b*y - 2*b - 4*y + 2

noncomputable def tauY : ℤ[X] := (X - 3) * (X ^ 2 - 5 * X + 5)

theorem u_add_two (k : ℕ) : u (k + 2) = (2 - X) * u (k + 1) - u k := rfl

theorem cas (n : ℕ) : u n ^ 2 - (2 - X) * u n * u (n + 1) + u (n + 1) ^ 2 = 1 := by
  induction n with
  | zero => simp [u]
  | succ n ih => rw [u_add_two]; linear_combination ih

theorem sum_formula (n : ℕ) :
    tauY * X ^ 3 * ∑ k ∈ Finset.range (n + 1), u k ^ 5 = FF (u n) (u (n + 1)) X := by
  induction n with
  | zero => simp [u, FF]; ring
  | succ n ih =>
    rw [Finset.sum_range_succ, u_add_two]
    have hc := cas n
    set a := u n
    set b := u (n + 1)
    unfold FF tauY at ih ⊢
    linear_combination ih - (a^3*(-X^4 + 4*X^3 - 3*X^2) + a^2*(-3*b*X^5 + 18*b*X^4 - 34*b*X^3 + 21*b*X^2) + a*(-3*b^2*X^6 + 24*b^2*X^5 - 71*b^2*X^4 + 95*b^2*X^3 - 51*b^2*X^2 + 3*X^2 - 4*X) - b^3*X^7 + 10*b^3*X^6 - 40*b^3*X^5 + 83*b^3*X^4 - 93*b^3*X^3 + 45*b^3*X^2 + 3*b*X^3 - 13*b*X^2 + 12*b*X) * hc

theorem main_identity (n : ℕ) :
    -FF (u n) (u (n + 1)) X = (1 - u (n + 1) + u n) ^ 2 * GG (u n) (u (n + 1)) X := by
  have hc := cas n
  set a := u n
  set b := u (n + 1)
  unfold FF GG
  linear_combination (a*(b^2*X^3 - 4*b^2*X^2 + 3*b^2*X + 2*b*X^2 - 6*b*X - X - 2) - b^3*X^4 + 4*b^3*X^3 - 2*b^3*X^2 - 3*b^3*X - 2*b^2*X^2 + 6*b^2*X + 4*b*X^2 - 6*b*X + 2*b + 2*X - 6) * hc


theorem u_eval_zero (k : ℕ) : (u k).eval 0 = (k : ℤ) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k with
    | 0 => simp [u]
    | 1 => simp [u]
    | k + 2 =>
      rw [u_add_two]
      simp only [eval_sub, eval_mul, eval_X, eval_ofNat, ih k (by omega), ih (k + 1) (by omega)]
      push_cast; ring

theorem u_comp_add_two (k : ℕ) :
    (u (k + 2)).comp (X ^ 2) = (2 - X ^ 2) * (u (k + 1)).comp (X ^ 2) - (u k).comp (X ^ 2) := by
  rw [u_add_two]; simp [sub_comp, mul_comp]

theorem S_eq (k : ℕ) :
    Chebyshev.S ℤ (2 * (k : ℤ) - 1) = X * ((-1) ^ (k + 1) * (u k).comp (X ^ 2)) ∧
    Chebyshev.S ℤ (2 * (k : ℤ)) = (-1) ^ k * (u (k + 1) - u k).comp (X ^ 2) := by
  induction k with
  | zero => simp [u, Chebyshev.S_neg_one]
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih
    have e1 : (2 * ((k + 1 : ℕ) : ℤ) - 1) = (2 * (k : ℤ) - 1) + 2 := by push_cast; ring
    have e2 : (2 * (k : ℤ) - 1) + 1 = 2 * (k : ℤ) := by ring
    have e3 : (2 * ((k + 1 : ℕ) : ℤ)) = (2 * (k : ℤ)) + 2 := by push_cast; ring
    have e4 : (2 * (k : ℤ)) + 1 = (2 * (k : ℤ) - 1) + 2 := by ring
    have hS1 : Chebyshev.S ℤ (2 * ((k + 1 : ℕ) : ℤ) - 1) = X * ((-1) ^ (k + 1 + 1) * (u (k + 1)).comp (X ^ 2)) := by
      rw [e1, Chebyshev.S_add_two, e2, h1, h2, sub_comp]
      ring
    refine ⟨hS1, ?_⟩
    rw [e3, Chebyshev.S_add_two, e4, ← e1, hS1, h2, sub_comp, sub_comp, u_comp_add_two]
    ring

theorem C3 : Chebyshev.C ℤ 3 = X ^ 3 - 3 * X := by
  have := Chebyshev.C_add_two ℤ 1
  norm_num at this
  rw [this, Chebyshev.C_two]; ring

theorem C5 : Chebyshev.C ℤ 5 = X ^ 5 - 5 * X ^ 3 + 5 * X := by
  have h4 := Chebyshev.C_add_two ℤ 2
  have h5 := Chebyshev.C_add_two ℤ 3
  norm_num at h4 h5
  rw [h5, h4, C3, Chebyshev.C_two]; ring

theorem prod_tau :
    (∏ j ∈ Finset.range 3, OMA.S_oeis_a220671.tau j) = tauY.comp (X ^ 2) := by
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, OMA.S_oeis_a220671.tau]
  norm_num
  rw [C3, C5]
  have a1 : (X : ℤ[X]) = X * 1 := by ring
  have a3 : (X ^ 3 - 3 * X : ℤ[X]) = X * (X ^ 2 - 3) := by ring
  have a5 : (X ^ 5 - 5 * X ^ 3 + 5 * X : ℤ[X]) = X * (X ^ 4 - 5 * X ^ 2 + 5) := by ring
  have d1 : (X : ℤ[X]) /ₘ X = 1 := by
    simpa using mul_divByMonic_cancel_left (1 : ℤ[X]) monic_X
  rw [a3, a5, d1, mul_divByMonic_cancel_left _ monic_X, mul_divByMonic_cancel_left _ monic_X]
  unfold tauY
  simp only [sub_comp, mul_comp, add_comp, pow_comp, X_comp, ofNat_comp]
  ring

theorem tsx_eq : (2 - X : ℤ[X]) = -(X - C 2) := by
  rw [neg_sub, C_ofNat]

theorem tsx_deg : (2 - X : ℤ[X]).natDegree = 1 := by
  rw [tsx_eq, natDegree_neg, natDegree_X_sub_C]

theorem tsx_lc : (2 - X : ℤ[X]).leadingCoeff = -1 := by
  rw [tsx_eq, leadingCoeff_neg, leadingCoeff_X_sub_C]

theorem tsx_ne : (2 - X : ℤ[X]) ≠ 0 := by
  intro h; have := tsx_deg; rw [h] at this; simp at this

theorem u_deg (k : ℕ) : (u (k + 1)).natDegree = k ∧ (u (k + 1)).leadingCoeff = (-1) ^ k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k with
    | 0 => simp [u]
    | 1 =>
      rw [show u (1 + 1) = 2 - X by simp [u]]
      exact ⟨tsx_deg, by rw [tsx_lc]; norm_num⟩
    | k + 2 =>
      obtain ⟨d1, l1⟩ := ih (k + 1) (by omega)
      obtain ⟨d0, l0⟩ := ih k (by omega)
      have hne : u (k + 1 + 1) ≠ 0 := by
        intro h; rw [h, leadingCoeff_zero] at l1
        exact pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero) l1.symm
      have hm : ((2 - X) * u (k + 1 + 1)).natDegree = k + 2 := by
        rw [natDegree_mul tsx_ne hne, tsx_deg, d1]; ring
      have hlt : (u (k + 1)).natDegree < ((2 - X) * u (k + 1 + 1)).natDegree := by
        rw [hm, d0]; omega
      rw [show u (k + 2 + 1) = (2 - X) * u (k + 1 + 1) - u (k + 1) from rfl]
      constructor
      · rw [natDegree_sub_eq_left_of_natDegree_lt hlt, hm]
      · rw [leadingCoeff_sub_of_degree_lt (degree_lt_degree hlt), leadingCoeff_mul, tsx_lc, l1]
        ring

theorem sum_deg (m : ℕ) :
    (∑ k ∈ Finset.range (m + 2), u k ^ 5).natDegree = 5 * m ∧
      (∑ k ∈ Finset.range (m + 2), u k ^ 5) ≠ 0 := by
  induction m with
  | zero => simp [Finset.sum_range_succ, u]
  | succ m ih =>
    obtain ⟨d, _⟩ := ih
    have hu : (u (m + 2) ^ 5).natDegree = 5 * (m + 1) := by
      rw [natDegree_pow, (u_deg (m + 1)).1]
    have hlt : (∑ k ∈ Finset.range (m + 2), u k ^ 5).natDegree < (u (m + 2) ^ 5).natDegree := by
      rw [d, hu]; omega
    rw [Finset.sum_range_succ]
    have hd := natDegree_add_eq_right_of_natDegree_lt hlt
    refine ⟨by rw [hd, hu], ?_⟩
    intro h; rw [h, natDegree_zero, hu] at hd; omega

theorem tauY_deg : tauY.natDegree = 3 := by
  unfold tauY; compute_degree!

theorem tauY_ne : tauY ≠ 0 := by
  intro h; have := tauY_deg; rw [h] at this; simp at this

theorem term_eq (k : ℕ) :
    (-1) ^ k * (Chebyshev.S ℤ (2 * (k : ℤ) - 1) /ₘ X) ^ 5 = -((u k ^ 5).comp (X ^ 2)) := by
  rw [(S_eq k).1, mul_divByMonic_cancel_left _ monic_X, pow_comp, mul_pow, ← mul_assoc, ← pow_mul,
    ← pow_add]
  have : Odd (k + (k + 1) * 5) := ⟨3 * k + 2, by ring⟩
  rw [this.neg_one_pow]; ring

end OMA.A220671aux

open Polynomial OMA.S_oeis_a220671 OMA.A220671aux in
theorem OMA.solution : type_of% @OMA.S_oeis_a220671.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hX1 : X ∣ (1 - u (m + 1 + 1) + u (m + 1)) := by
    rw [X_dvd_iff, coeff_zero_eq_eval_zero]
    simp only [eval_add, eval_sub, eval_one, u_eval_zero]
    push_cast; ring
  obtain ⟨pp, hpp⟩ := hX1
  have hX2 : X ∣ GG (u (m + 1)) (u (m + 1 + 1)) X := by
    rw [X_dvd_iff, coeff_zero_eq_eval_zero]
    simp only [GG, eval_add, eval_sub, eval_mul, eval_neg, eval_pow, eval_X, eval_ofNat,
      u_eval_zero]
    push_cast; ring
  obtain ⟨h, hh⟩ := hX2
  have key : tauY * -(∑ k ∈ Finset.range (m + 1 + 1), u k ^ 5) = pp ^ 2 * h := by
    have h1 := sum_formula (m + 1)
    have h2 := main_identity (m + 1)
    have : (X : ℤ[X]) ^ 3 * (tauY * -(∑ k ∈ Finset.range (m + 1 + 1), u k ^ 5)) =
        X ^ 3 * (pp ^ 2 * h) := by
      calc (X : ℤ[X]) ^ 3 * (tauY * -(∑ k ∈ Finset.range (m + 1 + 1), u k ^ 5))
          = -(tauY * X ^ 3 * ∑ k ∈ Finset.range (m + 1 + 1), u k ^ 5) := by ring
        _ = -FF (u (m + 1)) (u (m + 1 + 1)) X := by rw [h1]
        _ = (1 - u (m + 1 + 1) + u (m + 1)) ^ 2 * GG (u (m + 1)) (u (m + 1 + 1)) X := h2
        _ = X ^ 3 * (pp ^ 2 * h) := by rw [hpp, hh]; ring
    exact mul_left_cancel₀ (pow_ne_zero 3 X_ne_zero) this
  refine ⟨h, ?_, ?_⟩
  · obtain ⟨ds, hs⟩ := sum_deg m
    have hL : (tauY * -(∑ k ∈ Finset.range (m + 1 + 1), u k ^ 5)).natDegree = 3 + 5 * m := by
      rw [natDegree_mul tauY_ne (neg_ne_zero.mpr hs), natDegree_neg, tauY_deg, ds]
    have hb := (u_deg (m + 1)).1
    have ha := (u_deg m).1
    have hlt : (1 + u (m + 1)).natDegree < (-u (m + 1 + 1)).natDegree := by
      rw [natDegree_neg, hb]
      calc (1 + u (m + 1)).natDegree ≤ max (1 : ℤ[X]).natDegree (u (m + 1)).natDegree :=
            natDegree_add_le _ _
        _ < m + 1 := by rw [natDegree_one, ha]; omega
    have hXp : (X * pp).natDegree = m + 1 := by
      rw [← hpp, show (1 - u (m + 1 + 1) + u (m + 1)) = -u (m + 1 + 1) + (1 + u (m + 1)) by ring,
        natDegree_add_eq_left_of_natDegree_lt hlt, natDegree_neg, hb]
    have hpp0 : pp ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hXp; simp at hXp
    have hdp : pp.natDegree = m := by
      rw [natDegree_mul X_ne_zero hpp0, natDegree_X] at hXp; omega
    have hh0 : h ≠ 0 := by
      intro h0; rw [h0, mul_zero] at key
      exact mul_ne_zero tauY_ne (neg_ne_zero.mpr hs) key
    rw [key, natDegree_mul (pow_ne_zero 2 hpp0) hh0, natDegree_pow, hdp] at hL
    omega
  · rw [prod_tau]
    have hsum : ∑ k ∈ Finset.range (m + 1 + 1),
        (-1) ^ k * (Chebyshev.S ℤ (2 * (k : ℤ) - 1) /ₘ X) ^ 5 =
        (-(∑ k ∈ Finset.range (m + 1 + 1), u k ^ 5)).comp (X ^ 2) := by
      rw [neg_comp, sum_comp, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl (fun k _ => term_eq k)
    have hP : P (m + 1) = pp.comp (X ^ 2) := by
      unfold P
      rw [(S_eq (m + 1)).2]
      have hs : ((-1 : ℤ[X]) ^ (m + 1)) * (-1) ^ (m + 1) = 1 := by
        rw [← mul_pow]; simp
      have e : (1 : ℤ[X]) - (-1) ^ (m + 1) * ((-1) ^ (m + 1) * (u (m + 1 + 1) - u (m + 1)).comp (X ^ 2))
          = X ^ 2 * pp.comp (X ^ 2) := by
        have e2 : (X ^ 2 : ℤ[X]) * pp.comp (X ^ 2) = (X * pp).comp (X ^ 2) := by
          simp [mul_comp]
        rw [e2, ← hpp]
        simp only [sub_comp, add_comp, one_comp]
        linear_combination (-((u (m + 1 + 1)).comp (X ^ 2) - (u (m + 1)).comp (X ^ 2))) * hs
      rw [e, mul_divByMonic_cancel_left _ (monic_X_pow 2)]
    rw [hsum, hP, ← mul_comp, key, mul_comp, pow_comp]

-- The statement statements/oeis-a220671.lean is now merged upstream; this proof was re-checked against it (tools/check.sh: accepted).
