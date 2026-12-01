import OMAStatements.S_oeis_a309948
-- oeis-a309948: shorter proof (unused auxiliary lemmas removed)
-- Credit: @yongukpark

-- Problem: A208850, Sum_{k>=0} a(k) / exp(k Pi) for phi(q^2) / phi(-q).
-- The theta-function lemmas are those of the merged proof of oeis-a004405 (by @sobrien032):
-- theta_3(e^-pi)^2 = sqrt 2 * theta_4(e^-pi)^2 and theta_3^2 + theta_4^2 = 2 theta_3(q^2)^2
-- give theta_3(e^-2pi) / theta_4(e^-pi) = sqrt((1 + sqrt 2) / 2); its majorant argument for a
-- reciprocal series, run with |phiNeg| = theta3Coeff, sums 1 / theta_4.
namespace NeonProof

open MeasureTheory Filter Topology

/- Part 1: Theta functions and algebraic/modular identities -/

def sgn (n : ℤ) : ℝ := if n % 2 = 0 then 1 else -1

lemma sgn_add (m n : ℤ) : sgn (m + n) = sgn m * sgn n := by
  unfold sgn
  split_ifs <;> first | omega | norm_num

lemma sgn_sub (m n : ℤ) : sgn (m - n) = sgn m * sgn n := by
  unfold sgn
  split_ifs <;> first | omega | norm_num

lemma sgn_neg (n : ℤ) : sgn (-n) = sgn n := by
  unfold sgn
  split_ifs <;> first | omega | norm_num

lemma sgn_two_mul (k : ℤ) : sgn (2 * k) = 1 := by
  unfold sgn
  split_ifs <;> first | omega | norm_num

lemma sgn_two_mul_add_one (k : ℤ) : sgn (2 * k + 1) = -1 := by
  unfold sgn
  split_ifs <;> first | omega | norm_num

lemma sgn_zero : sgn 0 = 1 := by
  simp [sgn]

lemma abs_sgn (n : ℤ) : |sgn n| = 1 := by
  unfold sgn
  split_ifs <;> norm_num

noncomputable def θ3 (q : ℝ) : ℝ := ∑' n : ℤ, q ^ (n.natAbs ^ 2)

noncomputable def θ4 (q : ℝ) : ℝ := ∑' n : ℤ, sgn n * q ^ (n.natAbs ^ 2)

noncomputable def θodd (q : ℝ) : ℝ := ∑' n : ℤ, q ^ ((2 * n + 1).natAbs ^ 2)

def intPairEquiv : (ℤ × ℤ) ⊕ (ℤ × ℤ) ≃ ℤ × ℤ where
  toFun
    | Sum.inl (j, k) => (j + k, j - k)
    | Sum.inr (j, k) => (j + k + 1, j - k)
  invFun p :=
    if (p.1 + p.2) % 2 = 0 then
      Sum.inl ((p.1 + p.2) / 2, (p.1 - p.2) / 2)
    else
      Sum.inr ((p.1 + p.2 - 1) / 2, (p.1 - p.2 - 1) / 2)
  left_inv x := by
    rcases x with ⟨j, k⟩ | ⟨j, k⟩ <;> simp only <;> split_ifs <;>
      first | (congr 1; ext <;> omega) | omega
  right_inv p := by
    rcases p with ⟨m, n⟩
    simp only
    split_ifs <;> dsimp <;> ext <;> omega

def intParityEquiv : ℤ ⊕ ℤ ≃ ℤ where
  toFun
    | Sum.inl k => 2 * k
    | Sum.inr k => 2 * k + 1
  invFun n :=
    if n % 2 = 0 then Sum.inl (n / 2) else Sum.inr ((n - 1) / 2)
  left_inv x := by
    rcases x with k | k <;> simp only <;> split_ifs <;>
      first | omega | (congr 1; omega)
  right_inv n := by
    simp only
    split_ifs <;> dsimp <;> omega

def intZeroPosNegEquiv : Unit ⊕ (ℕ ⊕ ℕ) ≃ ℤ where
  toFun
    | Sum.inl () => 0
    | Sum.inr (Sum.inl k) => (k : ℤ) + 1
    | Sum.inr (Sum.inr k) => -((k : ℤ) + 1)
  invFun n :=
    if n = 0 then Sum.inl ()
    else if 0 < n then Sum.inr (Sum.inl (n.natAbs - 1))
    else Sum.inr (Sum.inr (n.natAbs - 1))
  left_inv x := by
    rcases x with ⟨⟩ | (k | k) <;> simp only <;> split_ifs <;>
      first | rfl | omega
  right_inv n := by
    simp only
    split_ifs <;> dsimp <;> omega

lemma natAbs_sq_even_pair (j k : ℤ) :
    (j + k).natAbs ^ 2 + (j - k).natAbs ^ 2 = 2 * (j.natAbs ^ 2 + k.natAbs ^ 2) := by
  zify
  simp only [sq_abs]
  ring

lemma natAbs_sq_odd_pair (j k : ℤ) :
    2 * ((j + k + 1).natAbs ^ 2 + (j - k).natAbs ^ 2) =
      (2 * j + 1).natAbs ^ 2 + (2 * k + 1).natAbs ^ 2 := by
  zify
  simp only [sq_abs]
  ring

lemma natAbs_sq_two_mul (k : ℤ) : (2 * k).natAbs ^ 2 = 4 * k.natAbs ^ 2 := by
  zify
  simp only [sq_abs]
  ring

lemma summable_pow_natAbs {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable (fun n : ℤ => q ^ n.natAbs) := by
  rw [summable_int_iff_summable_nat_and_neg]
  constructor
  · simpa using summable_geometric_of_lt_one hq0 hq1
  · simpa using summable_geometric_of_lt_one hq0 hq1

lemma summable_theta3 {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable (fun n : ℤ => q ^ (n.natAbs ^ 2)) := by
  refine Summable.of_nonneg_of_le (fun n => pow_nonneg hq0 _) (fun n => ?_)
    (summable_pow_natAbs hq0 hq1)
  exact pow_le_pow_of_le_one hq0 hq1.le (Nat.le_self_pow (by decide) n.natAbs)

lemma summable_norm_theta3 {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable (fun n : ℤ => ‖q ^ (n.natAbs ^ 2)‖) := by
  simpa [Real.norm_eq_abs, abs_of_nonneg hq0] using summable_theta3 hq0 hq1

lemma summable_norm_theta4 {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable (fun n : ℤ => ‖sgn n * q ^ (n.natAbs ^ 2)‖) := by
  have h : (fun n : ℤ => ‖sgn n * q ^ (n.natAbs ^ 2)‖) = fun n : ℤ => q ^ (n.natAbs ^ 2) := by
    ext n
    rw [Real.norm_eq_abs, abs_mul, abs_sgn, one_mul, abs_of_nonneg (pow_nonneg hq0 _)]
  rw [h]
  exact summable_theta3 hq0 hq1

lemma summable_theta4 {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable (fun n : ℤ => sgn n * q ^ (n.natAbs ^ 2)) :=
  (summable_norm_theta4 hq0 hq1).of_norm

lemma summable_thetaodd {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable (fun n : ℤ => q ^ ((2 * n + 1).natAbs ^ 2)) := by
  refine Summable.of_nonneg_of_le (fun n => pow_nonneg hq0 _) (fun n => ?_)
    (summable_pow_natAbs hq0 hq1)
  have hle : n.natAbs ≤ (2 * n + 1).natAbs ^ 2 := by
    have h1 : n.natAbs ≤ (2 * n + 1).natAbs := by omega
    exact h1.trans (Nat.le_self_pow (by decide) _)
  exact pow_le_pow_of_le_one hq0 hq1.le hle

lemma summable_norm_thetaodd {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable (fun n : ℤ => ‖q ^ ((2 * n + 1).natAbs ^ 2)‖) := by
  simpa [Real.norm_eq_abs, abs_of_nonneg hq0] using summable_thetaodd hq0 hq1

lemma tsum_sum_equiv {α β γ : Type*} (e : α ⊕ β ≃ γ) {f : γ → ℝ} (hf : Summable f) :
    ∑' c : γ, f c = (∑' a : α, f (e (Sum.inl a))) + (∑' b : β, f (e (Sum.inr b))) := by
  rw [← e.tsum_eq f]
  have hf' : Summable (fun x : α ⊕ β => f (e x)) := e.summable_iff.2 hf
  have hL : Summable (fun a : α => f (e (Sum.inl a))) := hf'.comp_injective Sum.inl_injective
  have hR : Summable (fun b : β => f (e (Sum.inr b))) := hf'.comp_injective Sum.inr_injective
  let gL : α ⊕ β → ℝ := fun x => match x with | Sum.inl a => f (e (Sum.inl a)) | Sum.inr _ => 0
  let gR : α ⊕ β → ℝ := fun x => match x with | Sum.inl _ => 0 | Sum.inr b => f (e (Sum.inr b))
  have hgL : HasSum gL (∑' a : α, f (e (Sum.inl a))) := by
    refine (Sum.inl_injective.hasSum_iff ?_).1 hL.hasSum
    rintro (a | b) hx
    · exact absurd ⟨a, rfl⟩ hx
    · rfl
  have hgR : HasSum gR (∑' b : β, f (e (Sum.inr b))) := by
    refine (Sum.inr_injective.hasSum_iff ?_).1 hR.hasSum
    rintro (a | b) hx
    · rfl
    · exact absurd ⟨b, rfl⟩ hx
  have hadd : HasSum (fun x : α ⊕ β => f (e x))
      ((∑' a : α, f (e (Sum.inl a))) + (∑' b : β, f (e (Sum.inr b)))) := by
    have heq : (fun x : α ⊕ β => f (e x)) = fun x => gL x + gR x := by
      ext (a | b) <;> simp [gL, gR]
    rw [heq]
    exact hgL.add hgR
  exact hadd.tsum_eq

lemma tsum_int_of_even {f : ℤ → ℝ} (hf : Summable f) (heven : ∀ n, f (-n) = f n) :
    ∑' n : ℤ, f n = f 0 + 2 * ∑' k : ℕ, f ((k : ℤ) + 1) := by
  rw [tsum_sum_equiv intZeroPosNegEquiv hf]
  have hf' : Summable (fun x : Unit ⊕ (ℕ ⊕ ℕ) => f (intZeroPosNegEquiv x)) :=
    intZeroPosNegEquiv.summable_iff.2 hf
  have hsum_in : Summable (fun x : ℕ ⊕ ℕ => f (intZeroPosNegEquiv (Sum.inr x))) :=
    hf'.comp_injective Sum.inr_injective
  have h0 : ∑' u : Unit, f (intZeroPosNegEquiv (Sum.inl u)) = f 0 := by
    rw [tsum_fintype]
    simp [intZeroPosNegEquiv]
  rw [h0, tsum_sum_equiv (Equiv.refl (ℕ ⊕ ℕ)) hsum_in]
  have hEq : (fun k : ℕ => f (intZeroPosNegEquiv (Sum.inr (Equiv.refl (ℕ ⊕ ℕ) (Sum.inr k))))) =
      fun k : ℕ => f ((k : ℤ) + 1) := by
    ext k
    change f (-((k : ℤ) + 1)) = f ((k : ℤ) + 1)
    exact heven _
  have hEqL : (fun k : ℕ => f (intZeroPosNegEquiv (Sum.inr (Equiv.refl (ℕ ⊕ ℕ) (Sum.inl k))))) =
      fun k : ℕ => f ((k : ℤ) + 1) := rfl
  rw [hEq, hEqL]
  ring

lemma θ3_eq_one_add_two_tsum {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    θ3 q = 1 + 2 * ∑' k : ℕ, q ^ ((k + 1) ^ 2) := by
  unfold θ3
  rw [tsum_int_of_even (summable_theta3 hq0 hq1) (fun n => by simp)]
  simp only [Int.natAbs_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, pow_zero]
  have h : (fun k : ℕ => q ^ (((k : ℤ) + 1).natAbs ^ 2)) = fun k : ℕ => q ^ ((k + 1) ^ 2) := by
    ext k
    have hk : ((k : ℤ) + 1).natAbs = k + 1 := by omega
    rw [hk]
  rw [h]

lemma θ4_eq_one_add_two_tsum {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    θ4 q = 1 + 2 * ∑' k : ℕ, sgn ((k : ℤ) + 1) * q ^ ((k + 1) ^ 2) := by
  unfold θ4
  rw [tsum_int_of_even (summable_theta4 hq0 hq1) (fun n => by simp [sgn_neg])]
  simp only [sgn_zero, Int.natAbs_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    pow_zero, mul_one]
  have h : (fun k : ℕ => sgn ((k : ℤ) + 1) * q ^ (((k : ℤ) + 1).natAbs ^ 2)) =
      fun k : ℕ => sgn ((k : ℤ) + 1) * q ^ ((k + 1) ^ 2) := by
    ext k
    have hk : ((k : ℤ) + 1).natAbs = k + 1 := by omega
    rw [hk]
  rw [h]

lemma tsum_pow_succ_le_geom {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    ∑' k : ℕ, q ^ ((k + 1) ^ 2) ≤ q / (1 - q) := by
  have hgeom : Summable (fun k : ℕ => q * q ^ k) :=
    (summable_geometric_of_lt_one hq0 hq1).mul_left q
  have hsq : Summable (fun k : ℕ => q ^ ((k + 1) ^ 2)) := by
    refine Summable.of_nonneg_of_le (fun k => pow_nonneg hq0 _) (fun k => ?_) hgeom
    rw [← pow_succ']
    exact pow_le_pow_of_le_one hq0 hq1.le (Nat.le_self_pow (by decide) (k + 1))
  calc ∑' k : ℕ, q ^ ((k + 1) ^ 2)
      ≤ ∑' k : ℕ, q * q ^ k := by
        refine hsq.tsum_le_tsum (fun k => ?_) hgeom
        rw [← pow_succ']
        exact pow_le_pow_of_le_one hq0 hq1.le (Nat.le_self_pow (by decide) (k + 1))
    _ = q * ∑' k : ℕ, q ^ k := tsum_mul_left
    _ = q * (1 - q)⁻¹ := by rw [tsum_geometric_of_lt_one hq0 hq1]
    _ = q / (1 - q) := by ring

lemma one_le_θ3 {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) : 1 ≤ θ3 q := by
  rw [θ3_eq_one_add_two_tsum hq0 hq1]
  have hnn : 0 ≤ ∑' k : ℕ, q ^ ((k + 1) ^ 2) :=
    tsum_nonneg (fun k => pow_nonneg hq0 _)
  linarith

lemma θ3_le_bound {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    θ3 q ≤ 1 + 2 * (q / (1 - q)) := by
  rw [θ3_eq_one_add_two_tsum hq0 hq1]
  linarith [tsum_pow_succ_le_geom hq0 hq1]

lemma abs_θ4_sub_one_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    |θ4 q - 1| ≤ 2 * (q / (1 - q)) := by
  rw [θ4_eq_one_add_two_tsum hq0 hq1]
  have h1 : 1 + 2 * ∑' k : ℕ, sgn ((k : ℤ) + 1) * q ^ ((k + 1) ^ 2) - 1 =
      2 * ∑' k : ℕ, sgn ((k : ℤ) + 1) * q ^ ((k + 1) ^ 2) := by ring
  rw [h1, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have hsq : Summable (fun k : ℕ => q ^ ((k + 1) ^ 2)) := by
    refine Summable.of_nonneg_of_le (fun k => pow_nonneg hq0 _) (fun k => ?_)
      ((summable_geometric_of_lt_one hq0 hq1).mul_left q)
    rw [← pow_succ']
    exact pow_le_pow_of_le_one hq0 hq1.le (Nat.le_self_pow (by decide) (k + 1))
  have hnorm : Summable (fun k : ℕ => ‖sgn ((k : ℤ) + 1) * q ^ ((k + 1) ^ 2)‖) := by
    have heq : (fun k : ℕ => ‖sgn ((k : ℤ) + 1) * q ^ ((k + 1) ^ 2)‖) =
        fun k : ℕ => q ^ ((k + 1) ^ 2) := by
      ext k
      rw [Real.norm_eq_abs, abs_mul, abs_sgn, one_mul, abs_of_nonneg (pow_nonneg hq0 _)]
    rw [heq]
    exact hsq
  have habs : |∑' k : ℕ, sgn ((k : ℤ) + 1) * q ^ ((k + 1) ^ 2)| ≤
      ∑' k : ℕ, q ^ ((k + 1) ^ 2) := by
    have hle := norm_tsum_le_tsum_norm hnorm
    rw [Real.norm_eq_abs] at hle
    refine hle.trans_eq ?_
    congr 1
    ext k
    rw [Real.norm_eq_abs, abs_mul, abs_sgn, one_mul, abs_of_nonneg (pow_nonneg hq0 _)]
  linarith [tsum_pow_succ_le_geom hq0 hq1]

lemma θ4_pos_of_lt_third {q : ℝ} (hq0 : 0 ≤ q) (hq3 : q < 1 / 3) : 0 < θ4 q := by
  have hq1 : q < 1 := by linarith
  have h := (abs_le.1 (abs_θ4_sub_one_le hq0 hq1)).1
  have hfrac : 2 * (q / (1 - q)) < 1 := by
    rw [mul_div_assoc', div_lt_one (by linarith)]
    linarith
  linarith

lemma tsum_prod_split {F : ℤ × ℤ → ℝ} (hF : Summable F) :
    ∑' p : ℤ × ℤ, F p =
      (∑' p : ℤ × ℤ, F (p.1 + p.2, p.1 - p.2)) +
      (∑' p : ℤ × ℤ, F (p.1 + p.2 + 1, p.1 - p.2)) :=
  tsum_sum_equiv intPairEquiv hF

lemma summable_prod_theta3 {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable (fun p : ℤ × ℤ => q ^ (p.1.natAbs ^ 2 + p.2.natAbs ^ 2)) := by
  have h := (summable_theta3 hq0 hq1).mul_of_nonneg (summable_theta3 hq0 hq1)
    (fun _ => pow_nonneg hq0 _) (fun _ => pow_nonneg hq0 _)
  simpa [pow_add] using h

lemma summable_prod_theta4 {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable (fun p : ℤ × ℤ => sgn (p.1 + p.2) * q ^ (p.1.natAbs ^ 2 + p.2.natAbs ^ 2)) := by
  refine Summable.of_norm ?_
  have heq : (fun p : ℤ × ℤ => ‖sgn (p.1 + p.2) * q ^ (p.1.natAbs ^ 2 + p.2.natAbs ^ 2)‖) =
      fun p : ℤ × ℤ => q ^ (p.1.natAbs ^ 2 + p.2.natAbs ^ 2) := by
    ext p
    rw [Real.norm_eq_abs, abs_mul, abs_sgn, one_mul, abs_of_nonneg (pow_nonneg hq0 _)]
  rw [heq]
  exact summable_prod_theta3 hq0 hq1

lemma θ3_sq_eq_tsum {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    θ3 q ^ 2 = ∑' p : ℤ × ℤ, q ^ (p.1.natAbs ^ 2 + p.2.natAbs ^ 2) := by
  rw [sq, θ3, tsum_mul_tsum_of_summable_norm (summable_norm_theta3 hq0 hq1)
    (summable_norm_theta3 hq0 hq1)]
  congr 1; ext p; rw [pow_add]

lemma θ4_sq_eq_tsum {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    θ4 q ^ 2 = ∑' p : ℤ × ℤ, sgn (p.1 + p.2) * q ^ (p.1.natAbs ^ 2 + p.2.natAbs ^ 2) := by
  rw [sq, θ4, tsum_mul_tsum_of_summable_norm (summable_norm_theta4 hq0 hq1)
    (summable_norm_theta4 hq0 hq1)]
  congr 1; ext p; rw [sgn_add, pow_add]; ring

lemma θodd_sq_eq_tsum {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    θodd q ^ 2 = ∑' p : ℤ × ℤ, q ^ ((2 * p.1 + 1).natAbs ^ 2 + (2 * p.2 + 1).natAbs ^ 2) := by
  rw [sq, θodd, tsum_mul_tsum_of_summable_norm (summable_norm_thetaodd hq0 hq1)
    (summable_norm_thetaodd hq0 hq1)]
  congr 1; ext p; rw [pow_add]

lemma θ3_sq_add_θ4_sq {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    θ3 q ^ 2 + θ4 q ^ 2 = 2 * θ3 (q ^ 2) ^ 2 := by
  rw [θ3_sq_eq_tsum hq0 hq1, θ4_sq_eq_tsum hq0 hq1]
  rw [← (summable_prod_theta3 hq0 hq1).tsum_add (summable_prod_theta4 hq0 hq1)]
  have hsum : Summable (fun p : ℤ × ℤ =>
      q ^ (p.1.natAbs ^ 2 + p.2.natAbs ^ 2) +
      sgn (p.1 + p.2) * q ^ (p.1.natAbs ^ 2 + p.2.natAbs ^ 2)) :=
    (summable_prod_theta3 hq0 hq1).add (summable_prod_theta4 hq0 hq1)
  rw [tsum_prod_split hsum]
  have hodd : (fun p : ℤ × ℤ =>
      q ^ ((p.1 + p.2 + 1).natAbs ^ 2 + (p.1 - p.2).natAbs ^ 2) +
      sgn (p.1 + p.2 + 1 + (p.1 - p.2)) *
        q ^ ((p.1 + p.2 + 1).natAbs ^ 2 + (p.1 - p.2).natAbs ^ 2)) = fun _ => 0 := by
    ext ⟨j, k⟩
    have h2 : j + k + 1 + (j - k) = 2 * j + 1 := by ring
    rw [h2, sgn_two_mul_add_one]
    ring
  rw [hodd, tsum_zero, add_zero]
  have hq20 : 0 ≤ q ^ 2 := sq_nonneg q
  have hq21 : q ^ 2 < 1 := by nlinarith
  rw [θ3_sq_eq_tsum hq20 hq21, ← tsum_mul_left]
  congr 1
  ext ⟨j, k⟩
  have h2 : j + k + (j - k) = 2 * j := by ring
  rw [h2, sgn_two_mul, natAbs_sq_even_pair, pow_mul]
  ring

lemma θ3_sq_sub_θ4_sq {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    θ3 (r ^ 2) ^ 2 - θ4 (r ^ 2) ^ 2 = 2 * θodd r ^ 2 := by
  have hq0 : 0 ≤ r ^ 2 := sq_nonneg r
  have hq1 : r ^ 2 < 1 := by nlinarith
  rw [θ3_sq_eq_tsum hq0 hq1, θ4_sq_eq_tsum hq0 hq1]
  rw [← (summable_prod_theta3 hq0 hq1).tsum_sub (summable_prod_theta4 hq0 hq1)]
  have hsum : Summable (fun p : ℤ × ℤ =>
      (r ^ 2) ^ (p.1.natAbs ^ 2 + p.2.natAbs ^ 2) -
      sgn (p.1 + p.2) * (r ^ 2) ^ (p.1.natAbs ^ 2 + p.2.natAbs ^ 2)) :=
    (summable_prod_theta3 hq0 hq1).sub (summable_prod_theta4 hq0 hq1)
  rw [tsum_prod_split hsum]
  have heven : (fun p : ℤ × ℤ =>
      (r ^ 2) ^ ((p.1 + p.2).natAbs ^ 2 + (p.1 - p.2).natAbs ^ 2) -
      sgn (p.1 + p.2 + (p.1 - p.2)) *
        (r ^ 2) ^ ((p.1 + p.2).natAbs ^ 2 + (p.1 - p.2).natAbs ^ 2)) = fun _ => 0 := by
    ext ⟨j, k⟩
    have h2 : j + k + (j - k) = 2 * j := by ring
    rw [h2, sgn_two_mul]
    ring
  rw [heven, tsum_zero, zero_add, θodd_sq_eq_tsum hr0 hr1, ← tsum_mul_left]
  congr 1
  ext ⟨j, k⟩
  have h2 : j + k + 1 + (j - k) = 2 * j + 1 := by ring
  rw [h2, sgn_two_mul_add_one, ← pow_mul, natAbs_sq_odd_pair]
  ring

lemma θ3_mul_θ4 {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    θ3 q * θ4 q = θ4 (q ^ 2) ^ 2 := by
  have h1 : θ3 q * θ4 q =
      ∑' p : ℤ × ℤ, sgn p.2 * q ^ (p.1.natAbs ^ 2 + p.2.natAbs ^ 2) := by
    rw [θ3, θ4, tsum_mul_tsum_of_summable_norm (summable_norm_theta3 hq0 hq1)
      (summable_norm_theta4 hq0 hq1)]
    congr 1; ext p; rw [pow_add]; ring
  have h2 : θ4 q * θ3 q =
      ∑' p : ℤ × ℤ, sgn p.1 * q ^ (p.1.natAbs ^ 2 + p.2.natAbs ^ 2) := by
    rw [θ4, θ3, tsum_mul_tsum_of_summable_norm (summable_norm_theta4 hq0 hq1)
      (summable_norm_theta3 hq0 hq1)]
    congr 1; ext p; rw [pow_add]; ring
  have hs1 : Summable (fun p : ℤ × ℤ => sgn p.2 * q ^ (p.1.natAbs ^ 2 + p.2.natAbs ^ 2)) := by
    refine Summable.of_norm ?_
    have heq : (fun p : ℤ × ℤ => ‖sgn p.2 * q ^ (p.1.natAbs ^ 2 + p.2.natAbs ^ 2)‖) =
        fun p : ℤ × ℤ => q ^ (p.1.natAbs ^ 2 + p.2.natAbs ^ 2) := by
      ext p
      rw [Real.norm_eq_abs, abs_mul, abs_sgn, one_mul, abs_of_nonneg (pow_nonneg hq0 _)]
    rw [heq]; exact summable_prod_theta3 hq0 hq1
  have hs2 : Summable (fun p : ℤ × ℤ => sgn p.1 * q ^ (p.1.natAbs ^ 2 + p.2.natAbs ^ 2)) := by
    refine Summable.of_norm ?_
    have heq : (fun p : ℤ × ℤ => ‖sgn p.1 * q ^ (p.1.natAbs ^ 2 + p.2.natAbs ^ 2)‖) =
        fun p : ℤ × ℤ => q ^ (p.1.natAbs ^ 2 + p.2.natAbs ^ 2) := by
      ext p
      rw [Real.norm_eq_abs, abs_mul, abs_sgn, one_mul, abs_of_nonneg (pow_nonneg hq0 _)]
    rw [heq]; exact summable_prod_theta3 hq0 hq1
  have hdouble : 2 * (θ3 q * θ4 q) = 2 * θ4 (q ^ 2) ^ 2 := by
    have hadd : 2 * (θ3 q * θ4 q) = θ3 q * θ4 q + θ4 q * θ3 q := by ring
    rw [hadd, h1, h2, ← hs1.tsum_add hs2, tsum_prod_split (hs1.add hs2)]
    have hodd : (fun p : ℤ × ℤ =>
        sgn (p.1 - p.2) * q ^ ((p.1 + p.2 + 1).natAbs ^ 2 + (p.1 - p.2).natAbs ^ 2) +
        sgn (p.1 + p.2 + 1) * q ^ ((p.1 + p.2 + 1).natAbs ^ 2 + (p.1 - p.2).natAbs ^ 2)) =
        fun _ => 0 := by
      ext ⟨j, k⟩
      have hsgn : sgn (j + k + 1) = -sgn (j - k) := by
        rw [sgn_add, sgn_add, sgn_sub]
        have : sgn 1 = -1 := by simp [sgn]
        rw [this]; ring
      rw [hsgn]; ring
    rw [hodd, tsum_zero, add_zero]
    have hq20 : 0 ≤ q ^ 2 := sq_nonneg q
    have hq21 : q ^ 2 < 1 := by nlinarith
    rw [θ4_sq_eq_tsum hq20 hq21, ← tsum_mul_left]
    congr 1
    ext ⟨j, k⟩
    rw [sgn_sub, sgn_add, natAbs_sq_even_pair, pow_mul]
    ring
  linarith

lemma θ3_split_parity {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    θ3 r = θ3 (r ^ 4) + θodd r := by
  unfold θ3 θodd
  rw [tsum_sum_equiv intParityEquiv (summable_theta3 hr0 hr1)]
  congr 1
  congr 1
  ext k
  change r ^ ((2 * k).natAbs ^ 2) = (r ^ 4) ^ (k.natAbs ^ 2)
  rw [natAbs_sq_two_mul, pow_mul]

lemma θ3_add_θ4 {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    θ3 q + θ4 q = 2 * θ3 (q ^ 4) := by
  unfold θ3 θ4
  rw [← (summable_theta3 hq0 hq1).tsum_add (summable_theta4 hq0 hq1)]
  have hsum : Summable (fun n : ℤ => q ^ (n.natAbs ^ 2) + sgn n * q ^ (n.natAbs ^ 2)) :=
    (summable_theta3 hq0 hq1).add (summable_theta4 hq0 hq1)
  rw [tsum_sum_equiv intParityEquiv hsum]
  have hodd : (fun k : ℤ =>
      q ^ ((intParityEquiv (Sum.inr k)).natAbs ^ 2) +
        sgn (intParityEquiv (Sum.inr k)) * q ^ ((intParityEquiv (Sum.inr k)).natAbs ^ 2)) =
      fun _ => 0 := by
    ext k
    change q ^ ((2 * k + 1).natAbs ^ 2) + sgn (2 * k + 1) * q ^ ((2 * k + 1).natAbs ^ 2) = 0
    rw [sgn_two_mul_add_one]; ring
  rw [hodd, tsum_zero, add_zero, ← tsum_mul_left]
  congr 1
  ext k
  change q ^ ((2 * k).natAbs ^ 2) + sgn (2 * k) * q ^ ((2 * k).natAbs ^ 2) =
    2 * (q ^ 4) ^ (k.natAbs ^ 2)
  rw [sgn_two_mul, natAbs_sq_two_mul, pow_mul]
  ring

lemma θ3_exp_eq_tsum (a : ℝ) :
    θ3 (Real.exp (-Real.pi * a)) = ∑' n : ℤ, Real.exp (-Real.pi * a * (n : ℝ) ^ 2) := by
  unfold θ3
  congr 1
  ext n
  rw [← Real.exp_nat_mul]
  congr 1
  have hn : ((n.natAbs ^ 2 : ℕ) : ℝ) = (n : ℝ) ^ 2 := by
    rw [Nat.cast_pow, Nat.cast_natAbs, Int.cast_abs, sq_abs]
  rw [hn]
  ring

lemma exp_neg_pi_lt_inv_twenty : Real.exp (-Real.pi) < 1 / 20 := by
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have he : (2.718 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h3 : (20 : ℝ) < Real.exp 3 := by
    have heq : Real.exp 3 = Real.exp 1 ^ 3 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [heq]
    nlinarith [sq_nonneg (Real.exp 1 - 2.718)]
  have hlt : (20 : ℝ) < Real.exp Real.pi := h3.trans (Real.exp_lt_exp.2 hpi)
  rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
  simpa using hlt

lemma θ3_exp_neg_pi_sq_eq_sqrt_two_mul_θ4 :
    θ3 (Real.exp (-Real.pi)) ^ 2 = Real.sqrt 2 * θ4 (Real.exp (-Real.pi)) ^ 2 := by
  set r := Real.exp (-Real.pi / 4)
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := by
    rw [Real.exp_lt_one_iff]
    linarith [Real.pi_pos]
  have hr4 : r ^ 4 = Real.exp (-Real.pi) := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have hr16 : (r ^ 4) ^ 4 = Real.exp (-Real.pi * 4) := by
    rw [← pow_mul, ← Real.exp_nat_mul]; congr 1; ring
  have hmod : 2 * θ3 ((r ^ 4) ^ 4) = θ3 r := by
    rw [hr16, θ3_exp_eq_tsum 4]
    have h := Real.tsum_exp_neg_mul_int_sq (by norm_num : (0 : ℝ) < 4)
    rw [h]
    have h4half : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
      rw [← Real.sqrt_eq_rpow]
      norm_num
    rw [h4half]
    have hrec : ∑' n : ℤ, Real.exp (-Real.pi / 4 * (n : ℝ) ^ 2) = θ3 r := by
      have hr_eq : r = Real.exp (-Real.pi * (1 / 4)) := by
        simp only [r]; congr 1; ring
      rw [hr_eq, θ3_exp_eq_tsum (1 / 4)]
      congr 1; ext n; congr 1; ring
    rw [hrec]
    ring
  have h4eq_odd : θ4 (Real.exp (-Real.pi)) = θodd r := by
    have hsplit := θ3_split_parity hr0 hr1
    have hq40 : 0 ≤ r ^ 4 := pow_nonneg hr0 4
    have hq41 : r ^ 4 < 1 := by
      rw [hr4, Real.exp_lt_one_iff]; linarith [Real.pi_pos]
    have hadd := θ3_add_θ4 hq40 hq41
    rw [hr4] at hsplit hadd hmod
    linarith
  have hq0 : 0 ≤ r ^ 2 := sq_nonneg r
  have hq1 : r ^ 2 < 1 := by nlinarith
  have hsum := θ3_sq_add_θ4_sq hq0 hq1
  have hdiff := θ3_sq_sub_θ4_sq hr0 hr1
  have hprod := θ3_mul_θ4 hq0 hq1
  have hq2 : (r ^ 2) ^ 2 = Real.exp (-Real.pi) := by rw [← pow_mul]; exact hr4
  rw [hq2] at hsum hprod
  set A := θ3 (r ^ 2) ^ 2
  set B := θ4 (r ^ 2) ^ 2
  have hAB : (θ4 (Real.exp (-Real.pi)) ^ 2) ^ 2 = A * B := by
    rw [← hprod]; ring
  have hdiff2 : (θ4 (Real.exp (-Real.pi)) ^ 2) ^ 2 = ((A - B) / 2) ^ 2 := by
    rw [h4eq_odd]
    have : θodd r ^ 2 = (A - B) / 2 := by linarith
    rw [this]
  have hsq : (θ3 (Real.exp (-Real.pi)) ^ 2) ^ 2 =
      (Real.sqrt 2 * θ4 (Real.exp (-Real.pi)) ^ 2) ^ 2 := by
    have hA_plus_B : θ3 (Real.exp (-Real.pi)) ^ 2 = (A + B) / 2 := by linarith
    rw [hA_plus_B, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have h4AB : ((A - B) / 2) ^ 2 = A * B := by linarith
    have halg : ((A + B) / 2) ^ 2 = ((A - B) / 2) ^ 2 + A * B := by ring
    linarith
  have hnonneg1 : 0 ≤ θ3 (Real.exp (-Real.pi)) ^ 2 := sq_nonneg _
  have hnonneg2 : 0 ≤ Real.sqrt 2 * θ4 (Real.exp (-Real.pi)) ^ 2 :=
    mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)
  exact (sq_eq_sq₀ hnonneg1 hnonneg2).1 hsq

/- Part 2: AGM integral and evaluation via the Beta/Gamma integral -/

noncomputable def J (a b : ℝ) : ℝ :=
  ∫ t : ℝ, (Real.sqrt ((t ^ 2 + a ^ 2) * (t ^ 2 + b ^ 2)))⁻¹

lemma theta3Coeff_nonneg (n : ℕ) : (0 : ℤ) ≤ OMA.S_oeis_a309948.theta3Coeff n := by
  unfold OMA.S_oeis_a309948.theta3Coeff
  split_ifs <;> norm_num

lemma theta3Coeff_zero : OMA.S_oeis_a309948.theta3Coeff 0 = 1 := by
  simp [OMA.S_oeis_a309948.theta3Coeff]

lemma hasSum_theta3Coeff {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    HasSum (fun n : ℕ => (OMA.S_oeis_a309948.theta3Coeff n : ℝ) * q ^ n) (θ3 q) := by
  set f : ℕ → ℝ := fun n => (OMA.S_oeis_a309948.theta3Coeff n : ℝ) * q ^ n
  have hsq_inj : Function.Injective (fun k : ℕ => k ^ 2) := by
    intro i j hij
    have : i * i = j * j := by simpa [sq] using hij
    exact Nat.mul_self_inj.1 this
  have hsupport : ∀ n, n ∉ Set.range (fun k : ℕ => k ^ 2) → f n = 0 := by
    intro n hn
    have hnsq : ¬ IsSquare n := by
      rintro ⟨k, rfl⟩
      exact hn ⟨k, by ring⟩
    have hn0 : n ≠ 0 := by
      rintro rfl
      exact hn ⟨0, by ring⟩
    simp [f, OMA.S_oeis_a309948.theta3Coeff, hn0, hnsq]
  rw [← hsq_inj.hasSum_iff hsupport]
  have hcomp : (f ∘ fun k : ℕ => k ^ 2) = fun k : ℕ => if k = 0 then 1 else 2 * q ^ (k ^ 2) := by
    ext k
    cases k with
    | zero => simp [f, theta3Coeff_zero]
    | succ k =>
      have hsq : IsSquare ((k + 1) ^ 2) := ⟨k + 1, by ring⟩
      simp [f, OMA.S_oeis_a309948.theta3Coeff, hsq]
  rw [hcomp]
  have hsumm : Summable (fun k : ℕ => q ^ ((k + 1) ^ 2)) := by
    refine Summable.of_nonneg_of_le (fun k => pow_nonneg hq0 _) (fun k => ?_)
      ((summable_geometric_of_lt_one hq0 hq1).mul_left q)
    rw [← pow_succ']
    exact pow_le_pow_of_le_one hq0 hq1.le (Nat.le_self_pow (by decide) (k + 1))
  have hhs : HasSum (fun k : ℕ => 2 * q ^ ((k + 1) ^ 2)) (2 * ∑' k : ℕ, q ^ ((k + 1) ^ 2)) :=
    (hsumm.hasSum).mul_left 2
  rw [θ3_eq_one_add_two_tsum hq0 hq1]
  rw [← hasSum_nat_add_iff' 1]
  simpa using hhs

noncomputable def bMaj : ℕ → ℝ
  | 0 => 1
  | n + 1 => ∑ k : Fin (n + 1), bMaj k.1 * (OMA.S_oeis_a309948.theta3Coeff (n + 1 - k.1) : ℝ)

lemma abs_phiNeg (m : ℕ) :
    |(OMA.S_oeis_a309948.phiNeg m : ℝ)| = (OMA.S_oeis_a309948.theta3Coeff m : ℝ) := by
  have h0 : (0 : ℝ) ≤ (OMA.S_oeis_a309948.theta3Coeff m : ℝ) := by
    exact_mod_cast theta3Coeff_nonneg m
  simp only [OMA.S_oeis_a309948.phiNeg, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
    abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg h0]

lemma bMaj_nonneg_and_ge_abs_a (n : ℕ) :
    0 ≤ bMaj n ∧ |(OMA.S_oeis_a309948.inv n : ℝ)| ≤ bMaj n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
      simp [bMaj, OMA.S_oeis_a309948.inv]
    | succ n =>
      constructor
      · simp only [bMaj]
        refine Finset.sum_nonneg (fun k _ => ?_)
        exact mul_nonneg (ih k.1 k.2).1 (by exact_mod_cast theta3Coeff_nonneg _)
      · simp only [bMaj, OMA.S_oeis_a309948.inv, Int.cast_neg, Int.cast_sum, Int.cast_mul, abs_neg]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        refine Finset.sum_le_sum (fun k _ => ?_)
        have hr4 : (0 : ℝ) ≤ (OMA.S_oeis_a309948.theta3Coeff (n + 1 - k.1) : ℝ) := by
          exact_mod_cast theta3Coeff_nonneg _
        rw [abs_mul, abs_phiNeg]
        exact mul_le_mul_of_nonneg_right (ih k.1 k.2).2 hr4

lemma θ3_exp_neg_pi_lt_two : θ3 (Real.exp (-Real.pi)) < 2 := by
  set x := Real.exp (-Real.pi)
  have hx0 : 0 ≤ x := (Real.exp_pos _).le
  have hx20 : x < 1 / 20 := exp_neg_pi_lt_inv_twenty
  have hx1 : x < 1 := hx20.trans (by norm_num)
  have hle : θ3 x ≤ 1 + 2 * (x / (1 - x)) := θ3_le_bound hx0 hx1
  have hfrac : x / (1 - x) < 1 / 19 := by
    rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
    linarith
  linarith

lemma summable_norm_a_mul_pow :
    Summable (fun n : ℕ => ‖(OMA.S_oeis_a309948.inv n : ℝ) * Real.exp (-Real.pi) ^ n‖) := by
  set x := Real.exp (-Real.pi)
  have hx0 : 0 ≤ x := (Real.exp_pos _).le
  have hx1 : x < 1 := exp_neg_pi_lt_inv_twenty.trans (by norm_num)
  have hr4_has : HasSum (fun n : ℕ => (OMA.S_oeis_a309948.theta3Coeff n : ℝ) * x ^ n) (θ3 x) :=
    hasSum_theta3Coeff hx0 hx1
  have hr4_shift : HasSum (fun m : ℕ => (OMA.S_oeis_a309948.theta3Coeff (m + 1) : ℝ) * x ^ (m + 1))
      (θ3 x - 1) := by
    have h := (hasSum_nat_add_iff' 1).2 hr4_has
    simp only [Finset.sum_range_one, theta3Coeff_zero, Int.cast_one, pow_zero, mul_one] at h
    simpa [add_comm] using h
  set P := θ3 x - 1
  have hP0 : 0 ≤ P := by
    have h1 := one_le_θ3 hx0 hx1
    linarith
  have hP1 : P < 1 := by linarith [θ3_exp_neg_pi_lt_two]
  have hb_summ : Summable (fun n : ℕ => bMaj n * x ^ n) := by
    refine summable_of_sum_range_le
      (fun n => mul_nonneg (bMaj_nonneg_and_ge_abs_a n).1 (pow_nonneg hx0 n))
      (c := (1 - P)⁻¹) (fun N => ?_)
    cases N with
    | zero =>
      simp only [Finset.sum_range_zero]
      exact inv_nonneg.2 (by linarith)
    | succ N =>
      set S := ∑ n ∈ Finset.range (N + 1), bMaj n * x ^ n
      have hS_split : S = 1 + ∑ n ∈ Finset.range N, bMaj (n + 1) * x ^ (n + 1) := by
        simp only [S, Finset.sum_range_succ']
        simp only [bMaj, pow_zero, mul_one]
        ring
      have hdouble : ∑ n ∈ Finset.range N, bMaj (n + 1) * x ^ (n + 1) ≤ S * P := by
        have hrew : ∑ n ∈ Finset.range N, bMaj (n + 1) * x ^ (n + 1) =
            ∑ n ∈ Finset.range N, ∑ k ∈ Finset.range (n + 1),
              (bMaj k * x ^ k) * ((OMA.S_oeis_a309948.theta3Coeff (n + 1 - k) : ℝ) * x ^ (n + 1 - k)) := by
          refine Finset.sum_congr rfl (fun n _ => ?_)
          simp only [bMaj]
          rw [Fin.sum_univ_eq_sum_range (fun k => bMaj k * (OMA.S_oeis_a309948.theta3Coeff (n + 1 - k) : ℝ)),
            Finset.sum_mul]
          refine Finset.sum_congr rfl (fun k hk => ?_)
          have hkn : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
          have hpow : x ^ k * x ^ (n + 1 - k) = x ^ (n + 1) := by
            rw [← pow_add]; congr 1; omega
          calc bMaj k * (OMA.S_oeis_a309948.theta3Coeff (n + 1 - k) : ℝ) * x ^ (n + 1)
              = bMaj k * (OMA.S_oeis_a309948.theta3Coeff (n + 1 - k) : ℝ) *
                  (x ^ k * x ^ (n + 1 - k)) := by rw [hpow]
            _ = _ := by ring
        rw [hrew]
        set fB : ℕ → ℝ := fun k => bMaj k * x ^ k
        set fR : ℕ → ℝ := fun m => (OMA.S_oeis_a309948.theta3Coeff (m + 1) : ℝ) * x ^ (m + 1)
        have hsub : ∑ n ∈ Finset.range N, ∑ k ∈ Finset.range (n + 1),
            fB k * ((OMA.S_oeis_a309948.theta3Coeff (n + 1 - k) : ℝ) * x ^ (n + 1 - k)) ≤
            (∑ k ∈ Finset.range (N + 1), fB k) * (∑ m ∈ Finset.range N, fR m) := by
          rw [Finset.sum_mul_sum, ← Finset.sum_product', Finset.sum_sigma']
          set Dom := (Finset.range N).sigma (fun n => Finset.range (n + 1))
          set Cod := Finset.range (N + 1) ×ˢ Finset.range N
          set φ : (Σ _ : ℕ, ℕ) → ℕ × ℕ := fun p => (p.2, p.1 - p.2)
          have hmap : ∑ p ∈ Dom,
              fB p.2 * ((OMA.S_oeis_a309948.theta3Coeff (p.1 + 1 - p.2) : ℝ) * x ^ (p.1 + 1 - p.2)) =
              ∑ q ∈ Dom.image φ, fB q.1 * fR q.2 := by
            rw [Finset.sum_image]
            · refine Finset.sum_congr rfl (fun p hp => ?_)
              rcases p with ⟨n, k⟩
              simp only [Dom, Finset.mem_sigma, Finset.mem_range] at hp
              simp only [φ, fR]
              have hidx : n - k + 1 = n + 1 - k := by omega
              rw [hidx]
            · intro p₁ hp₁ p₂ hp₂ heq
              rcases p₁ with ⟨n₁, k₁⟩
              rcases p₂ with ⟨n₂, k₂⟩
              simp only [Dom, Finset.mem_coe, Finset.mem_sigma, Finset.mem_range] at hp₁ hp₂
              simp only [φ, Prod.mk.injEq] at heq
              have hk : k₁ = k₂ := heq.1
              have hn : n₁ = n₂ := by omega
              subst hk; subst hn; rfl
          rw [hmap]
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun q _ _ => ?_)
          · intro q hq
            rcases Finset.mem_image.1 hq with ⟨⟨n, k⟩, hnk, rfl⟩
            simp only [Dom, Finset.mem_sigma, Finset.mem_range] at hnk
            simp only [Cod, φ, Finset.mem_product, Finset.mem_range]
            omega
          · exact mul_nonneg (mul_nonneg (bMaj_nonneg_and_ge_abs_a q.1).1 (pow_nonneg hx0 _))
              (mul_nonneg (by exact_mod_cast theta3Coeff_nonneg _) (pow_nonneg hx0 _))
        have hP_ge : ∑ m ∈ Finset.range N, fR m ≤ P := by
          rw [← hr4_shift.tsum_eq]
          exact hr4_shift.summable.sum_le_tsum (Finset.range N) (fun m _ =>
            mul_nonneg (by exact_mod_cast theta3Coeff_nonneg _) (pow_nonneg hx0 _))
        have hS0 : 0 ≤ S := Finset.sum_nonneg (fun k _ =>
          mul_nonneg (bMaj_nonneg_and_ge_abs_a k).1 (pow_nonneg hx0 k))
        exact hsub.trans (mul_le_mul_of_nonneg_left hP_ge hS0)
      have hS_le : S ≤ 1 + S * P := by linarith
      have h1mP : 0 < 1 - P := by linarith
      have hmul : S * (1 - P) ≤ 1 := by linarith
      rw [← one_div, le_div_iff₀ h1mP]
      exact hmul
  refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_) hb_summ
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hx0 n)]
  exact mul_le_mul_of_nonneg_right (bMaj_nonneg_and_ge_abs_a n).2 (pow_nonneg hx0 n)

lemma neg_one_pow_sq_eq_sgn (k : ℕ) : ((-1 : ℝ)) ^ (k ^ 2) = sgn (k : ℤ) := by
  rcases Nat.even_or_odd k with h | h
  · rw [(Nat.even_pow.2 ⟨h, by norm_num⟩).neg_one_pow]
    obtain ⟨j, hj⟩ := h
    have e : (k : ℤ) = 2 * (j : ℤ) := by omega
    rw [e, sgn_two_mul]
  · rw [(Odd.pow h : Odd (k ^ 2)).neg_one_pow]
    obtain ⟨j, hj⟩ := h
    have e : (k : ℤ) = 2 * (j : ℤ) + 1 := by omega
    rw [e, sgn_two_mul_add_one]

lemma hasSum_phiNeg {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    HasSum (fun n : ℕ => (OMA.S_oeis_a309948.phiNeg n : ℝ) * q ^ n) (θ4 q) := by
  set f : ℕ → ℝ := fun n => (OMA.S_oeis_a309948.phiNeg n : ℝ) * q ^ n
  have hsq_inj : Function.Injective (fun k : ℕ => k ^ 2) := by
    intro i j hij
    have : i * i = j * j := by simpa [sq] using hij
    exact Nat.mul_self_inj.1 this
  have hsupport : ∀ n, n ∉ Set.range (fun k : ℕ => k ^ 2) → f n = 0 := by
    intro n hn
    have hnsq : ¬ IsSquare n := by
      rintro ⟨k, rfl⟩
      exact hn ⟨k, by ring⟩
    have hn0 : n ≠ 0 := by
      rintro rfl
      exact hn ⟨0, by ring⟩
    simp [f, OMA.S_oeis_a309948.phiNeg, OMA.S_oeis_a309948.theta3Coeff, hn0, hnsq]
  rw [← hsq_inj.hasSum_iff hsupport]
  have hcomp : (f ∘ fun k : ℕ => k ^ 2) =
      fun k : ℕ => if k = 0 then 1 else 2 * (sgn (k : ℤ) * q ^ (k ^ 2)) := by
    ext k
    cases k with
    | zero => simp [f, OMA.S_oeis_a309948.phiNeg, theta3Coeff_zero]
    | succ k =>
      have hsq : IsSquare ((k + 1) ^ 2) := ⟨k + 1, by ring⟩
      have hs := neg_one_pow_sq_eq_sgn (k + 1)
      simp only [f, Function.comp, OMA.S_oeis_a309948.phiNeg, OMA.S_oeis_a309948.theta3Coeff,
        if_neg (show (k + 1) ^ 2 ≠ 0 by positivity), if_pos hsq, Int.cast_mul, Int.cast_pow,
        Int.cast_neg, Int.cast_one, Int.cast_ofNat, if_neg (show k + 1 ≠ 0 by omega), hs]
      ring
  rw [hcomp]
  have h0 : Summable (fun k : ℕ => q ^ ((k + 1) ^ 2)) := by
    refine Summable.of_nonneg_of_le (fun k => pow_nonneg hq0 _) (fun k => ?_)
      ((summable_geometric_of_lt_one hq0 hq1).mul_left q)
    rw [← pow_succ']
    exact pow_le_pow_of_le_one hq0 hq1.le (Nat.le_self_pow (by decide) (k + 1))
  have hsumm : Summable (fun k : ℕ => sgn ((k : ℤ) + 1) * q ^ ((k + 1) ^ 2)) := by
    refine Summable.of_norm ?_
    refine h0.congr (fun k => ?_)
    rw [norm_mul, Real.norm_eq_abs, abs_sgn, one_mul, Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg hq0 _)]
  have hhs : HasSum (fun k : ℕ => 2 * (sgn ((k : ℤ) + 1) * q ^ ((k + 1) ^ 2)))
      (2 * ∑' k : ℕ, sgn ((k : ℤ) + 1) * q ^ ((k + 1) ^ 2)) :=
    (hsumm.hasSum).mul_left 2
  rw [θ4_eq_one_add_two_tsum hq0 hq1]
  rw [← hasSum_nat_add_iff' 1]
  simpa using hhs

lemma phiNeg_zero : OMA.S_oeis_a309948.phiNeg 0 = 1 := by
  simp [OMA.S_oeis_a309948.phiNeg, theta3Coeff_zero]

lemma hasSum_phiSq {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    HasSum (fun n : ℕ => (OMA.S_oeis_a309948.phiSq n : ℝ) * x ^ n) (θ3 (x ^ 2)) := by
  have h := hasSum_theta3Coeff (q := x ^ 2) (by positivity) (by nlinarith)
  have hinj : Function.Injective (fun m : ℕ => 2 * m) := fun a b hab => by simp at hab; omega
  have hsupp : ∀ n, n ∉ Set.range (fun m : ℕ => 2 * m) →
      (OMA.S_oeis_a309948.phiSq n : ℝ) * x ^ n = 0 := by
    intro n hn
    have hodd : n % 2 ≠ 0 := fun h0 => hn ⟨n / 2, by show 2 * (n / 2) = n; omega⟩
    simp [OMA.S_oeis_a309948.phiSq, hodd]
  rw [← hinj.hasSum_iff hsupp]
  convert h using 1
  ext m
  simp only [Function.comp, OMA.S_oeis_a309948.phiSq]
  rw [if_pos (by omega), show 2 * m / 2 = m by omega, pow_mul]

lemma main_proof :
    HasSum (fun k : ℕ => (OMA.S_oeis_a309948.A208850 k : ℝ) / Real.exp ((k : ℝ) * Real.pi))
      (Real.sqrt (1 / 2 + 1 / Real.sqrt 2)) := by
  set x := Real.exp (-Real.pi)
  have hx0 : 0 ≤ x := (Real.exp_pos _).le
  have hx1 : x < 1 := exp_neg_pi_lt_inv_twenty.trans (by norm_num)
  have hx3 : x < 1 / 3 := exp_neg_pi_lt_inv_twenty.trans (by norm_num)
  -- the series of 1 / theta_4
  have ha_norm : Summable (fun k : ℕ => ‖(OMA.S_oeis_a309948.inv k : ℝ) * x ^ k‖) :=
    summable_norm_a_mul_pow
  have hp_has : HasSum (fun m : ℕ => (OMA.S_oeis_a309948.phiNeg m : ℝ) * x ^ m) (θ4 x) :=
    hasSum_phiNeg hx0 hx1
  have hp_norm : Summable (fun m : ℕ => ‖(OMA.S_oeis_a309948.phiNeg m : ℝ) * x ^ m‖) := by
    have heq : (fun m : ℕ => ‖(OMA.S_oeis_a309948.phiNeg m : ℝ) * x ^ m‖) =
        fun m => (OMA.S_oeis_a309948.theta3Coeff m : ℝ) * x ^ m := by
      ext m
      rw [norm_mul, Real.norm_eq_abs, abs_phiNeg, Real.norm_eq_abs,
        abs_of_nonneg (pow_nonneg hx0 m)]
    rw [heq]
    exact (hasSum_theta3Coeff hx0 hx1).summable
  have hmul := tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm ha_norm hp_norm
  rw [hp_has.tsum_eq] at hmul
  have hinner : ∀ n : ℕ,
      (∑ k ∈ Finset.range (n + 1),
        ((OMA.S_oeis_a309948.inv k : ℝ) * x ^ k) *
          ((OMA.S_oeis_a309948.phiNeg (n - k) : ℝ) * x ^ (n - k))) =
      if n = 0 then 1 else 0 := by
    intro n
    cases n with
    | zero =>
      simp [OMA.S_oeis_a309948.inv, phiNeg_zero]
    | succ n =>
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      have hfactor : (∑ k ∈ Finset.range (n + 2),
          ((OMA.S_oeis_a309948.inv k : ℝ) * x ^ k) *
            ((OMA.S_oeis_a309948.phiNeg (n + 1 - k) : ℝ) * x ^ (n + 1 - k))) =
          (∑ k ∈ Finset.range (n + 2),
            (OMA.S_oeis_a309948.inv k : ℝ) * (OMA.S_oeis_a309948.phiNeg (n + 1 - k) : ℝ)) *
            x ^ (n + 1) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl (fun k hk => ?_)
        have hkn : k ≤ n + 1 := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
        have hpow : x ^ k * x ^ (n + 1 - k) = x ^ (n + 1) := by
          rw [← pow_add, Nat.add_sub_of_le hkn]
        calc (OMA.S_oeis_a309948.inv k : ℝ) * x ^ k *
              ((OMA.S_oeis_a309948.phiNeg (n + 1 - k) : ℝ) * x ^ (n + 1 - k))
            = (OMA.S_oeis_a309948.inv k : ℝ) * (OMA.S_oeis_a309948.phiNeg (n + 1 - k) : ℝ) *
                (x ^ k * x ^ (n + 1 - k)) := by ring
          _ = _ := by rw [hpow]
      rw [hfactor]
      have hzero : (∑ k ∈ Finset.range (n + 2),
          (OMA.S_oeis_a309948.inv k : ℝ) * (OMA.S_oeis_a309948.phiNeg (n + 1 - k) : ℝ)) = 0 := by
        rw [Finset.sum_range_succ, Nat.sub_self, phiNeg_zero, Int.cast_one, mul_one]
        simp only [OMA.S_oeis_a309948.inv, Int.cast_neg, Int.cast_sum, Int.cast_mul]
        rw [Fin.sum_univ_eq_sum_range (fun k =>
          (OMA.S_oeis_a309948.inv k : ℝ) * (OMA.S_oeis_a309948.phiNeg (n + 1 - k) : ℝ))]
        ring
      rw [hzero, zero_mul]
  have hrhs : (∑' n : ℕ, ∑ k ∈ Finset.range (n + 1),
      ((OMA.S_oeis_a309948.inv k : ℝ) * x ^ k) *
        ((OMA.S_oeis_a309948.phiNeg (n - k) : ℝ) * x ^ (n - k))) = 1 := by
    simp only [hinner, tsum_ite_eq]
  rw [hrhs] at hmul
  have h4pos : 0 < θ4 x := θ4_pos_of_lt_third hx0 hx3
  have hinv : (∑' k : ℕ, (OMA.S_oeis_a309948.inv k : ℝ) * x ^ k) = 1 / θ4 x := by
    rw [eq_div_iff h4pos.ne']
    exact hmul
  -- the series of theta_3(q^2), and the product
  have hs_has := hasSum_phiSq hx0 hx1
  have hs_norm : Summable (fun m : ℕ => ‖(OMA.S_oeis_a309948.phiSq m : ℝ) * x ^ m‖) := by
    refine hs_has.summable.congr (fun m => ?_)
    have h0 : (0 : ℝ) ≤ (OMA.S_oeis_a309948.phiSq m : ℝ) := by
      unfold OMA.S_oeis_a309948.phiSq
      split_ifs
      · exact_mod_cast theta3Coeff_nonneg _
      · norm_num
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg h0, Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg hx0 m)]
  have hprod := tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hs_norm ha_norm
  have hprod_summ := summable_norm_sum_mul_range_of_summable_norm hs_norm ha_norm
  have hcoef : ∀ n : ℕ, (∑ k ∈ Finset.range (n + 1),
      ((OMA.S_oeis_a309948.phiSq k : ℝ) * x ^ k) *
        ((OMA.S_oeis_a309948.inv (n - k) : ℝ) * x ^ (n - k))) =
      (OMA.S_oeis_a309948.A208850 n : ℝ) * x ^ n := by
    intro n
    simp only [OMA.S_oeis_a309948.A208850, Int.cast_sum, Int.cast_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    have hkn : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    have hpow : x ^ k * x ^ (n - k) = x ^ n := by rw [← pow_add, Nat.add_sub_of_le hkn]
    rw [← hpow]
    ring
  simp only [hcoef] at hprod hprod_summ
  rw [hs_has.tsum_eq, hinv] at hprod
  have ha_has : HasSum (fun n : ℕ => (OMA.S_oeis_a309948.A208850 n : ℝ) * x ^ n)
      (θ3 (x ^ 2) * (1 / θ4 x)) := by
    rw [hprod]
    exact hprod_summ.of_norm.hasSum
  -- the value
  have hG : θ3 (x ^ 2) * (1 / θ4 x) =
      Real.sqrt (1 / 2 + 1 / Real.sqrt 2) := by
    have hq2 : x ^ 2 < 1 := by nlinarith
    have h3pos : 0 < θ3 (x ^ 2) := lt_of_lt_of_le (by norm_num) (one_le_θ3 (by positivity) hq2)
    have hsq2 := θ3_exp_neg_pi_sq_eq_sqrt_two_mul_θ4
    have hadd := θ3_sq_add_θ4_sq hx0 hx1
    have hr2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hT0 : 0 ≤ Real.sqrt (1 / 2 + 1 / Real.sqrt 2) := Real.sqrt_nonneg _
    have hL0 : 0 ≤ θ3 (x ^ 2) * (1 / θ4 x) := by positivity
    refine (pow_left_inj₀ hL0 hT0 (two_ne_zero)).1 ?_
    have hT2 : (Real.sqrt (1 / 2 + 1 / Real.sqrt 2)) ^ 2 = (1 + Real.sqrt 2) / 2 := by
      rw [Real.sq_sqrt (by positivity)]
      have hs : (0 : ℝ) < Real.sqrt 2 := by positivity
      rw [div_add_div _ _ (by norm_num) hs.ne', div_eq_div_iff (by positivity) (by norm_num)]
      nlinarith [hr2]
    rw [hT2]
    have h3sq : θ3 (x ^ 2) ^ 2 = θ4 x ^ 2 * (Real.sqrt 2 + 1) / 2 := by
      have : θ3 x ^ 2 = Real.sqrt 2 * θ4 x ^ 2 := hsq2
      nlinarith [hadd, this]
    rw [mul_pow, h3sq, div_pow]
    field_simp
    ring
  have heq_fn : (fun k : ℕ => (OMA.S_oeis_a309948.A208850 k : ℝ) / Real.exp ((k : ℝ) * Real.pi)) =
      fun k : ℕ => (OMA.S_oeis_a309948.A208850 k : ℝ) * x ^ k := by
    ext k
    simp only [x, ← Real.exp_nat_mul, div_eq_mul_inv, ← Real.exp_neg]
    congr 2
    ring
  rw [heq_fn, ← hG]
  exact ha_has

end NeonProof

theorem OMA.solution : type_of% @OMA.S_oeis_a309948.main :=
  NeonProof.main_proof
