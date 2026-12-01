import OMAStatements.S_oeis_a283271
import Mathlib

-- Adapted from the merged A023873 proof, PR #43819.
namespace OMA.S_oeis_a023873

open Polynomial

/-- The base for the k-th factor, up to degree n. For positive m the
geometric sum agrees with the inverse of 1-X^k through that degree.
For negative m the base is 1-X^k itself. -/
noncomputable def factorBase (m : ℤ) (n k : ℕ) : Polynomial ℤ :=
  if 0 ≤ m then ∑ j ∈ Finset.range (n + 1), X ^ (k * j)
  else 1 - X ^ k

/-- Factors with k > n have no effect on the requested coefficient.
The absolute exponent is |m| * n * k^4, including when m is zero. -/
noncomputable def u (m : ℤ) (n : ℕ) : ℤ :=
  (∏ k ∈ Finset.Icc 1 n, (factorBase m n k) ^ (m.natAbs * n * k ^ 4)).coeff n


end OMA.S_oeis_a023873


-- Problem: Peter Bala's supercongruence for OEIS A023873
-- Upstream: formal-conjectures :0 (declaration OMA.S_oeis_a023873.main)
-- Source: merged A023873 proof, PR #43819.
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace A023873

open Finset PowerSeries
noncomputable section

abbrev Series := PowerSeries ℚ

def euler (S : Series) : Series := X * derivative ℚ S

theorem coeff_euler (S : Series) (k : ℕ) :
    coeff k (euler S) = k * coeff k S := by
  cases k with
  | zero => simp [euler, coeff_zero_eq_constantCoeff]
  | succ k => simp [euler, coeff_succ_X_mul, coeff_derivative, mul_comm]

theorem euler_mul (B U : Series) :
    euler (B*U) = euler B * U + B * euler U := by
  simp only [euler, Derivation.leibniz, smul_eq_mul]
  ring

theorem integrate_coeff (B V U : Series) (t : ℚ) (n : ℕ)
    (hd : euler B = C t * V * B) :
    coeff n (B * euler U) =
      n * coeff n (B*U) - t * coeff n (B*V*U) := by
  have h := congrArg (coeff n) (euler_mul B U)
  rw [coeff_euler, hd, show C t * V * B * U = C t * (B*V*U) by ring,
    map_add, coeff_C_mul] at h
  linarith

def good (p d : ℕ) (x : ℚ) : Prop := padicNorm p x ≤ (p : ℚ)⁻¹ ^ d

def bounded (p d : ℕ) (S : Series) : Prop := ∀ k, good p d (coeff k S)

variable {p : ℕ} [hp : Fact p.Prime]

theorem good_add {d : ℕ} {x y : ℚ} (hx : good p d x) (hy : good p d y) :
    good p d (x+y) := padicNorm.nonarchimedean.trans (max_le hx hy)

theorem good_sub {d : ℕ} {x y : ℚ} (hx : good p d x) (hy : good p d y) :
    good p d (x-y) := padicNorm.sub.trans (max_le hx hy)

theorem good_mul {a b : ℕ} {x y : ℚ} (hx : good p a x) (hy : good p b y) :
    good p (a+b) (x*y) := by
  unfold good at *
  rw [padicNorm.mul, pow_add]
  exact mul_le_mul hx hy (padicNorm.nonneg _) (by positivity)

theorem good_int {d : ℕ} {z : ℤ} :
    good p d z ↔ (p : ℤ)^d ∣ z := by
  simpa [good, zpow_neg, inv_pow] using
    (padicNorm.dvd_iff_norm_le (p := p) (n := d) (z := z)).symm

theorem bound_prod {a b : ℕ} {A B : Series} (ha : bounded p a A) (hb : bounded p b B) :
    bounded p (a+b) (A*B) := by
  intro k
  rw [coeff_mul]
  exact padicNorm.sum_le' (fun i _ => good_mul (ha i.1) (hb i.2)) (by positivity)

theorem integral_prod {A B : Series} (ha : bounded p 0 A) (hb : bounded p 0 B) :
    bounded p 0 (A*B) := bound_prod ha hb

theorem integral_pow {A : Series} (ha : bounded p 0 A) (k : ℕ) :
    bounded p 0 (A^k) := by
  induction k with
  | zero =>
    intro n
    simp only [pow_zero, coeff_one, good]
    split <;> simp
  | succ k ih => simpa [pow_succ] using integral_prod ih ha

theorem integral_euler_coeff {B V U : Series} {t : ℚ} {n r : ℕ}
    (hb : bounded p 0 B) (hv : bounded p 0 V) (hu : bounded p 0 U)
    (hn : good p r n) (ht : good p r t) (hd : euler B = C t * V * B) :
    good p r (coeff n (B * euler U)) := by
  rw [integrate_coeff B V U t n hd]
  apply good_sub
  · simpa using good_mul hn (integral_prod hb hu n)
  · simpa using good_mul ht (integral_prod (integral_prod hb hv) hu n)

theorem integrated_quadratic {B V H G J K : Series} {t : ℚ} {n r : ℕ}
    (hb : bounded p 0 B) (hv : bounded p 0 V) (hj : bounded p 0 J) (hk : bounded p 0 K)
    (hn : good p r n) (ht : good p r t) (hd : euler B = C t * V * B)
    (hH : euler G = H) (hG : euler J = G)
    (hK : euler K = C (1/2 : ℚ) * H^2 - V*G) :
    good p (3*r) (t * coeff n (B*H) + t^2 / 2 * coeff n (B*H^2)) := by
  have h1 := integrate_coeff B V G t n hd
  rw [hH] at h1
  have h2 := integral_euler_coeff hb hv hj hn ht hd
  rw [hG] at h2
  have h3 := integral_euler_coeff hb hv hk hn ht hd
  have hid : B * euler K = C (1/2 : ℚ) * (B*H^2) - B*V*G := by rw [hK]; ring
  rw [hid, map_sub, coeff_C_mul] at h3
  have h4 := good_add (good_mul (good_mul ht hn) h2) (good_mul (good_mul ht ht) h3)
  rw [show r+r+r = 3*r by omega] at h4
  convert h4 using 1
  rw [h1]
  ring

theorem factorial_loss {p j r : ℕ} [Fact p.Prime]
    (hp7 : 7 ≤ p) (hj : 3 ≤ j) (hr : 0 < r) :
    3*r + padicValNat p j.factorial ≤ j*r := by
  have h := sub_one_mul_padicValNat_factorial_lt_of_ne_zero p (n := j) (by omega)
  have h6 : 6 * padicValNat p j.factorial ≤ (p-1)*padicValNat p j.factorial :=
    Nat.mul_le_mul_right _ (by omega)
  have hsmall : padicValNat p j.factorial ≤ j-3 := by omega
  have hh := Nat.mul_le_mul_left (j-3) (show 1 ≤ r by omega)
  have heq : j*r = 3*r + (j-3)*r := by rw [← Nat.add_mul]; congr 1; omega
  omega


theorem good_pow {r : ℕ} {t : ℚ} (ht : good p r t) (j : ℕ) :
    good p (j*r) (t^j) := by
  induction j with
  | zero => simp [good]
  | succ j ih => simpa [Nat.succ_mul, pow_succ] using good_mul ih ht

theorem good_exp_tail {j r : ℕ} {t : ℚ} (hp7 : 7 ≤ p) (hr : 0 < r)
    (hj : 3 ≤ j) (ht : good p r t) : good p (3*r) (t^j / j.factorial) := by
  have hp0 : (0 : ℚ) < p := by exact_mod_cast hp.out.pos
  have hp1 : (1 : ℚ) ≤ p := by exact_mod_cast hp.out.one_le
  have hle := factorial_loss hp7 hj hr
  have hf : padicNorm p (j.factorial : ℚ) = (p : ℚ)⁻¹ ^ (padicValNat p j.factorial) := by
    rw [padicNorm.eq_zpow_of_nonzero (by exact_mod_cast Nat.factorial_ne_zero j),
      padicValRat.of_nat, zpow_neg, zpow_natCast, inv_pow]
  unfold good
  rw [padicNorm.div, hf, div_le_iff₀ (by positivity), ← pow_add]
  exact (good_pow ht j).trans (pow_le_pow_of_le_one (by positivity)
    (inv_le_one_of_one_le₀ hp1) hle)

theorem bounded_subst {d : ℕ} {F H : Series} (hF : bounded p d F)
    (hH : bounded p 0 H) (hs : HasSubst H) : bounded p d (F.subst H) := by
  intro k
  rw [coeff_subst' hs]
  classical
  let f := fun j : ℕ => coeff j F • coeff k (H^j)
  have hfin : f.HasFiniteSupport := coeff_subst_finite' hs F k
  change good p d (∑ᶠ j, f j)
  rw [finsum_eq_sum_of_support_subset f (s := hfin.toFinset) (fun _ h => hfin.mem_toFinset.mpr h)]
  apply padicNorm.sum_le' _ (by positivity)
  intro j _
  simpa only [f, good, smul_eq_mul, add_zero] using (good_mul (hF j) (integral_pow hH j k))

def expSeries (t : ℚ) : Series := mk fun j => t^j / j.factorial

def quadratic (t : ℚ) (H : Series) : Series := 1 + C t * H + C (t^2/2) * H^2

theorem exp_remainder {r : ℕ} {t : ℚ} (hp7 : 7 ≤ p) (hr : 0 < r) (ht : good p r t) :
    bounded p (3*r) (expSeries t - quadratic t X) := by
  intro j
  simp only [expSeries, quadratic, map_sub, map_add, coeff_mk, coeff_C_mul, coeff_one]
  rcases j with _ | j
  · simp [good]
  rcases j with _ | j
  · simp [good]
  rcases j with _ | j
  · norm_num [good, coeff_X_pow, coeff_X, Nat.factorial, pow_succ]
  · simpa [coeff_X, coeff_X_pow, Nat.succ_eq_add_one] using
      good_exp_tail (t := t) hp7 hr (j := j+3) (by omega) ht

theorem quadratic_subst (H : Series) (hs : HasSubst H) (t : ℚ) :
    (quadratic t X).subst H = quadratic t H := by
  simp only [quadratic, subst_add hs, subst_mul hs, subst_pow hs, subst_X hs, subst_C]
  have h1 : subst H (1 : Series) = (1 : Series) := by rw [← coe_substAlgHom hs, map_one]
  rw [h1]
  rfl

theorem coefficient_reduction {B V H G J K : Series} {t : ℚ} {n r : ℕ}
    (hp7 : 7 ≤ p) (hr : 0 < r) (hs : HasSubst H)
    (hb : bounded p 0 B) (hv : bounded p 0 V) (hh : bounded p 0 H)
    (hj : bounded p 0 J) (hk : bounded p 0 K)
    (hn : good p r n) (ht : good p r t) (hd : euler B = C t * V * B)
    (hH : euler G = H) (hG : euler J = G)
    (hK : euler K = C (1/2 : ℚ) * H^2 - V*G) :
    good p (3*r) (coeff n (B * ((expSeries t).subst H)) - coeff n B) := by
  have hrem := bounded_subst (exp_remainder hp7 hr ht) hh hs
  rw [subst_sub hs, quadratic_subst H hs] at hrem
  have h := bound_prod hb hrem n
  rw [zero_add, mul_sub, map_sub] at h
  have hq := integrated_quadratic hb hv hj hk hn ht hd hH hG hK
  have heq : B * quadratic t H = B + C t * (B*H) + C (t^2/2) * (B*H^2) := by
    unfold quadratic
    ring
  rw [heq, map_add, map_add, coeff_C_mul, coeff_C_mul] at h
  convert good_add h hq using 1
  ring


def lambert (f : ℕ → ℕ → ℚ) : Series :=
  mk fun k => ∑ x ∈ k.divisorsAntidiagonal, f x.1 x.2

theorem lambert_zero (f : ℕ → ℕ → ℚ) : constantCoeff (lambert f) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  simp [lambert]

theorem euler_lambert (f : ℕ → ℕ → ℚ) :
    euler (lambert f) = lambert (fun a b => (a:ℚ)*b*f a b) := by
  ext k
  rw [coeff_euler]
  simp only [lambert, coeff_mk, mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [← (Nat.mem_divisorsAntidiagonal.mp hi).1, Nat.cast_mul]

def hWeight (p a b : ℕ) : ℚ := if p ∣ b then 0 else (a:ℚ)^4 / b
def gWeight (p a b : ℕ) : ℚ := if p ∣ b then 0 else (a:ℚ)^3 / (b:ℚ)^2
def jWeight (p a b : ℕ) : ℚ := if p ∣ b then 0 else (a:ℚ)^2 / (b:ℚ)^3
def vWeight (p a b : ℕ) : ℚ := if p ∣ b then (a:ℚ)^5 else 0

theorem euler_g (p : ℕ) : euler (lambert (gWeight p)) = lambert (hWeight p) := by
  rw [euler_lambert]
  congr 1
  funext a b
  by_cases h : p ∣ b
  · simp [hWeight,gWeight,h]
  · have hb : (b:ℚ) ≠ 0 := by exact_mod_cast (fun h0 : b=0 => h (h0 ▸ dvd_zero p))
    simp only [gWeight,hWeight,if_neg h]
    field_simp

theorem euler_j (p : ℕ) : euler (lambert (jWeight p)) = lambert (gWeight p) := by
  rw [euler_lambert]
  congr 1
  funext a b
  by_cases h : p ∣ b
  · simp [jWeight,gWeight,h]
  · have hb : (b:ℚ) ≠ 0 := by exact_mod_cast (fun h0 : b=0 => h (h0 ▸ dvd_zero p))
    simp only [jWeight,gWeight,if_neg h]
    field_simp

theorem lambert_bounded {f : ℕ → ℕ → ℚ} (hf : ∀ a b, good p 0 (f a b)) :
    bounded p 0 (lambert f) := by
  intro k
  rw [lambert, coeff_mk]
  exact padicNorm.sum_le' (fun i _ => hf i.1 i.2) (by positivity)

theorem unit_fraction (a b i j : ℕ) (hb : ¬p ∣ b) :
    good p 0 ((a:ℚ)^i / (b:ℚ)^j) := by
  have hpb : ¬p ∣ b^j := fun h => hb (hp.out.dvd_of_dvd_pow h)
  have h := (padicNorm.nat_eq_one_iff (p := p) _).mpr hpb
  simpa only [good, pow_zero, ← Nat.cast_pow, padicNorm.div, h, div_one] using
    (show padicNorm p ((a:ℚ)^i / (b:ℚ)^j) ≤ 1 by
      rw [← Nat.cast_pow, ← Nat.cast_pow, padicNorm.div, h, div_one]
      exact padicNorm.of_nat _)

theorem h_bounded : bounded p 0 (lambert (hWeight p)) := by
  apply lambert_bounded
  intro a b
  by_cases hb : p ∣ b
  · simp [hWeight, hb, good]
  · simpa [hWeight, hb] using unit_fraction (p := p) a b 4 1 hb

theorem j_bounded : bounded p 0 (lambert (jWeight p)) := by
  apply lambert_bounded
  intro a b
  by_cases hb : p ∣ b
  · simp [jWeight, hb, good]
  · simpa [jWeight, hb] using unit_fraction (p := p) a b 2 3 hb

theorem v_bounded : bounded p 0 (lambert (vWeight p)) := by
  apply lambert_bounded
  intro a b
  by_cases hb : p ∣ b
  · simp only [vWeight, if_pos hb, good, pow_zero, ← Nat.cast_pow]
    exact padicNorm.of_nat _
  · simp [vWeight, hb, good]


def scaledExp (t : ℚ) (F : Series) : Series := (expSeries t).subst F

theorem deriv_expSeries (t : ℚ) :
    derivative ℚ (expSeries t) = C t * expSeries t := by
  ext k
  rw [coeff_derivative, coeff_C_mul]
  simp only [expSeries, coeff_mk, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one, pow_succ]
  field_simp

theorem euler_exp (t : ℚ) {F : Series} (hs : HasSubst F) :
    euler (scaledExp t F) = C t * euler F * scaledExp t F := by
  unfold euler scaledExp
  rw [derivative_subst hs, deriv_expSeries, subst_mul hs, subst_C]
  change X * (C t * _ * _) = _
  ring

theorem exp_constant (t : ℚ) {F : Series} (hf : constantCoeff F = 0) :
    constantCoeff (scaledExp t F) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply,scaledExp,coeff_subst' (.of_constantCoeff_zero' hf),
    finsum_eq_single _ 0]
  · simp [expSeries,coeff_mk,coeff_one]
  · intro j hj
    simp [coeff_zero_eq_constantCoeff, hf, zero_pow hj]

def agrees (l : ℕ) (A B : Series) : Prop := ∀ k ≤ l, coeff k A = coeff k B

theorem agrees_mul {l : ℕ} {A B U V : Series} (h1 : agrees l A B) (h2 : agrees l U V) :
    agrees l (A*U) (B*V) := by
  intro k hk
  rw [coeff_mul, coeff_mul]
  apply sum_congr rfl
  intro i hi
  have he := mem_antidiagonal.mp hi
  rw [h1 i.1 (by omega), h2 i.2 (by omega)]

theorem ode_unique {l : ℕ} {A B U V : Series}
    (ha : euler A = U*A) (hb : euler B = V*B)
    (h0 : constantCoeff A = constantCoeff B) (hu : constantCoeff U = 0)
    (hUV : agrees l U V) : agrees l A B := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    rcases eq_or_ne k 0 with rfl | hpos
    · simpa only [coeff_zero_eq_constantCoeff] using h0
    have h1 := congrArg (coeff k) ha
    have h2 := congrArg (coeff k) hb
    rw [coeff_euler,coeff_mul] at h1 h2
    have he : (∑ i ∈ antidiagonal k, coeff i.1 U * coeff i.2 A) =
        ∑ i ∈ antidiagonal k, coeff i.1 V * coeff i.2 B := by
      apply sum_congr rfl
      intro i hi
      have hh := mem_antidiagonal.mp hi
      rw [← hUV i.1 (by omega)]
      by_cases hz : i.1 = 0
      · simp [hz, coeff_zero_eq_constantCoeff, hu]
      · rw [ih i.2 (by omega) (by omega)]
    exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hpos) (h1.trans (he.trans h2.symm))

theorem lambert_dilate (p : ℕ) (hp : 0 < p) (f : ℕ → ℕ → ℚ) :
    (lambert f).subst (X^p : Series) =
      lambert (fun a b => if p ∣ b then f a (b/p) else 0) := by
  ext k
  rw [coeff_subst_X_pow hp.ne']
  simp only [lambert, coeff_mk, Algebra.algebraMap_self_apply, ← sum_filter]
  by_cases hpk : p ∣ k
  · obtain ⟨w, rfl⟩ := hpk
    simp only [dvd_mul_right, if_true, Nat.mul_div_cancel_left _ hp]
    apply sum_nbij' (fun i => (i.1,p*i.2)) (fun i => (i.1,i.2/p))
    · intro i hi
      obtain ⟨h, hw⟩ := Nat.mem_divisorsAntidiagonal.mp hi
      exact mem_filter.mpr ⟨Nat.mem_divisorsAntidiagonal.mpr ⟨by dsimp; rw [← h]; ring,
        Nat.mul_ne_zero hp.ne' hw⟩, dvd_mul_right ..⟩
    · intro i hi
      obtain ⟨h,hd⟩ := mem_filter.mp hi
      obtain ⟨he,hn⟩ := Nat.mem_divisorsAntidiagonal.mp h
      obtain ⟨v, hv⟩ := hd
      rw [hv] at he ⊢
      rw [Nat.mul_div_cancel_left _ hp]
      refine Nat.mem_divisorsAntidiagonal.mpr ⟨?_, by aesop⟩
      apply Nat.eq_of_mul_eq_mul_left hp
      simpa [mul_left_comm] using he
    · intro i _
      simp [hp]
    · intro i hi
      exact Prod.ext rfl (Nat.mul_div_cancel' (mem_filter.mp hi).2)
    · intro i _
      simp [hp]
  · rw [if_neg hpk, sum_eq_zero]
    intro i hi
    obtain ⟨ha,hb⟩ := mem_filter.mp hi
    exact (hpk ((Nat.mem_divisorsAntidiagonal.mp ha).1 ▸ dvd_mul_of_dvd_right hb i.1)).elim


def logSeries : Series := lambert (fun a b => (a:ℚ)^4 / b)

theorem euler_logSeries : euler logSeries = lambert (fun a _ => (a:ℚ)^5) := by
  rw [logSeries,euler_lambert]
  ext k
  simp only [lambert, coeff_mk]
  apply sum_congr rfl
  intro i hi
  have hh := Nat.mem_divisorsAntidiagonal.mp hi
  have hb : (i.2:ℚ) ≠ 0 := by exact_mod_cast (fun h => hh.2 (by simp [← hh.1,h]))
  field_simp

def baseGeom (a : ℕ) : Series := (mk (1 : ℕ → ℚ)).subst (X^a : Series)

theorem geom_cancel {a : ℕ} (ha : 0 < a) : baseGeom a * (1-X^a) = 1 := by
  let h := HasSubst.X_pow (R := ℚ) ha.ne'
  have hg := congrArg (substAlgHom (R := ℚ) (S := ℚ) h)
    (mk_one_mul_one_sub_eq_one (S := ℚ))
  simpa only [map_mul, map_sub, map_one, coe_substAlgHom, subst_X h, baseGeom] using hg

theorem geom_coeff {a : ℕ} (ha : 0 < a) (k : ℕ) :
    coeff k (baseGeom a) = if a ∣ k then 1 else 0 := by
  simp [baseGeom,coeff_subst_X_pow ha.ne',coeff_mk]

theorem euler_monomial (a : ℕ) : euler (X^a) = C (a:ℚ) * X^a := by
  ext k
  rw [coeff_euler,coeff_C_mul,coeff_X_pow]
  split_ifs with h
  · simp [h]
  · simp

theorem euler_negfactor (a : ℕ) : euler (1-X^a) = -(C (a:ℚ) * X^a) := by
  rw [← euler_monomial]
  simp [euler,mul_neg]

theorem geom_shift {a : ℕ} (ha : 0 < a) :
    baseGeom a * X^a = baseGeom a - 1 := by
  linear_combination -geom_cancel ha

theorem euler_geom {a : ℕ} (ha : 0 < a) :
    euler (baseGeom a) = C (a:ℚ) * (baseGeom a-1) * baseGeom a := by
  have h := congrArg euler (geom_cancel ha)
  rw [euler_mul,euler_negfactor] at h
  have hz : euler (1 : Series) = 0 := by simp [euler]
  rw [hz] at h
  have h' : euler (baseGeom a) * (1-X^a) = C (a:ℚ)*baseGeom a*X^a := by
    linear_combination h
  calc euler (baseGeom a) = euler (baseGeom a) * (1-X^a) * baseGeom a := by
         rw [mul_assoc, mul_comm (1-X^a), geom_cancel ha, mul_one]
       _ = _ := by rw [h', mul_assoc (C (a:ℚ)), geom_shift ha]

def signedBase (m : ℤ) (a : ℕ) : Series := if 0 ≤ m then baseGeom a else 1-X^a

def factorProd (m : ℤ) (n : ℕ) (s : Finset ℕ) : Series :=
  ∏ a ∈ s, (signedBase m a)^(m.natAbs*n*a^4)

def logarithmic (a : ℕ) : Series := C ((a:ℚ)^5) * (baseGeom a-1)

theorem euler_pow_ode {S W : Series} (h : euler S = W*S) (e : ℕ) :
    euler (S^e) = C (e:ℚ) * W * S^e := by
  induction e with
  | zero => simp [euler]
  | succ e ih =>
    rw [pow_succ,euler_mul,ih,h,Nat.cast_succ,map_add,map_one]
    ring

theorem euler_single (m : ℤ) (n a : ℕ) (ha : 0 < a) :
    euler ((signedBase m a)^(m.natAbs*n*a^4)) =
      C ((m:ℚ)*n) * logarithmic a * (signedBase m a)^(m.natAbs*n*a^4) := by
  let A := C (a:ℚ) * (baseGeom a-1)
  have hsign : euler (signedBase m a) =
      (if 0 ≤ m then A else -A) * signedBase m a := by
    by_cases hm : 0 ≤ m
    · simpa [A,signedBase,hm] using euler_geom ha
    · simp only [signedBase,if_neg hm,euler_negfactor,A]
      linear_combination (C (a:ℚ)) * (geom_cancel ha)
  rw [euler_pow_ode hsign]
  unfold logarithmic
  push_cast
  by_cases hm : 0 ≤ m
  · have hma : (m.natAbs:ℚ) = m := by cases m <;> simp_all
    simp only [if_pos hm,A,hma,map_mul,map_pow]
    ring
  · have hma : (m.natAbs:ℚ) = -m := by cases m <;> simp_all
    simp only [if_neg hm,A,hma,map_mul,map_pow,map_neg]
    ring

theorem euler_product (m : ℤ) (n : ℕ) (s : Finset ℕ) (hs : ∀ a ∈ s, 0<a) :
    euler (factorProd m n s) = (C ((m:ℚ)*n) * ∑ a ∈ s, logarithmic a) * factorProd m n s := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [factorProd,euler]
  | @insert a s ha ih =>
    simp only [factorProd, prod_insert ha, sum_insert ha]
    rw [euler_mul,euler_single m n a (hs a (mem_insert_self ..))]
    change _ + _ * euler (factorProd m n s) = _
    rw [ih (fun i hi => hs i (mem_insert_of_mem hi))]
    unfold factorProd
    ring

theorem logarithmic_agrees (l : ℕ) :
    agrees l (∑ a ∈ Icc 1 l, logarithmic a) (euler logSeries) := by
  intro k hk
  rw [euler_logSeries,map_sum,lambert,coeff_mk,Nat.sum_divisorsAntidiagonal (fun (i _ : ℕ) => (i:ℚ)^5)]
  by_cases h0 : k = 0
  · subst k
    simp only [Nat.divisors_zero, sum_empty]
    apply sum_eq_zero
    intro a ha
    rw [logarithmic, coeff_C_mul,map_sub,geom_coeff (mem_Icc.mp ha).1,coeff_one]
    simp
  · have sub : k.divisors ⊆ Icc 1 l := by
      intro a ha
      exact mem_Icc.mpr ⟨Nat.pos_of_mem_divisors ha, (Nat.le_of_dvd (Nat.pos_of_ne_zero h0) (Nat.dvd_of_mem_divisors ha)).trans hk⟩
    symm
    apply sum_subset_zero_on_sdiff sub
    · intro a ha
      have hna : ¬a ∣ k := fun h => (mem_sdiff.mp ha).2 (Nat.mem_divisors.mpr ⟨h,h0⟩)
      rw [logarithmic,coeff_C_mul,map_sub,geom_coeff (mem_Icc.mp (mem_sdiff.mp ha).1).1, coeff_one]
      simp [h0,hna]
    · intro a ha
      rw [logarithmic,coeff_C_mul,map_sub,geom_coeff (Nat.pos_of_mem_divisors ha),coeff_one]
      simp [h0,Nat.dvd_of_mem_divisors ha]


def embedPoly : Polynomial ℤ →+* Series :=
  (PowerSeries.map (Int.castRingHom ℚ)).comp Polynomial.coeToPowerSeries.ringHom

theorem embed_X : embedPoly Polynomial.X = X := by simp [embedPoly]

theorem embed_coeff (P : Polynomial ℤ) (k : ℕ) : coeff k (embedPoly P) = (P.coeff k : ℚ) := by
  simp [embedPoly,Polynomial.coeff_coe]

theorem geo_agrees (l a : ℕ) (ha : 0 < a) :
    agrees l (∑ j ∈ range (l+1), (X : Series)^(a*j)) (baseGeom a) := by
  let S : Series := ∑ j ∈ range (l+1), X^(a*j)
  have h1 : S * (1-X^a) = 1-X^(a*(l+1)) := by
    simpa only [S,pow_mul] using geom_sum_mul_neg ((X:Series)^a) (l+1)
  have h2 : agrees l (S*(1-X^a)) 1 := by
    intro k hk
    rw [h1,map_sub,coeff_X_pow,if_neg,sub_zero]
    have := Nat.le_mul_of_pos_left (l+1) ha
    omega
  have h := agrees_mul h2 (show agrees l (baseGeom a) (baseGeom a) from fun _ _ => rfl)
  simpa only [mul_assoc, mul_comm (1-X^a) (baseGeom a), geom_cancel ha, mul_one,one_mul,S] using h

theorem agrees_factor (m : ℤ) (l a : ℕ) (ha : 0<a) :
    agrees l (embedPoly (OMA.S_oeis_a023873.factorBase m l a)) (signedBase m a) := by
  by_cases hm : 0 ≤ m
  · simpa only [OMA.S_oeis_a023873.factorBase,signedBase,if_pos hm,map_sum,map_pow,embed_X] using
      geo_agrees l a ha
  · simp only [OMA.S_oeis_a023873.factorBase,signedBase,if_neg hm,map_sub,map_one,map_pow,embed_X]
    exact fun _ _ => rfl

theorem agrees_pow {l : ℕ} {A B : Series} (h : agrees l A B) (e : ℕ) :
    agrees l (A^e) (B^e) := by
  induction e with
  | zero => exact fun _ _ => rfl
  | succ e ih => simpa only [pow_succ] using agrees_mul ih h

def productPoly (m : ℤ) (n l : ℕ) (s : Finset ℕ) : Polynomial ℤ :=
  ∏ a ∈ s, (OMA.S_oeis_a023873.factorBase m l a)^(m.natAbs*n*a^4)

theorem agrees_product (m : ℤ) (n l : ℕ) (s : Finset ℕ) (hs : ∀ a ∈ s, 0<a) :
    agrees l (embedPoly (productPoly m n l s)) (factorProd m n s) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [productPoly,factorProd,prod_empty,map_one]; exact fun _ _ => rfl
  | @insert a s ha ih =>
    simp only [productPoly,factorProd,prod_insert ha,map_mul,map_pow]
    exact agrees_mul (agrees_pow (agrees_factor m l a (hs a (mem_insert_self ..))) _)
      (ih (fun i hi => hs i (mem_insert_of_mem hi)))

theorem geom_constant {a : ℕ} (ha : 0<a) : constantCoeff (baseGeom a) = 1 := by
  simpa only [coeff_zero_eq_constantCoeff, dvd_zero, if_true] using geom_coeff ha 0

theorem prod_constant (m : ℤ) (n : ℕ) (s : Finset ℕ) (hs : ∀ a ∈ s, 0<a) :
    constantCoeff (factorProd m n s) = 1 := by
  rw [factorProd,map_prod]
  apply prod_eq_one
  intro a ha
  have h := hs a ha
  simp [signedBase,apply_ite,geom_constant h,zero_pow h.ne']

theorem exp_poly (m : ℤ) (n l k : ℕ) (hk : k ≤ l) :
    coeff k (scaledExp ((m:ℚ)*n) logSeries) =
      ((productPoly m n l (Icc 1 l)).coeff k : ℚ) := by
  let t := (m:ℚ)*n
  let s := Icc 1 l
  have hs (a) (ha : a ∈ s) : 0<a := (mem_Icc.mp ha).1
  have hf : constantCoeff logSeries = 0 := lambert_zero _
  have he := euler_exp t (.of_constantCoeff_zero' hf)
  have hlog : constantCoeff (C t * euler logSeries) = 0 := by simp [euler]
  have hcon : agrees l (C t * euler logSeries) (C t * ∑ a ∈ s, logarithmic a) := by
    intro i hi
    rw [coeff_C_mul,coeff_C_mul,(logarithmic_agrees l i hi).symm]
  have h := ode_unique he (euler_product m n s hs)
    ((exp_constant t hf).trans (prod_constant m n s hs).symm) hlog hcon k hk
  exact h.trans (((agrees_product m n l s hs k hk).symm).trans (embed_coeff _ k))

theorem exp_u (m : ℤ) (n : ℕ) : coeff n (scaledExp ((m:ℚ)*n) logSeries) =
    (OMA.S_oeis_a023873.u m n : ℚ) := exp_poly m n n n le_rfl

theorem exp_bounded (m : ℤ) (n : ℕ) : bounded p 0 (scaledExp ((m:ℚ)*n) logSeries) := by
  intro k
  rw [exp_poly m n k k le_rfl]
  exact good_int.mpr (by simp)

theorem euler_dilate (S : Series) {p : ℕ} (hp : 0<p) :
    euler (S.subst (X^p : Series)) = C (p:ℚ)*(euler S).subst (X^p : Series) := by
  ext k
  simp only [coeff_euler,coeff_C_mul,coeff_subst_X_pow hp.ne', Algebra.algebraMap_self_apply]
  by_cases h : p ∣ k
  · obtain ⟨w,rfl⟩ := h
    simp [Nat.mul_div_cancel_left _ hp]
    ring
  · simp [h]

theorem dilate_v {p : ℕ} (hp : 0<p) :
    (euler logSeries).subst (X^p : Series) = lambert (vWeight p) := by
  rw [euler_logSeries, lambert_dilate p hp]
  rfl

theorem euler_h_split (p : ℕ) :
    euler logSeries = euler (lambert (hWeight p)) + lambert (vWeight p) := by
  rw [euler_logSeries,euler_lambert]
  ext k
  simp only [lambert,map_add,coeff_mk,← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  by_cases hb : p ∣ i.2
  · simp [hWeight,vWeight,hb]
  · have hb0 : (i.2:ℚ) ≠ 0 := by exact_mod_cast (fun h : i.2=0 => hb (h ▸ dvd_zero p))
    simp only [hWeight,vWeight,if_neg hb,add_zero]
    field_simp

theorem dilated_ode (m : ℤ) (M : ℕ) {p : ℕ} (hp : 0 < p) :
    euler ((scaledExp ((m:ℚ)*M) logSeries).subst (X^p : Series)) =
      C ((m:ℚ)*(M*p)) * lambert (vWeight p) *
        (scaledExp ((m:ℚ)*M) logSeries).subst (X^p : Series) := by
  have hs := HasSubst.X_pow (R := ℚ) hp.ne'
  have hf : constantCoeff logSeries = 0 := lambert_zero _
  rw [euler_dilate _ hp,euler_exp _ (.of_constantCoeff_zero' hf),subst_mul hs,
    subst_mul hs,subst_C,dilate_v hp]
  change C (p:ℚ) * (C ((m:ℚ)*M) * _ * _) = _
  simp only [map_mul]
  ring

theorem exp_split (m : ℤ) (M : ℕ) {p : ℕ} (hp : 0<p) :
    scaledExp ((m:ℚ)*(M*p)) logSeries =
      (scaledExp ((m:ℚ)*M) logSeries).subst (X^p : Series) *
        scaledExp ((m:ℚ)*(M*p)) (lambert (hWeight p)) := by
  let B := (scaledExp ((m:ℚ)*M) logSeries).subst (X^p : Series)
  let t := (m:ℚ)*((M:ℚ)*p)
  let H := lambert (hWeight p)
  have hH : constantCoeff H = 0 := lambert_zero _
  have hF : constantCoeff logSeries = 0 := lambert_zero _
  have hB : euler B = C t * lambert (vWeight p) * B := dilated_ode m M hp
  have hbc : constantCoeff B = 1 := by simp [B,constantCoeff_subst_X_pow hp.ne',exp_constant _ hF]
  have he : euler (B*scaledExp t H) = C t * euler logSeries * (B*scaledExp t H) := by
    rw [euler_mul,hB,euler_exp _ (.of_constantCoeff_zero' hH),euler_h_split p]
    change _ = C t * (euler H + _) * _
    ring
  ext k
  apply ode_unique (euler_exp t (.of_constantCoeff_zero' hF)) he _ _ (fun _ _ => rfl) k le_rfl
  · rw [exp_constant t hF,map_mul,hbc,exp_constant t hH,one_mul]
  · simp [euler]


theorem level_congruence {M p r : ℕ} [Fact p.Prime] (hp7 : 7 ≤ p) (hr : 0<r)
    (hN : p^r ∣ M*p) (m : ℤ)
    (hprim : ∃ K : Series, bounded p 0 K ∧
      euler K = C (1/2:ℚ)*(lambert (hWeight p))^2 -
        lambert (vWeight p)*lambert (gWeight p)) :
    Int.ModEq ((p:ℤ)^(3*r))
      (OMA.S_oeis_a023873.u m (M*p)) (OMA.S_oeis_a023873.u m M) := by
  obtain ⟨K,hK,heK⟩ := hprim
  have hp : 0<p := by omega
  let N := M*p
  let t := (m:ℚ)*(N:ℚ)
  let B := (scaledExp ((m:ℚ)*M) logSeries).subst (X^p : Series)
  have hn : good p r (N:ℚ) := by
    convert (good_int (p := p) (z := (N:ℤ)) (d := r)).mpr (by exact_mod_cast hN) using 1; norm_cast
  have ht : good p r t := by
    have hm : good p 0 (m:ℚ) := good_int.mpr (by simp)
    simpa only [zero_add,t] using good_mul hm hn
  have hb : bounded p 0 B := by
    intro k
    simp only [B,coeff_subst_X_pow hp.ne', Algebra.algebraMap_self_apply]
    split_ifs
    · exact exp_bounded m M _
    · simp [good]
  have hd : euler B = C t * lambert (vWeight p) * B := by
    simpa [t,N] using dilated_ode m M hp
  have h := coefficient_reduction (n := N) (t := t) hp7 hr
    (.of_constantCoeff_zero' (lambert_zero _)) hb v_bounded h_bounded j_bounded hK
    hn ht hd (euler_g p) (euler_j p) heK
  have he : B * (expSeries t).subst (lambert (hWeight p)) = scaledExp t logSeries := by
    simpa [B,t,N,scaledExp] using (exp_split m M hp).symm
  have hlow : coeff N B = (OMA.S_oeis_a023873.u m M:ℚ) := by
    simp only [B,N,coeff_subst_X_pow hp.ne',dvd_mul_left,if_true,
      Nat.mul_div_cancel _ hp,Algebra.algebraMap_self_apply,exp_u]
  rw [he,hlow] at h
  change good p (3*r) (coeff N (scaledExp ((m:ℚ)*N) logSeries) - _) at h
  rw [exp_u] at h
  rw [Int.modEq_iff_dvd, dvd_sub_comm]
  apply good_int.mp
  simpa only [Int.cast_sub] using h

end
end A023873

namespace A023873

structure LatticePoint (k : ℕ) where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  ha : 0 < a
  hb : 0 < b
  hc : 0 < c
  hd : 0 < d
  degree : a * b + c * d = k

namespace LatticePoint

variable {k : ℕ}

theorem extCoords {x y : LatticePoint k} (ha : x.a = y.a) (hb : x.b = y.b)
    (hc : x.c = y.c) (hd : x.d = y.d) : x = y := by
  cases x; cases y; simp_all

noncomputable instance : Fintype (LatticePoint k) := by
  classical
  let bound (x : LatticePoint k) :
      x.a < k+1 ∧ x.b < k+1 ∧ x.c < k+1 ∧ x.d < k+1 := by
    have := x.degree
    have := Nat.le_mul_of_pos_right x.a x.hb
    have := Nat.le_mul_of_pos_left x.b x.ha
    have := Nat.le_mul_of_pos_right x.c x.hd
    have := Nat.le_mul_of_pos_left x.d x.hc
    omega
  let f (x : LatticePoint k) : Fin (k+1) × Fin (k+1) × Fin (k+1) × Fin (k+1) :=
    (⟨x.a,(bound x).1⟩, ⟨x.b,(bound x).2.1⟩,
     ⟨x.c,(bound x).2.2.1⟩, ⟨x.d,(bound x).2.2.2⟩)
  exact Fintype.ofInjective f (by
    intro x y h
    exact extCoords (congrArg (fun t => t.1.val) h)
      (congrArg (fun t => t.2.1.val) h) (congrArg (fun t => t.2.2.1.val) h)
      (congrArg (fun t => t.2.2.2.val) h))

def rightStep (x : LatticePoint k) (h : x.d < x.b) : LatticePoint k :=
  ⟨x.a,x.b-x.d,x.c+x.a,x.d,x.ha,Nat.sub_pos_of_lt h,by have := x.hc; omega,x.hd,by
    have e := x.degree
    have t := Nat.sub_add_cancel h.le
    nlinarith only [e, congrArg (x.a * ·) t]⟩

def leftStep (x : LatticePoint k) (h : x.b < x.d) : LatticePoint k :=
  ⟨x.a+x.c,x.b,x.c,x.d-x.b,by have := x.ha; omega,x.hb,x.hc,Nat.sub_pos_of_lt h,by
    have e := x.degree
    have t := Nat.sub_add_cancel h.le
    nlinarith only [e, congrArg (x.c * ·) t]⟩

def transposePoint (x : LatticePoint k) : LatticePoint k :=
  ⟨x.b,x.a,x.d,x.c,x.hb,x.ha,x.hd,x.hc,by simpa [Nat.mul_comm] using x.degree⟩

def forward (x : LatticePoint k) : LatticePoint k :=
  if h : x.d < x.b then x.rightStep h else
  if h : x.b < x.d then x.leftStep h else x.transposePoint

def backward (x : LatticePoint k) : LatticePoint k :=
  (forward x.transposePoint).transposePoint

private theorem back_fwd (x : LatticePoint k) : backward (forward x) = x := by
  have ha := x.ha
  have hb := x.hb
  have hc := x.hc
  have hd := x.hd
  by_cases r : x.d < x.b
  · simp [forward,backward,r,rightStep,transposePoint,leftStep,
      show ¬x.c+x.a < x.a by omega, show x.a < x.c+x.a by omega]
    apply extCoords <;> dsimp; omega
  · by_cases l : x.b < x.d
    · simp [forward,backward,r,l,rightStep,transposePoint,leftStep,
        show x.c < x.a+x.c by omega]
      apply extCoords <;> dsimp; omega
    · have e : x.b = x.d := by omega
      simp [forward,backward,transposePoint,e]
      apply extCoords <;> dsimp; omega

def stepEquiv (k : ℕ) : LatticePoint k ≃ LatticePoint k where
  toFun := forward
  invFun := backward
  left_inv := back_fwd
  right_inv := by
    intro x
    have h := congrArg transposePoint (back_fwd x.transposePoint)
    exact h

variable {p q : ℕ}

def visible (p : ℕ) (x : LatticePoint k) : Prop := ¬ (p ∣ x.b ∧ p ∣ x.d)

def aligned (z : ZMod q) (x : LatticePoint k) : Prop :=
  (x.a : ZMod q) = z*x.d ∧ (x.c : ZMod q) = -(z*x.b)

def valid (p : ℕ) (z : ZMod q) (x : LatticePoint k) := visible p x ∧ aligned z x

private theorem right_valid (x : LatticePoint k) (h : x.d < x.b) (z : ZMod q) :
    valid p z (x.rightStep h) ↔ valid p z x := by
  have he := Nat.sub_add_cancel h.le
  simp only [valid,visible,aligned,rightStep,Nat.cast_sub h.le,Nat.cast_add]
  constructor
  · rintro ⟨v,ha,hc⟩
    refine ⟨fun ⟨b,d⟩ => v ⟨Nat.dvd_sub b d,d⟩,ha,?_⟩
    linear_combination hc - ha
  · rintro ⟨v,ha,hc⟩
    refine ⟨fun ⟨b,d⟩ => v ⟨he ▸ dvd_add b d,d⟩,ha,?_⟩
    linear_combination hc + ha

private theorem left_valid (x : LatticePoint k) (h : x.b < x.d) (z : ZMod q) :
    valid p z (x.leftStep h) ↔ valid p z x := by
  have he := Nat.sub_add_cancel h.le
  simp only [valid,visible,aligned,leftStep,Nat.cast_sub h.le,Nat.cast_add]
  constructor
  · rintro ⟨v,ha,hc⟩
    refine ⟨fun ⟨b,d⟩ => v ⟨b,Nat.dvd_sub d b⟩,?_,hc⟩
    linear_combination ha - hc
  · rintro ⟨v,ha,hc⟩
    refine ⟨fun ⟨b,d⟩ => v ⟨b,he ▸ dvd_add d b⟩,?_,hc⟩
    linear_combination ha + hc

noncomputable def height (p : ℕ) (z : ZMod q) (x : LatticePoint k) : ZMod q := by
  classical
  exact if valid p z x then z^8*x.b^2*x.d^2*((x.b : ZMod q)+x.d)^2 else 0

noncomputable def monomial (p : ℕ) (z : ZMod q) (x : LatticePoint k) : ZMod q := by
  classical
  exact if valid p z x then z^8*x.b^3*x.d^3 else 0

theorem height_diff (p : ℕ) (z : ZMod q) (x : LatticePoint k) :
    height p z x - height p z (forward x) = 4 * monomial p z x := by
  classical
  by_cases r : x.d < x.b
  · rw [forward,dif_pos r]
    simp only [height,monomial,right_valid x r z]
    split_ifs <;> simp [rightStep,Nat.cast_sub r.le]; ring
  · rw [forward,dif_neg r]
    by_cases l : x.b < x.d
    · rw [dif_pos l]
      simp only [height,monomial,left_valid x l z]
      split_ifs <;> simp [leftStep,Nat.cast_sub l.le]; ring
    · rw [dif_neg l]
      have e : x.b = x.d := by omega
      have hzero : height p z x.transposePoint = 0 := by
        unfold height
        split_ifs with h
        · obtain ⟨_,u,v⟩ := h
          change (x.b : ZMod q) = z*x.c at u
          change (x.d : ZMod q) = -(z*x.a) at v
          have hsum : z*((x.a : ZMod q)+x.c) = 0 := by
            rw [e] at u
            linear_combination -u + v
          change z^8*(x.a : ZMod q)^2*x.c^2*((x.a : ZMod q)+x.c)^2 = 0
          calc
            _ = (z*((x.a : ZMod q)+x.c))^2 * z^6*x.a^2*x.c^2 := by ring
            _ = _ := by simp [hsum]
        · rfl
      rw [hzero,sub_zero]
      simp only [height,monomial]
      split_ifs <;> simp [e]; ring

theorem sum_monomial_four (p : ℕ) (z : ZMod q) (k : ℕ) :
    4 * ∑ x : LatticePoint k, monomial p z x = 0 := by
  rw [Finset.mul_sum]
  simp_rw [← height_diff,Finset.sum_sub_distrib]
  exact sub_eq_zero.mpr ((stepEquiv k).sum_comp (height p z)).symm

variable {s : ℕ}

theorem unique_alignment (hp : p.Prime) (hs : 0 < s) (hk : p^s ∣ k)
    (x : LatticePoint k) (v : visible p x) :
    ∃! z : ZMod (p^s), aligned z x := by
  have hzero : (k : ZMod (p^s)) = 0 := by
    obtain ⟨t,ht⟩ := hk
    rw [ht,Nat.cast_mul,ZMod.natCast_self,zero_mul]
  have e : (x.a : ZMod (p^s))*x.b + x.c*x.d = 0 := by
    rw [← Nat.cast_mul,← Nat.cast_mul,← Nat.cast_add,x.degree,hzero]
  by_cases hb : p ∣ x.b
  · have hd : ¬ p ∣ x.d := fun h => v ⟨hb,h⟩
    have u := ZMod.mul_inv_of_unit _ ((ZMod.isUnit_natCast_iff_not_dvd_pow hp hs).2 hd)
    refine ⟨x.a*(x.d : ZMod (p^s))⁻¹, ⟨?_,?_⟩,?_⟩
    · linear_combination -(x.a : ZMod (p^s)) * u
    · linear_combination (x.d : ZMod (p^s))⁻¹ * e - (x.c : ZMod (p^s))*u
    · intro z hz
      linear_combination -(x.d : ZMod (p^s))⁻¹ * hz.1 - z*u
  · have u := ZMod.mul_inv_of_unit _ ((ZMod.isUnit_natCast_iff_not_dvd_pow hp hs).2 hb)
    refine ⟨-(x.c : ZMod (p^s))*(x.b : ZMod (p^s))⁻¹, ⟨?_,?_⟩,?_⟩
    · linear_combination (x.b : ZMod (p^s))⁻¹ * e - (x.a : ZMod (p^s))*u
    · linear_combination -(x.c : ZMod (p^s)) * u
    · intro z hz
      linear_combination (x.b : ZMod (p^s))⁻¹ * hz.2 - z*u

noncomputable def rawWeight (p s : ℕ) (x : LatticePoint k) : ZMod (p^s) :=
  if p ∣ x.b then
    if p ∣ x.d then 0 else
      -(x.a : ZMod (p^s))^5*x.c^3*((x.d : ZMod (p^s))⁻¹)^2
  else if p ∣ x.d then
    -(x.c : ZMod (p^s))^5*x.a^3*((x.b : ZMod (p^s))⁻¹)^2
  else (x.a : ZMod (p^s))^4*x.c^4*(x.b : ZMod (p^s))⁻¹*(x.d : ZMod (p^s))⁻¹

theorem weight_at_alignment (hp : p.Prime) (hs : 0 < s) (x : LatticePoint k)
    (z : ZMod (p^s)) (hv : valid p z x) : rawWeight p s x = monomial p z x := by
  classical
  rw [monomial,if_pos hv]
  obtain ⟨v,ha,hc⟩ := hv
  unfold rawWeight
  by_cases b : p ∣ x.b
  · have d : ¬ p ∣ x.d := fun h => v ⟨b,h⟩
    rw [if_pos b,if_neg d,ha,hc]
    have u := ZMod.mul_inv_of_unit _ ((ZMod.isUnit_natCast_iff_not_dvd_pow hp hs).2 d)
    calc
      _ = z^8*x.b^3*x.d^3*((x.d : ZMod (p^s))*(x.d : ZMod (p^s))⁻¹)^2 := by ring
      _ = _ := by rw [u]; ring
  · rw [if_neg b]
    have u := ZMod.mul_inv_of_unit _ ((ZMod.isUnit_natCast_iff_not_dvd_pow hp hs).2 b)
    by_cases d : p ∣ x.d
    · rw [if_pos d,ha,hc]
      calc
        _ = z^8*x.b^3*x.d^3*((x.b : ZMod (p^s))*(x.b : ZMod (p^s))⁻¹)^2 := by ring
        _ = _ := by rw [u]; ring
    · rw [if_neg d,ha,hc]
      have w := ZMod.mul_inv_of_unit _ ((ZMod.isUnit_natCast_iff_not_dvd_pow hp hs).2 d)
      calc
        _ = z^8*x.b^3*x.d^3*((x.b : ZMod (p^s))*(x.b : ZMod (p^s))⁻¹)*
          ((x.d : ZMod (p^s))*(x.d : ZMod (p^s))⁻¹) := by ring
        _ = _ := by rw [u,w]; ring

theorem sum_rawWeight (hp : p.Prime) (h7 : 7 ≤ p) (hs : 0 < s) (hk : p^s ∣ k) :
    ∑ x : LatticePoint k, rawWeight p s x = 0 := by
  classical
  have : NeZero (p^s) := ⟨pow_ne_zero s hp.ne_zero⟩
  have onePoint (x : LatticePoint k) :
      rawWeight p s x = ∑ z : ZMod (p^s), monomial p z x := by
    by_cases h : visible p x
    · obtain ⟨z,hz,hu⟩ := unique_alignment hp hs hk x h
      rw [Finset.sum_eq_single z]
      · exact weight_at_alignment hp hs x z ⟨h,hz⟩
      · intro y _ hy
        exact if_neg (fun hv : valid p y x => hy (hu y hv.2))
      · simp
    · have hh : p ∣ x.b ∧ p ∣ x.d := by simpa [visible] using h
      simp [rawWeight,hh.1,hh.2,monomial,valid,h]
  simp_rw [onePoint]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro z _
  have hu := (ZMod.isUnit_natCast_iff_not_dvd_pow (a:=4) hp hs).2
    (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  have e := sum_monomial_four p z k
  exact hu.mul_left_cancel (by simpa using e)

end LatticePoint
end A023873

namespace A023873
namespace QuadBridge

open Finset PowerSeries
noncomputable section

abbrev Index (k : ℕ) :=
  (i : (antidiagonal k : Finset (ℕ × ℕ))) ×
    (i.val.1.divisorsAntidiagonal ×ˢ i.val.2.divisorsAntidiagonal : Finset _)

private theorem coords {a b n : ℕ} (h : (a,b) ∈ n.divisorsAntidiagonal) :
    0 < a ∧ 0 < b ∧ a*b=n := by
  obtain ⟨e,hn⟩ := Nat.mem_divisorsAntidiagonal.mp h
  change a*b=n at e
  have hne : a*b ≠ 0 := by rwa [e]
  exact ⟨Nat.pos_of_ne_zero (left_ne_zero_of_mul hne),
    Nat.pos_of_ne_zero (right_ne_zero_of_mul hne),e⟩

def unpack {k : ℕ} (i : Index k) : LatticePoint k := by
  have l := coords (Finset.mem_product.mp i.2.property).1
  have r := coords (Finset.mem_product.mp i.2.property).2
  exact ⟨i.2.val.1.1,i.2.val.1.2,i.2.val.2.1,i.2.val.2.2,l.1,l.2.1,r.1,r.2.1,by
    rw [l.2.2,r.2.2]
    have add {a b : ℕ} (h : (a,b) ∈ antidiagonal k) : a+b=k := by simpa using h
    exact add i.1.property⟩

def pack {k : ℕ} (x : LatticePoint k) : Index k :=
  ⟨⟨(x.a*x.b,x.c*x.d),by simpa using x.degree⟩,
    ⟨((x.a,x.b),(x.c,x.d)),Finset.mem_product.mpr ⟨Nat.mem_divisorsAntidiagonal.mpr
    ⟨rfl,Nat.mul_ne_zero x.ha.ne' x.hb.ne'⟩,Nat.mem_divisorsAntidiagonal.mpr
    ⟨rfl,Nat.mul_ne_zero x.hc.ne' x.hd.ne'⟩⟩⟩⟩

def factorsEquiv (k : ℕ) : Index k ≃ LatticePoint k where
  toFun := unpack
  invFun := pack
  right_inv _ := rfl
  left_inv := by
    rintro ⟨⟨⟨i,j⟩,hi⟩,⟨⟨⟨a,b⟩,⟨c,d⟩⟩,h⟩⟩
    obtain ⟨h₁,h₂⟩ := Finset.mem_product.mp h
    obtain ⟨_,_,rfl⟩ := coords h₁
    obtain ⟨_,_,rfl⟩ := coords h₂
    rfl

theorem coeff_pair (f g : ℕ → ℕ → ℚ) (k : ℕ) :
    coeff k (lambert f * lambert g) = ∑ x : LatticePoint k, f x.a x.b * g x.c x.d := by
  rw [← (factorsEquiv k).sum_comp (fun x => f x.a x.b*g x.c x.d)]
  rw [coeff_mul,Fintype.sum_sigma]
  simp only [lambert,coeff_mk]
  change _ = ∑ i : (antidiagonal k : Finset (ℕ × ℕ)), ∑ v :
    (i.val.1.divisorsAntidiagonal ×ˢ i.val.2.divisorsAntidiagonal : Finset _),
    f v.val.1.1 v.val.1.2 * g v.val.2.1 v.val.2.2
  have csum {α : Type} (S : Finset α) (g : α → ℚ) :
      (∑ x : S, g x.val) = ∑ x ∈ S, g x := Finset.sum_attach _ _
  rw [← csum (antidiagonal k : Finset (ℕ × ℕ))]
  apply Finset.sum_congr rfl
  intro i hi
  rw [csum _ (fun v : (ℕ × ℕ) × ℕ × ℕ => f v.1.1 v.1.2 * g v.2.1 v.2.2),
    Finset.sum_product,Finset.sum_mul]
  simp only [Finset.mul_sum]

variable (p : ℕ) {k : ℕ}

def numer (x : LatticePoint k) : ℤ :=
  if p ∣ x.b then
    if p ∣ x.d then 0 else -(x.a : ℤ)^5*x.c^3
  else if p ∣ x.d then -(x.c : ℤ)^5*x.a^3
  else (x.a : ℤ)^4*x.c^4

def denom (x : LatticePoint k) : ℕ :=
  if p ∣ x.b then
    if p ∣ x.d then 1 else x.d^2
  else if p ∣ x.d then x.b^2 else x.b*x.d

theorem denom_unit (hp : p.Prime) (x : LatticePoint k) : ¬p ∣ denom p x := by
  unfold denom
  split_ifs with b d d
  · exact hp.not_dvd_one
  · exact fun h => d (hp.dvd_of_dvd_pow h)
  · exact fun h => b (hp.dvd_of_dvd_pow h)
  · exact fun h => (hp.dvd_mul.mp h).elim b d

theorem num_eq (x : LatticePoint k) :
    hWeight p x.a x.b * hWeight p x.c x.d -
      vWeight p x.a x.b*gWeight p x.c x.d - gWeight p x.a x.b*vWeight p x.c x.d =
      (numer p x : ℚ) / (denom p x : ℚ) := by
  have hb : (x.b : ℚ) ≠ 0 := by exact_mod_cast x.hb.ne'
  have hd : (x.d : ℚ) ≠ 0 := by exact_mod_cast x.hd.ne'
  unfold numer denom hWeight vWeight gWeight
  split_ifs <;> push_cast <;> ring_nf

theorem num_mod (hp : p.Prime) {s : ℕ} (hs : 0 < s) (x : LatticePoint k) :
    (numer p x : ZMod (p^s)) = (denom p x : ZMod (p^s))*x.rawWeight p s := by
  unfold numer denom LatticePoint.rawWeight
  have unit (a : ℕ) (h : ¬ p ∣ a) := ZMod.mul_inv_of_unit _
    ((ZMod.isUnit_natCast_iff_not_dvd_pow hp hs).2 h)
  split_ifs with b d d
  · simp
  · push_cast
    linear_combination (norm := ring) ((x.a : ZMod (p^s))^5*x.c^3) *
      (((x.d : ZMod (p^s))*(x.d : ZMod (p^s))⁻¹)+1) * unit x.d d
  · push_cast
    linear_combination (norm := ring) ((x.c : ZMod (p^s))^5*x.a^3) *
      (((x.b : ZMod (p^s))*(x.b : ZMod (p^s))⁻¹)+1) * unit x.b b
  · push_cast
    linear_combination (norm := ring) -((x.a : ZMod (p^s))^4*x.c^4) *
      ((x.d : ZMod (p^s))*(x.d : ZMod (p^s))⁻¹*(unit x.b b) + (unit x.d d))

def form : Series := C (1/2 : ℚ) * (lambert (hWeight p))^2 - lambert (vWeight p)*lambert (gWeight p)

theorem coeff_double (k : ℕ) : 2*coeff k (form p) =
    ∑ x : LatticePoint k, (numer p x : ℚ) / (denom p x : ℚ) := by
  simp_rw [← num_eq]
  simp only [Finset.sum_sub_distrib,← coeff_pair,form,map_sub,coeff_C_mul,pow_two]
  rw [show lambert (gWeight p)*lambert (vWeight p) = lambert (vWeight p)*lambert (gWeight p) by ring]
  ring

end
end QuadBridge
end A023873


namespace A023873.QuadBridge

open Finset PowerSeries
noncomputable section

variable {p k : ℕ} [hp : Fact p.Prime]

theorem primitive_bound (h7 : 7 ≤ p) (hk : k ≠ 0) :
    padicNorm p (coeff k (form p) / (k:ℚ)) ≤ 1 := by
  classical
  let D : ℕ := ∏ x : LatticePoint k, denom p x
  have unitD : ¬p ∣ D := by
    have h (S : Finset (LatticePoint k)) : ¬p ∣ ∏ x ∈ S, denom p x := by
      induction S using Finset.induction_on with
      | empty => simpa using hp.out.not_dvd_one
      | @insert x S hx ih =>
        rw [Finset.prod_insert hx, hp.out.dvd_mul]
        exact not_or_intro (denom_unit p hp.out x) ih
    exact h _
  have divides (x : LatticePoint k) : denom p x ∣ D :=
    Finset.dvd_prod_of_mem _ (Finset.mem_univ x)
  let Z : ℤ := ∑ x : LatticePoint k, ((D / denom p x : ℕ) : ℤ)*numer p x
  have castD (x : LatticePoint k) {R : Type} [CommRing R] :
      ((D / denom p x : ℕ) : R) * (denom p x : R) = (D : R) := by
    rw [← Nat.cast_mul,Nat.div_mul_cancel (divides x)]
  have ratZ : (Z : ℚ) = (D : ℚ) * (2 * coeff k (form p)) := by
    rw [coeff_double,Finset.mul_sum]
    simp only [Z,Int.cast_sum,Int.cast_mul,Int.cast_natCast]
    apply Finset.sum_congr rfl
    intro x hx
    have hden : (denom p x : ℚ) ≠ 0 := by
      exact_mod_cast (fun hzero : denom p x = 0 => denom_unit p hp.out x (hzero ▸ dvd_zero p))
    rw [← castD x (R := ℚ)]
    field_simp
  let s := padicValNat p k
  have divZ : (p:ℤ)^s ∣ Z := by
    by_cases hs : s = 0
    · simp [hs]
    have hs' : 0 < s := Nat.pos_of_ne_zero hs
    have hpow : p^s ∣ k := (padicValNat_dvd_iff_le hk).mpr le_rfl
    have e : (Z : ZMod (p^s)) = 0 := by
      calc
        (Z : ZMod (p^s)) = ∑ x : LatticePoint k, ((D : ℕ) : ZMod (p^s))*x.rawWeight p s := by
          simp only [Z,Int.cast_sum,Int.cast_mul,Int.cast_natCast]
          apply Finset.sum_congr rfl
          intro x hx
          rw [num_mod p hp.out hs',← mul_assoc,castD]
        _ = _ := by rw [← Finset.mul_sum,LatticePoint.sum_rawWeight hp.out h7 hs' hpow,mul_zero]
    exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp e
  have hz := (padicNorm.dvd_iff_norm_le (p := p) (n := s) (z := Z)).mp divZ
  have nk : padicNorm p (k:ℚ) = (p:ℚ)^(-(s:ℤ)) := by
    rw [padicNorm.eq_zpow_of_nonzero (by exact_mod_cast hk),padicValRat.of_nat]
  have hD := (padicNorm.nat_eq_one_iff (p:=p) D).mpr unitD
  have ht := (padicNorm.nat_eq_one_iff (p:=p) 2).mpr
    (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  have he := congrArg (padicNorm p) ratZ
  simp only [padicNorm.mul,hD,one_mul,Nat.cast_ofNat] at he ht
  rw [ht,one_mul] at he
  have hp0 : (0:ℚ) < p := by exact_mod_cast hp.out.pos
  rw [padicNorm.div,nk,div_le_one (by positivity),← he]
  exact hz

theorem integral_primitive (p : ℕ) [Fact p.Prime] (h7 : 7 ≤ p) :
    ∃ K : Series, bounded p 0 K ∧
      euler K = C (1/2:ℚ)*(lambert (hWeight p))^2 - lambert (vWeight p)*lambert (gWeight p) := by
  let K : Series := mk fun k => coeff k (form p) / (k:ℚ)
  refine ⟨K,?_,?_⟩
  · intro k
    rw [good,pow_zero]
    simp only [K,coeff_mk]
    by_cases h : k = 0
    · simp [h]
    · exact primitive_bound h7 h
  · ext k
    change coeff k (euler K) = coeff k (form p)
    rw [coeff_euler]
    simp only [K,coeff_mk]
    by_cases h : k = 0
    · subst k
      have z (f : ℕ → ℕ → ℚ) : constantCoeff (lambert f) = 0 := by
        rw [← coeff_zero_eq_constantCoeff_apply]
        simp [lambert]
      simp [form,coeff_zero_eq_constantCoeff,z]
    · field_simp

end
end A023873.QuadBridge

theorem A023873.source_solution :
    ∀ (m : ℤ) (p n r : ℕ), p.Prime → 7 ≤ p → 0 < n → 0 < r →
      Int.ModEq ((p : ℤ) ^ (3 * r)) (OMA.S_oeis_a023873.u m (n * p ^ r))
        (OMA.S_oeis_a023873.u m (n * p ^ (r - 1))) := by
  intro m p n r hp hp7 _ hr
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hr)
  have hdiv : p^(s+1) ∣ (n*p^s)*p := by
    rw [pow_succ,mul_assoc]
    exact dvd_mul_left _ _
  simpa only [pow_succ,Nat.succ_sub_one,mul_assoc] using
    A023873.level_congruence (M := n*p^s) hp7 (Nat.succ_pos s) hdiv m
      (A023873.QuadBridge.integral_primitive p hp7)

open PowerSeries Finset
open A023873
open OMA.S_oeis_a283271
noncomputable section

lemma sigma_lambert : (PowerSeries.mk fun k => (sigma5 k : ℚ)) = euler logSeries := by
  rw [euler_logSeries]
  symm
  ext k
  simp only [lambert, coeff_mk, sigma5, Nat.cast_sum, Nat.cast_pow]
  exact Nat.sum_divisorsAntidiagonal (fun a _ => (a : ℚ)^5)

lemma exp_add (t u : ℚ) : scaledExp t logSeries * scaledExp u logSeries =
    scaledExp (t+u) logSeries := by
  have hf : constantCoeff logSeries = 0 := lambert_zero _
  have hl : constantCoeff (euler logSeries) = 0 := by simp [euler]
  have h1 : euler (scaledExp t logSeries * scaledExp u logSeries) =
      (C (t+u) * euler logSeries) * (scaledExp t logSeries * scaledExp u logSeries) := by
    rw [euler_mul, euler_exp t (.of_constantCoeff_zero' hf),
      euler_exp u (.of_constantCoeff_zero' hf)]
    simp only [map_add]
    ring
  have h2 := euler_exp (t+u) (.of_constantCoeff_zero' hf)
  ext n
  apply ode_unique h1 h2 _ _ (fun _ _ => rfl) n le_rfl
  · simp [exp_constant, hf]
  · simp [hl]

lemma exp_zero : scaledExp 0 logSeries = 1 := by
  have hf : constantCoeff logSeries = 0 := lambert_zero _
  have he : euler (scaledExp 0 logSeries) = (0 : Series) * scaledExp 0 logSeries := by
    simpa using euler_exp 0 (.of_constantCoeff_zero' hf)
  have h1 : euler (1 : Series) = (0 : Series) * 1 := by simp [euler]
  ext n
  apply ode_unique he h1 _ _ (fun _ _ => rfl) n le_rfl
  · simp [exp_constant, hf]
  · simp

lemma identify (A : Series) (hc : constantCoeff A = 1)
    (hd : X * derivative ℚ A = A * (PowerSeries.mk fun k => -(sigma5 k : ℚ))) :
    A = scaledExp (-1) logSeries := by
  have hf : constantCoeff logSeries = 0 := lambert_zero _
  have ha : euler A = (-euler logSeries) * A := by
    rw [← sigma_lambert]
    change X * derivative ℚ A = _
    have hh : (PowerSeries.mk fun k => -(sigma5 k : ℚ)) =
        -(PowerSeries.mk fun k => (sigma5 k : ℚ)) := by ext k; simp
    rw [hh] at hd
    simpa only [mul_neg, neg_mul, mul_comm] using hd
  have hb : euler (scaledExp (-1) logSeries) = (-euler logSeries) * scaledExp (-1) logSeries := by
    simpa using euler_exp (-1) (.of_constantCoeff_zero' hf)
  ext n
  apply ode_unique ha hb _ _ (fun _ _ => rfl) n le_rfl
  · simpa [exp_constant, hf] using hc
  · simp [euler]

lemma inv_ode (S W : Series) (h0 : constantCoeff S = 1)
    (h : euler S = W * S) : euler S⁻¹ = (-W) * S⁻¹ := by
  have hm : S * S⁻¹ = 1 := PowerSeries.mul_inv_cancel S (by rw [h0]; norm_num)
  unfold euler at h ⊢
  rw [PowerSeries.derivative_inv']
  calc
    X * (-(S⁻¹)^2 * derivative ℚ S) = -(S⁻¹)^2 * (X * derivative ℚ S) := by ring
    _ = -(S⁻¹)^2 * (W * S) := by rw [h]
    _ = (-W) * S⁻¹ := by
      calc
        -(S⁻¹)^2 * (W * S) = (-W) * S⁻¹ * (S * S⁻¹) := by ring
        _ = (-W) * S⁻¹ := by rw [hm, mul_one]

lemma power_exp (B : Series) (w : ℚ) (h0 : constantCoeff B = 1)
    (hB : euler B = (C w * euler logSeries) * B) (k : ℕ) :
    B ^ k = scaledExp ((k : ℚ) * w) logSeries := by
  have hf : constantCoeff logSeries = 0 := lambert_zero _
  have hp : euler (B^k) = (C ((k:ℚ)*w) * euler logSeries) * B^k := by
    rw [euler_pow_ode hB]
    simp only [map_mul]
    ring
  have he := euler_exp ((k:ℚ)*w) (.of_constantCoeff_zero' hf)
  ext n
  apply ode_unique hp he _ _ (fun _ _ => rfl) n le_rfl
  · simp [h0, exp_constant, hf]
  · simp [euler]

lemma zpow_exp (A : Series) (h0 : constantCoeff A = 1)
    (hd : X * derivative ℚ A = A * (PowerSeries.mk fun k => -(sigma5 k : ℚ))) (e : ℤ) :
    zpow A e = scaledExp (-(e : ℚ)) logSeries := by
  have hf : constantCoeff logSeries = 0 := lambert_zero _
  have hA : A = scaledExp (-1) logSeries := identify A h0 hd
  have he : euler A = (C (-1 : ℚ) * euler logSeries) * A := by
    rw [hA]
    exact euler_exp (-1) (.of_constantCoeff_zero' hf)
  unfold zpow
  split_ifs with h
  · have heq : ((e.toNat : ℕ) : ℚ) = (e : ℚ) := by exact_mod_cast Int.toNat_of_nonneg h
    rw [power_exp A (-1) h0 he]
    rw [heq]
    congr 1 <;> ring
  · have hneg : 0 ≤ -e := by omega
    have heq : (((-e).toNat : ℕ) : ℚ) = (-(e : ℚ)) := by
      exact_mod_cast Int.toNat_of_nonneg hneg
    have hi0 : constantCoeff A⁻¹ = 1 := by simp [constantCoeff_inv, h0]
    have hie : euler A⁻¹ = (C (1 : ℚ) * euler logSeries) * A⁻¹ := by
      have hi := inv_ode A (C (-1 : ℚ) * euler logSeries) h0 he
      simpa using hi
    rw [power_exp A⁻¹ 1 hi0 hie]
    rw [heq]
    simp

lemma coeff_bridge (A : Series) (h0 : constantCoeff A = 1)
    (hd : X * derivative ℚ A = A * (PowerSeries.mk fun k => -(sigma5 k : ℚ)))
    (m : ℤ) (n : ℕ) :
    OMA.S_oeis_a283271.u A m n = (OMA.S_oeis_a023873.u (-m) n : ℚ) := by
  unfold OMA.S_oeis_a283271.u
  rw [zpow_exp A h0 hd]
  have he : (-((m * (n : ℤ) : ℤ) : ℚ)) = ((-m : ℤ) : ℚ) * (n : ℚ) := by push_cast; ring
  rw [he, exp_u]

theorem OMA.solution : type_of% @OMA.S_oeis_a283271.main := by
  intro A h0 hd m p hp hp7 n hn r hr
  have h := A023873.source_solution (-m) p n r hp hp7 hn hr
  rw [Int.modEq_iff_dvd] at h
  obtain ⟨z, hz⟩ := h
  refine ⟨-z, ?_⟩
  rw [coeff_bridge A h0 hd, coeff_bridge A h0 hd]
  have hc : ((OMA.S_oeis_a023873.u (-m) (n * p ^ (r - 1)) -
      OMA.S_oeis_a023873.u (-m) (n * p ^ r) : ℤ) : ℚ) =
      (((p : ℤ) ^ (3 * r) * z : ℤ) : ℚ) := by exact_mod_cast hz
  push_cast at hc ⊢
  linarith

