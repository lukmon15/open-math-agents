import OMAStatements.S_mo_390388

/-!
Credit: @AndrewG179 (AI-assisted).
Reduction of https://mathoverflow.net/questions/390388 following the elliptic
integral interpretation suggested there by Francesco Polizzi and Gerald Edgar.
H1 is Gauss's quadratic transformation (DLMF §19.8(i), 19.8.4). H2 is the
arithmetic problem for a single normalized elliptic period, with no iteration.
The squeeze and the geometric error estimate below are unconditional.
-/
namespace OMA.R_mo_390388_R1
open Real Filter OMA.S_mo_390388
open scoped Topology

private theorem enclosure (a b : ℝ) (hb : 0 < b) (hba : b ≤ a) :
    let J := (∫ t in (0 : ℝ)..π / 2, (√(b^2 + (a^2-b^2) * cos t ^ 2))⁻¹) / (π / 2)
    a⁻¹ ≤ J ∧ J ≤ b⁻¹ := by
  let F := fun t : ℝ => √(b^2 + (a^2-b^2) * cos t ^ 2)
  have hab : 0 ≤ a^2-b^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hba) (show 0 ≤ a+b by linarith)]
  have bounds (t : ℝ) : b ≤ F t ∧ F t ≤ a := by
    have hp : 0 ≤ (a^2-b^2)*cos t^2 := mul_nonneg hab (sq_nonneg _)
    have hq : cos t ^ 2 ≤ 1 := by nlinarith [sin_sq_add_cos_sq t, sq_nonneg (sin t)]
    have hr := mul_le_mul_of_nonneg_left hq hab
    have hs := Real.sq_sqrt (show 0 ≤ b^2+(a^2-b^2)*cos t^2 by nlinarith [sq_nonneg b])
    dsimp [F]
    constructor <;> nlinarith [Real.sqrt_nonneg (b^2+(a^2-b^2)*cos t^2)]
  have hc : Continuous F := by dsimp [F]; fun_prop
  have hi := (hc.inv₀ (fun t => ne_of_gt (hb.trans_le (bounds t).1))).intervalIntegrable (μ := MeasureTheory.volume) 0 (π/2)
  have hπ : 0 < π/2 := by positivity
  have h₁ := intervalIntegral.integral_mono_on hπ.le intervalIntegrable_const hi
    (fun t _ => inv_anti₀ (hb.trans_le (bounds t).1) (bounds t).2)
  have h₂ := intervalIntegral.integral_mono_on hπ.le hi intervalIntegrable_const
    (fun t _ => inv_anti₀ hb (bounds t).1)
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h₁ h₂
  exact ⟨(le_div_iff₀ hπ).mpr (by simpa [mul_comm] using h₁),
    (div_le_iff₀ hπ).mpr (by simpa [mul_comm] using h₂)⟩

def H1 : Prop :=
  let J (a b : ℝ) := (∫ t in (0 : ℝ)..π / 2,
    (√(b^2 + (a^2-b^2) * cos t ^ 2))⁻¹) / (π / 2)
  ∀ a b : ℝ, 0 < b → b ≤ a → J a b = J ((a+b)/2) (√(a*b))

def H2 : Prop :=
  Irrational ((∫ t in (0 : ℝ)..π / 2, (√(1 + 3 * cos t ^ 2))⁻¹) / (π / 2))

theorem main : H1 → H2 → type_of% @OMA.S_mo_390388.main := by
  intro h hI
  let J (a b : ℝ) := (∫ t in (0 : ℝ)..π / 2, (√(b^2 + (a^2-b^2) * cos t ^ 2))⁻¹) / (π / 2)
  change ∀ a b : ℝ, 0 < b → b ≤ a → J a b = J ((a+b)/2) (√(a*b)) at h
  have hirr : Irrational (J 2 1) := by
    norm_num [J, H2] at hI ⊢
    exact hI
  have info (n : ℕ) : 0 < (agmPair n).2 ∧ (agmPair n).2 ≤ (agmPair n).1 ∧
      (agmPair n).1 - (agmPair n).2 ≤ (1/2 : ℝ)^n := by
    induction n with
    | zero =>
      refine ⟨?_, ?_, ?_⟩ <;> norm_num [agmPair] <;>
        nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_nonneg 2]
    | succ n ih =>
      obtain ⟨hp,hle,hg⟩ := ih
      let a := (agmPair n).1
      let b := (agmPair n).2
      change 0 < b at hp
      change b ≤ a at hle
      change a - b ≤ _ at hg
      have hp' := Real.sqrt_pos.mpr (mul_pos (hp.trans_le hle) hp)
      have hs := Real.sq_sqrt (mul_pos (hp.trans_le hle) hp).le
      have hlow : b ≤ √(a*b) := by nlinarith [mul_nonneg (sub_nonneg.mpr hle) hp.le]
      change 0 < √(a*b) ∧ √(a*b) ≤ (a+b)/2 ∧ (a+b)/2-√(a*b) ≤ _
      rw [pow_succ]
      exact ⟨hp', by nlinarith [sq_nonneg (a-b)], by linarith⟩
  have constJ (n : ℕ) : J (agmPair n).1 (agmPair n).2 = J 2 1 := by
    induction n with
    | zero => simpa [agmPair, add_comm, mul_comm] using (h 2 1 (by norm_num) (by norm_num)).symm
    | succ n ih => exact (h _ _ (info n).1 (info n).2.1).symm.trans ih
  have bracket (n : ℕ) : (agmPair n).2 ≤ (J 2 1)⁻¹ ∧ (J 2 1)⁻¹ ≤ (agmPair n).1 := by
    have e := enclosure _ _ (info n).1 (info n).2.1
    change _ ≤ J (agmPair n).1 (agmPair n).2 ∧ J (agmPair n).1 (agmPair n).2 ≤ _ at e
    rw [constJ n] at e
    have hpos : 0 < J 2 1 := (inv_pos.mpr ((info n).1.trans_le (info n).2.1)).trans_le e.1
    constructor
    · simpa using inv_anti₀ hpos e.2
    · simpa using inv_anti₀ (inv_pos.mpr ((info n).1.trans_le (info n).2.1)) e.1
  have hz := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ) < 1)
  have ha : Tendsto (fun n => (agmPair n).1-(J 2 1)⁻¹) atTop (𝓝 0) :=
    squeeze_zero (fun n => sub_nonneg.mpr (bracket n).2) (fun n => by linarith [(info n).2.2,(bracket n).1]) hz
  have hb : Tendsto (fun n => (J 2 1)⁻¹-(agmPair n).2) atTop (𝓝 0) :=
    squeeze_zero (fun n => sub_nonneg.mpr (bracket n).1) (fun n => by linarith [(info n).2.2,(bracket n).2]) hz
  refine ⟨(J 2 1)⁻¹, ?_, ?_, hirr.inv⟩
  · simpa using ha.add_const ((J 2 1)⁻¹)
  · simpa using tendsto_const_nhds.sub hb (a := (J 2 1)⁻¹)

end OMA.R_mo_390388_R1
