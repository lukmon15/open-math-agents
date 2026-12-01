import OMAStatements.S_oeis_a398540

-- Reduction oeis-a398540.R1 of A398540: Decimal expansion of the asymptotic ratio rinfty = lim{n->oo} W(n+1)/W(n), where W(n) is the winning probability in the continuous
-- Credit: @minimumnz
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a398540_R1

open OMA.S_oeis_a398540 Filter
open scoped Topology

/-
Proof of the two analytic steps. The following argument is written mathematics.
Lean verifies all of H1 (the exact normalization), the binomial estimates, and the
final implication. The complex-analytic coefficient theorem H2 is proved in this comment.

Full written proof of the ratio limit, part 1 of 3 (normalization and boundary regularity). The argument also proves W_n ~ sqrt(2*pi*n)*rho^(n+1). Set d_n=n^n exp(-n)/n!, d_0=1 and v_n=d_n W_n. Indeed the coefficient of W_i W_j in W_(m+1), where i+j=m, is binom(m,i)/(m+1)^(m+1) times the integral of (i+s)^i (j+1-s)^j over 0<=s<=1. This follows by differentiating the binomial tail (proved in Lean below) and substituting t=(i+s)/(m+1). Cancelling the factorials and powers shows that (m+1)v_(m+1)=sum_{i+j=m} alpha_ij v_i v_j, alpha_ij=e^-1 integral_0^1 g_i(s)g_j(1-s)ds, g_i(s)=(1+s/i)^i, g_0=1. Hence e^-1<=alpha<=1 and 1-alpha<=2/(i+1)+2/(j+1): for i,j>=1 use log(1+t)>=t-t^2/2 and exp(-u)>=1-u, and for either index 0 the bound is automatic. The following proof works for any positive recurrence of this form with alpha bounded below by a positive constant and this order of upper deficit. Uniform positive lower and upper weights c<=alpha<=1 give c^n v_0^(n+1)<=v_n<=v_0^(n+1) by induction. Let R be the radius of sum v_n z^n. Put a_n=R^(n+1)v_n, A(z)=sum a_n z^n, now of radius one, and E=A^2-A'. All E coefficients are nonnegative. Write U(r)=integral_0^r A(t)dt/r. Then 0<=E(r)<=4 A(r)U(r). Coefficientwise A'<=A^2 implies A^(k)(r)<=k!A(r)^(k+1) by Leibniz induction. Expanding around r and using nonnegative coefficients gives 1>=r+1/A(r), so A diverges at 1. Splitting the integral for U at any fixed point near 1 gives U=o(A). Thus A'/A^2 ->1 and A(r)~1/(1-r). With L(r)=1+log(1/(1-r)) this gives E(r)=O(L(r)/(1-r)).

Set Y(z)=exp(-integral_0^z A), so Y''=EY, Y(0)=1, Y'(0)=-a_0. The solution with initial derivative +a_0 majorizes every Taylor coefficient in absolute value. On [0,1), its twice-integrated equation and Gronwall bound it by (1+a_0)exp(integral_0^1(1-s)E(s)ds)<infinity. Thus sum |[z^n]Y|<infinity. Integrating Y'' radially gives sup_|z|=r |Y'(z)|=O(L(r)^2). Y extends continuously and is Holder of any exponent beta<1 on the closed disk: move two points distance delta radially inward by the factor 1-delta, join there, and integrate the derivative bound on the three segments. The modulus is O(delta*(1+|log delta|)^2).

At a boundary zero zeta, Y''(r*zeta)=O((1-r)^(beta-1)L(r)). Thus the radial derivative Y'(r*zeta) tends to d with error O((1-r)^beta L(r)). Necessarily d!=0: if d=0, integrating Y'' twice backwards gives sup_{r<=s<1}|Y(s*zeta)|/(1-s) bounded by itself times integral_r^1(1-t)E(t)dt<1, impossible for r near 1. In fact uniformly on the closed disk near zeta, Y(z)=d*(z-zeta)+O(delta^(1+beta)*(1+|log delta|)), delta=|z-zeta|. Start at (1-delta)zeta with the radial estimates, go to (1-delta)z along a chord where |Y''|=O(delta^(beta-1)*(1+|log delta|)), then radially to z. The last Taylor remainder is <=C delta^beta integral_{(1-delta)|z|}^{|z|} (|z|-s)L(s)/(1-s)ds=O(delta^(1+beta)*(1+|log delta|)). This expansion will give a lower bound on |Y| once other boundary zeros have been excluded.

Full written proof part 2 of 3 (exclusion of competing singularities). Continue the notation of part 1. Y(1)=0 since the integral of A diverges. Suppose Y(zeta)=0 at zeta=e^(it)!=1. Put B(r)=zeta*A(r*zeta) and D(r)=A(r)-Re B(r)=sum a_n r^n d_n(t), where d_n(t)=1-cos((n+1)t). Both the radial first-order expansion of Y at zeta and that of its derivative from part 1 give B(r)~1/(1-r), since B=-zeta*Y'(r*zeta)/Y(r*zeta). Hence D=o(A). The coefficients of D are nonnegative.

D is unbounded. Indeed, otherwise choose epsilon>0 small in terms of |1-zeta|. The indices j with d_j(t)>=epsilon have bounded total mass sum a_j r^j <=D/epsilon. All other j have d_(j+1)(t)>=c_t>0 by the triangle inequality on the unit circle. The i=0 terms in the recurrence for D' give D'>=c*a_0*c_t*(A-O(1)), since every alpha_0j>=c>0. Integrating forces D to diverge. Write U_D(r)=integral_0^r D(s)ds/r, so U_D=o(D).

The phase inequality d_(i+j+1)<=2(d_i+d_j) follows by squaring the triangle inequality for 1-zeta^(i+j+2). Therefore, using 1-alpha_ij<=C((i+1)^(-1)+(j+1)^(-1)),
0<=E(r)-Re(zeta^2*E(r*zeta))<=C' (U(r)D(r)+A(r)U_D(r))=o(A D).
Now B'=B^2-zeta^2 E(r*zeta) and A'=A^2-E. Taking their real difference gives
D'=2AD-D^2+(Im B)^2-[E-Re(zeta^2 E(r*zeta))]>=(2-o(1))AD.
As A(r)~1/(1-r), eventually D'/D>=3/(2(1-r)); integrating gives D(r)>=c(1-r)^(-3/2), contradicting D=o(A). Thus Y has no other boundary zero. Since it has no interior zeros by its exponential definition, the uniform first-order expansion at 1 and compactness imply |Y(z)|>=c|1-z| throughout the closed disk.

Full written proof part 3 of 3 (coefficient transfer). By part 2 and the derivative bound in part 1, |A(z)|=|Y'/Y|<=C L(|z|)^2/|1-z|. Cauchy's coefficient integral at radius r=1-1/n, together with integral_{-pi}^pi |1-r exp(it)|^(-1)dt=O(log(n+2)), gives a_n=O(log^3(n+2)). Then e_n=[z^n]E=sum_{i+j=n}(1-alpha_ij)a_i a_j=O(log^7(n+2)) by summing the reciprocal-index deficit. Write y_n=[z^n]Y. Since sum |y_n|<infinity and Y''=EY, y_n=O(log^7(n+2)/(n+1)^2).

Define h(z)=Y(z)/(1-z). It is continuous and nonvanishing on the closed disk, with h(1)=-Y'(1)!=0 by the uniform first-order estimate. Since Y(1)=0, h_n=[z^n]h=-sum_{k>n} y_k=O(log^7(n+2)/(n+1)). Write f_n=[z^n](Eh), then f_n=O(log^15(n+2)) by convolution. Crucially Y''=(1-z)Eh, so y_(n+2)=(f_n-f_(n-1))/((n+1)(n+2)) with f_(-1)=0. Summation by parts in the tail defining h_n now gives h_n=O(log^15(n+2)/(n+1)^2): the initial term has denominator of order n^2 and the successive differences of the reciprocal denominators are O(k^-3). Thus h has absolutely summable coefficients and the coefficients of h' tend to zero. Wiener's 1/f theorem gives absolutely summable Fourier coefficients for 1/h; its negative coefficients vanish by analyticity in the disk and boundary continuity. Convolving an l^1 sequence with a sequence tending to zero again gives a sequence tending to zero. Since A=1/(1-z)-h'/h, we obtain a_n -> 1.

Undoing the scale, v_n~rho^(n+1) with rho=1/R. Stirling gives W_n~sqrt(2*pi*n)*rho^(n+1), hence W_(n+1)/W_n -> rho. The elementary bounds in #494639 give 0<rho<1, and the independent interval proof in #495900 gives 0.5754705<=rho<=0.5754729. The complex boundary argument is a written proof; the binomial derivative, mode, slot bounds and probability bounds are also kernel-checked in Lean.

References. A. Serra, The Number Challenge, https://zenodo.org/records/21946055 .
The reciprocal theorem used above is Wiener's 1/f theorem.
Numerical certification: problem-board note 495900 includes the complete Arb program.
-/

/-- Normalize the binomial integrals to a quadratic recurrence with almost unit weights. -/
def H1 : Prop := ∀ W : ℕ → ℝ, WinRecurrence W →
  ∃ (d : ℕ → ℝ) (K : ℕ → ℕ → ℝ) (c : ℝ), 0 < c ∧ (∀ n, 0 < d n) ∧
    Tendsto (fun n => d (n+1)/d n) atTop (𝓝 1) ∧
    (∀ i j, c ≤ K i j ∧ K i j ≤ 1 ∧ 1-K i j ≤ 2/((i:ℝ)+1)+2/((j:ℝ)+1)) ∧
    ∀ m : ℕ, ((m:ℝ)+1)*(d (m+1)*W (m+1)) =
      ∑ i ∈ Finset.range (m+1), K i (m-i)*(d i*W i)*(d (m-i)*W (m-i))

/-- A coefficient theorem for normalized quadratic recurrences. -/
def H2 : Prop := ∀ (v : ℕ → ℝ) (K : ℕ → ℕ → ℝ) (c : ℝ), 0<c → 0<v 0 →
    (∀ i j, c ≤ K i j ∧ K i j ≤ 1 ∧ 1-K i j ≤ 2/((i:ℝ)+1)+2/((j:ℝ)+1)) →
    (∀ m : ℕ, ((m:ℝ)+1)*v (m+1) =
      ∑ i ∈ Finset.range (m+1), K i (m-i)*v i*v (m-i)) →
    ∃ r : ℝ, 0<r ∧ Tendsto (fun n => v n/r^(n+1)) atTop (𝓝 1)

open Polynomial MeasureTheory
open scoped Interval

lemma beta_tail_deriv (n i : ℕ) (hn : 0 < n) (hi : i < n) (x : ℝ) :
    HasDerivAt (betaTail n (i+1)) ((n:ℝ)*(bernsteinPolynomial ℝ (n-1) i).eval x) x := by
  let F := ∑ j ∈ Finset.Ico i n, bernsteinPolynomial ℝ n (j+1)
  have ex (t : ℝ) : betaTail n (i+1) t=F.eval t := by
    dsimp [betaTail,F]
    rw [Polynomial.eval_finsetSum, ←Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range,
      Finset.sum_Ico_eq_sum_range]
    simp only [Nat.add_sub_add_right]
    apply Finset.sum_congr rfl
    intro j _
    simp [bernsteinPolynomial,Nat.add_right_comm]
  have deriv : F.derivative=(n:ℝ[X])*bernsteinPolynomial ℝ (n-1) i := by
    dsimp [F]
    rw [Polynomial.derivative_sum]
    simp only [bernsteinPolynomial.derivative_succ,←Finset.mul_sum]
    congr 1
    have s := Finset.sum_Ico_sub (fun j => -(bernsteinPolynomial ℝ (n-1) j)) hi.le
    simpa only [neg_sub_neg,bernsteinPolynomial.eq_zero_of_lt ℝ (show n-1 < n by omega),neg_zero,zero_sub,neg_neg] using s
  have h := F.hasDerivAt x
  rw [deriv] at h
  simpa only [funext ex,Polynomial.eval_mul,Polynomial.eval_natCast] using h

lemma exp_slot_power (i : ℕ) {s : ℝ} (hs : 0 ≤ s) (h1 : s ≤ 1) :
    1 ≤ (1+s/i)^i ∧ (1+s/i)^i ≤ Real.exp s ∧
      Real.exp (s-2/((i:ℝ)+1)) ≤ (1+s/i)^i := by
  by_cases z : i=0
  · subst i
    simp only [Nat.cast_zero,div_zero,add_zero,pow_zero,zero_add,div_one,le_refl,true_and]
    exact ⟨Real.one_le_exp hs,Real.exp_le_one_iff.mpr (by linarith)⟩
  have hi : (0:ℝ) < i := by exact_mod_cast Nat.pos_of_ne_zero z
  let v := s/(i:ℝ)
  have v0 : 0 ≤ v := div_nonneg hs hi.le
  have hv : 0 < 1+v := by linarith
  have vi : v*i=s := div_mul_cancel₀ s hi.ne'
  have vl : v ≤ 1 := by
    apply (div_le_one hi).mpr
    have ih : (1:ℝ) ≤ i := by exact_mod_cast Nat.pos_of_ne_zero z
    exact h1.trans ih
  have eq : (1+v)^i=Real.exp ((i:ℝ)*Real.log (1+v)) := by
    rw [←Real.log_pow,Real.exp_log (pow_pos hv i)]
  change 1 ≤ (1+v)^i ∧ (1+v)^i ≤ Real.exp s ∧ Real.exp _ ≤ (1+v)^i
  rw [eq]
  have lo := Real.le_log_one_add_of_nonneg v0
  have up := Real.log_le_sub_one_of_pos hv
  have pv : 0 < v+2 := by linarith
  have hl := (div_le_iff₀ pv).mp lo
  have it : 0 ≤ Real.log (1+v) := Real.log_nonneg (by linarith)
  refine ⟨Real.one_le_exp (mul_nonneg hi.le it),Real.exp_le_exp.mpr ?_,Real.exp_le_exp.mpr ?_⟩
  · nlinarith [mul_le_mul_of_nonneg_left up hi.le]
  · have hi1 : 0 < (i:ℝ)+1 := by positivity
    have q : v*((i:ℝ)+1) ≤ 2 := by nlinarith [vi,vl,h1]
    have hbound : s*(v*((i:ℝ)+1)) ≤ 2 := by nlinarith [mul_le_mul_of_nonneg_left q hs]
    have lost : s*v/(v+2) ≤ 2/((i:ℝ)+1) := (div_le_div_iff₀ pv hi1).mpr (by nlinarith [hbound,v0])
    calc s-2/((i:ℝ)+1) ≤ s-s*v/(v+2) := by linarith
         _ = (i:ℝ)*(2*v/(v+2)) := by field_simp; nlinarith [vi]
         _ ≤ _ := mul_le_mul_of_nonneg_left lo hi.le

lemma slot_integral_bounds (i j : ℕ) :
    let K := ∫ s : ℝ in 0..1, Real.exp (-1)*(1+s/i)^i*(1+(1-s)/j)^j
    Real.exp (-1) ≤ K ∧ K ≤ 1 ∧ 1-K ≤ 2/((i:ℝ)+1)+2/((j:ℝ)+1) := by
  let f := fun s : ℝ => Real.exp (-1)*(1+s/i)^i*(1+(1-s)/j)^j
  have cf : Continuous f := by dsimp [f]; fun_prop
  let lo := 2/((i:ℝ)+1)+2/((j:ℝ)+1)
  have point (s : ℝ) (mem : s ∈ Set.Icc (0:ℝ) 1) :
      Real.exp (-1) ≤ f s ∧ f s ≤ 1 ∧ 1-lo ≤ f s := by
    obtain ⟨a,b,d⟩ := exp_slot_power i mem.1 mem.2
    obtain ⟨u,v,w⟩ := exp_slot_power j (s:=1-s) (by linarith [mem.2]) (by linarith [mem.1])
    have pos : 0 < Real.exp (-1) := Real.exp_pos _
    have m0 : 0 ≤ (1+(1-s)/(j:ℝ))^j := by linarith
    have m1 : 0 ≤ (1+s/(i:ℝ))^i := by linarith
    have l := mul_le_mul a u (by norm_num) m1
    have hi := mul_le_mul b v m0 (Real.exp_pos _).le
    have lw := mul_le_mul d w (Real.exp_pos _).le m1
    rw [←Real.exp_add,show s+(1-s)=1 by ring] at hi
    rw [←Real.exp_add,show s-2/((i:ℝ)+1)+(1-s-2/((j:ℝ)+1))=1-lo by dsimp [lo]; ring] at lw
    have exact1 : Real.exp (-1)*Real.exp 1=1 := by rw [←Real.exp_add]; norm_num
    have hlow : Real.exp (-1)*Real.exp (1-lo)=Real.exp (-lo) := by rw [←Real.exp_add]; congr 1; ring
    change _ ≤ Real.exp (-1)*_*_ ∧ _ ≤ _ ∧ _ ≤ _
    dsimp [f]
    refine ⟨by nlinarith [mul_le_mul_of_nonneg_left l pos.le],
      by nlinarith [mul_le_mul_of_nonneg_left hi pos.le],?_⟩
    have ll := Real.add_one_le_exp (-lo)
    nlinarith [mul_le_mul_of_nonneg_left lw pos.le]
  have lower (b : ℝ) (h : ∀ s ∈ Set.Icc (0:ℝ) 1, b ≤ f s) : b ≤ ∫ s in (0:ℝ)..1, f s := by
    simpa using intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) (by norm_num : (0:ℝ) ≤ 1)
      (continuous_const.intervalIntegrable _ _) (cf.intervalIntegrable _ _) h
  have upper : (∫ s in (0:ℝ)..1, f s) ≤ 1 := by
    simpa using intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) (by norm_num : (0:ℝ) ≤ 1)
      (cf.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _) (fun s hs => (point s hs).2.1)
  exact ⟨lower _ (fun s hs => (point s hs).1),upper,by
    have h := lower _ (fun s hs => (point s hs).2.2)
    change 1-(∫ s in (0:ℝ)..1,f s) ≤ lo
    linarith⟩

/-- The complete, unconditional normalization statement. -/
theorem normalization_proved : H1 := by
  intro W hW
  let normD (n : ℕ) : ℝ := (n:ℝ)^n / ((Real.exp 1)^n*(n.factorial:ℝ))

  have normD_pos (n : ℕ) : 0 < normD n := by
    cases n with
    | zero => norm_num [normD]
    | succ n => unfold normD; positivity

  have normD_ratio : Tendsto (fun n => normD (n+1)/normD n) atTop (𝓝 1) := by
    have h := (Real.tendsto_one_add_div_pow_exp 1).div_const (Real.exp 1)
    rw [div_self (Real.exp_pos _).ne'] at h
    apply h.congr'
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have nz : (n:ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    have fac : (n.factorial:ℝ) ≠ 0 := by positivity
    have e : Real.exp 1 ≠ 0 := (Real.exp_pos _).ne'
    have sn : (n:ℝ)+1 ≠ 0 := by positivity
    rw [show (1+(1:ℝ)/n) = (n+1)/n by field_simp,div_pow]
    simp only [normD,Nat.factorial_succ,Nat.cast_add,Nat.cast_one,Nat.cast_mul,pow_succ]
    field_simp

  have slot_beta (i j : ℕ) :
      let n := i+j+1
      betaTail n (i+1) (((i:ℝ)+1)/n) - betaTail n (i+1) ((i:ℝ)/n) =
        ∫ s : ℝ in 0..1, (bernsteinPolynomial ℝ (i+j) i).eval (((i:ℝ)+s)/n) := by
    let n := i+j+1
    have pn : 0 < n := by dsimp [n]; omega
    have pr : (n:ℝ) ≠ 0 := by exact_mod_cast pn.ne'
    let F := fun x : ℝ => (bernsteinPolynomial ℝ (i+j) i).eval x
    have ch : Continuous (fun x : ℝ => (n:ℝ)*F x) := continuous_const.mul (Polynomial.continuous _)
    have dif (x : ℝ) : HasDerivAt (betaTail n (i+1)) ((n:ℝ)*F x) x := by
      simpa [F,n] using beta_tail_deriv n i pn (by dsimp [n]; omega) x
    have a := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=(i:ℝ)/n) (b:=((i:ℝ)+1)/n)
      (fun x _ => dif x) (ch.intervalIntegrable _ _)
    rw [intervalIntegral.integral_const_mul] at a
    have b := intervalIntegral.integral_comp_add_div (a:=(0:ℝ)) (b:=1) F pr ((i:ℝ)/n)
    simp only [zero_div,add_zero,smul_eq_mul,←add_div] at b
    exact a.symm.trans b.symm

  have pow_split (i : ℕ) (s : ℝ) : ((i:ℝ)+s)^i = (i:ℝ)^i*(1+s/i)^i := by
    by_cases h : i=0
    · simp [h]
    have hi : (i:ℝ) ≠ 0 := by exact_mod_cast h
    rw [←mul_pow]
    congr 1
    field_simp

  let normK (i j : ℕ) : ℝ :=
    ∫ s : ℝ in 0..1, Real.exp (-1)*(1+s/i)^i*(1+(1-s)/j)^j

  have norm_integrand (i j : ℕ) (s : ℝ) :
      let n := i+j+1
      normD n*(bernsteinPolynomial ℝ (i+j) i).eval (((i:ℝ)+s)/n) =
        (Real.exp (-1)*(1+s/i)^i*(1+(1-s)/j)^j)*(normD i*normD j) := by
    let n := i+j+1
    let t := (n:ℝ)
    have tp : t ≠ 0 := by dsimp [t,n]; positivity
    have comp : 1-((i:ℝ)+s)/t = ((j:ℝ)+(1-s))/t := by
      apply (eq_div_iff tp).mpr
      dsimp [t,n]; push_cast; field_simp; ring
    have fc : (((i+j).choose i:ℕ):ℝ)*(i.factorial:ℝ)*(j.factorial:ℝ) = ((i+j).factorial:ℝ) := by
      exact_mod_cast (by simpa using Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right i j))
    have cp : (((i+j).choose i:ℕ):ℝ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos (Nat.le_add_right i j)).ne'
    change t^n/((Real.exp 1)^n*(n.factorial:ℝ))*_ = _
    simp only [bernsteinPolynomial,eval_mul,eval_pow,eval_natCast,eval_X,eval_sub,eval_one,
      Nat.add_sub_cancel_left]
    change _ * (_ * (((i:ℝ)+s)/t)^i * (1-((i:ℝ)+s)/t)^j) = _
    rw [comp,div_pow,div_pow,pow_split i s,pow_split j (1-s)]
    dsimp only [n,normD]
    simp only [pow_succ,pow_add,Nat.factorial_succ,Nat.cast_mul,←fc,Real.exp_neg]
    change _ / (_ * (t * _)) * _ = _
    field_simp [tp,cp,(Real.exp_pos 1).ne', Nat.factorial_ne_zero]

  have norm_slot (i j : ℕ) :
      let n := i+j+1
      normD n * (betaTail n (i+1) (((i:ℝ)+1)/n) - betaTail n (i+1) ((i:ℝ)/n)) =
        normK i j*(normD i*normD j) := by
    dsimp only
    dsimp only [normK]
    rw [slot_beta i j,←intervalIntegral.integral_const_mul,←intervalIntegral.integral_mul_const]
    apply intervalIntegral.integral_congr
    intro s _
    exact norm_integrand i j s

  have norm_recurrence (W : ℕ → ℝ) (hw : WinRecurrence W) (m : ℕ) :
      ((m:ℝ)+1)*(normD (m+1)*W (m+1)) =
        ∑ i ∈ Finset.range (m+1), normK i (m-i)*(normD i*W i)*(normD (m-i)*W (m-i)) := by
    by_cases hm : m=0
    · subst m
      simp [hw.1,hw.2.1,normD,normK,Real.exp_neg]
    let n := m+1
    let F := fun k : ℕ => W (k-1)*W (n-k)*
      (betaTail n k ((k:ℝ)/n)-betaTail n k (((k:ℝ)-1)/n))
    have hrec : W n = (∑ k ∈ Finset.Icc 1 n, F k)/n := hw.2.2 n (by dsimp [n]; omega)
    have shift := Finset.sum_Ico_add' F 0 n 1
    simp only [zero_add,Nat.Ico_zero_eq_range,Finset.Ico_add_one_right_eq_Icc] at shift
    have nz : (n:ℝ) ≠ 0 := by dsimp [n]; positivity
    change ((m:ℝ)+1)*(normD n*W n) = _
    rw [show (m:ℝ)+1=(n:ℝ) by simp [n],hrec,←shift]
    calc (n:ℝ)*(normD n*((∑ i ∈ Finset.range n,F (i+1))/n)) =
          ∑ i ∈ Finset.range n,normD n*F (i+1) := by rw [←Finset.mul_sum]; field_simp
         _ = _ := by
          apply Finset.sum_congr rfl
          intro i hi
          have h : i ≤ m := by simpa [n] using Finset.mem_range.mp hi
          have e : i+(m-i)+1=n := by dsimp [n]; omega
          have k := norm_slot i (m-i)
          dsimp only at k
          rw [e] at k
          dsimp only [F]
          simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
          rw [show n-(i+1)=m-i by dsimp [n]; omega]
          linear_combination (W i*W (m-i))*k

  exact ⟨normD,normK,Real.exp (-1),Real.exp_pos _,normD_pos,normD_ratio,
    slot_integral_bounds,norm_recurrence W hW⟩

lemma mass_nonneg (m i : ℕ) {x : ℝ} (hx : 0 ≤ x) (hy : x ≤ 1) :
    0 ≤ (bernsteinPolynomial ℝ m i).eval x := by
  simp only [bernsteinPolynomial, eval_mul,eval_pow,eval_natCast,eval_X,eval_sub,eval_one]
  positivity

lemma binomial_mode (m i : ℕ) (hi : i ≤ m) (x : ℝ) (hx : 0 < x) (hy : x < 1)
    (hl : (i:ℝ) ≤ ((m:ℝ)+1)*x) (hu : ((m:ℝ)+1)*x ≤ i+1) :
    1/((m:ℝ)+1) ≤ (bernsteinPolynomial ℝ m i).eval x := by
  let B := fun k => (bernsteinPolynomial ℝ m k).eval x
  have weight (k : ℕ) (hk : k < m) :
      (((k:ℝ)+1)*(1-x))*B (k+1)=(((m:ℝ)-k)*x)*B k := by
    have hn : m-k = m-(k+1)+1 := by omega
    have hc : (m.choose (k+1):ℝ)*((k:ℝ)+1)=(m.choose k:ℝ)*((m:ℝ)-k) := by
      simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_sub hk.le] using congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_succ_right_eq m k)
    dsimp [B]
    simp only [bernsteinPolynomial,eval_mul,eval_pow,eval_natCast,eval_X,eval_sub,eval_one]
    rw [hn,pow_succ,pow_succ]
    linear_combination (1-x)*x*x^k*(1-x)^(m-(k+1)) * hc
  have mx (j : ℕ) (hj : j ≤ m) : B j ≤ B i := by
    by_cases a : j ≤ i
    · suffices h : ∀ k, j ≤ k → k ≤ i → B j ≤ B k from h i a le_rfl
      intro k hkr
      induction k, hkr using Nat.le_induction with
      | base => simp
      | succ k jk ih =>
        intro ki
        refine (ih (by omega)).trans ?_
        have h := weight k (by omega)
        have hk' : (k:ℝ)+1 ≤ i := by exact_mod_cast ki
        have t : ((k:ℝ)+1)*(1-x) ≤ ((m:ℝ)-k)*x := by linarith
        exact le_of_mul_le_mul_left (by rw [h]; exact mul_le_mul_of_nonneg_right t (mass_nonneg m k hx.le hy.le))
          (show 0 < ((k:ℝ)+1)*(1-x) by positivity)
    · have a' : i ≤ j := by omega
      clear a
      induction j, a' using Nat.le_induction with
      | base => rfl
      | succ k ik ih =>
        refine le_trans ?_ (ih (by omega))
        have h := weight k (by omega)
        have hk' : (i:ℝ) ≤ k := by exact_mod_cast ik
        have t : ((m:ℝ)-k)*x ≤ ((k:ℝ)+1)*(1-x) := by linarith
        exact le_of_mul_le_mul_left (by rw [h]; exact mul_le_mul_of_nonneg_right t (mass_nonneg m k hx.le hy.le))
          (show 0 < ((k:ℝ)+1)*(1-x) by positivity)
  have sum := congrArg (Polynomial.eval x) (bernsteinPolynomial.sum ℝ m)
  simp only [Polynomial.eval_finsetSum,eval_one] at sum
  have bound := Finset.sum_le_sum (s:=Finset.range (m+1)) (fun j hj => mx j (by simpa using hj))
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] at bound
  apply (div_le_iff₀ (by positivity : 0 < (m:ℝ)+1)).mpr
  simpa only [B,sum,mul_comm] using bound

lemma mass_upper (m i : ℕ) (hm : 0 < m) {x : ℝ} (hx : 0 ≤ x) (hy : x ≤ 1) :
    (bernsteinPolynomial ℝ m i).eval x ≤ max x (1-x) := by
  induction m, hm using Nat.le_induction generalizing i with
  | base =>
    rcases i with _ | ⟨_ | i⟩
    · simpa [bernsteinPolynomial] using (le_max_right x (1-x))
    · simpa [bernsteinPolynomial] using (le_max_left x (1-x))
    · rw [bernsteinPolynomial.eq_zero_of_lt ℝ (by omega : 1 < i+2)]
      simpa using hx.trans (le_max_left x (1-x))
  | succ m hm ih =>
    have hy' : 0 ≤ 1-x := by linarith
    cases i with
    | zero =>
      have h := mul_le_mul_of_nonneg_right (ih 0) hy'
      have ub : max x (1-x)*(1-x) ≤ max x (1-x) := by
        apply mul_le_of_le_one_right (hx.trans (le_max_left _ _)); linarith
      simpa [bernsteinPolynomial,pow_succ] using h.trans ub
    | succ i =>
      by_cases hi : i < m
      · have eq : (bernsteinPolynomial ℝ (m+1) (i+1)).eval x =
            x*(bernsteinPolynomial ℝ m i).eval x +
              (1-x)*(bernsteinPolynomial ℝ m (i+1)).eval x := by
          simp only [bernsteinPolynomial,eval_mul,eval_pow,eval_natCast,eval_X,eval_sub,eval_one,
            Nat.choose_succ_succ,Nat.cast_add,Nat.add_sub_add_right,eval_add]
          have e : m-i = m-(i+1)+1 := by omega
          rw [e,pow_succ,pow_succ]
          ring
        rw [eq]
        have a := mul_le_mul_of_nonneg_left (ih i) hx
        have b := mul_le_mul_of_nonneg_left (ih (i+1)) hy'
        nlinarith [a,b]
      · by_cases he : i=m
        · subst i
          have h := mul_le_mul_of_nonneg_right (ih m) hx
          have ub : max x (1-x)*x ≤ max x (1-x) :=
            mul_le_of_le_one_right (hx.trans (le_max_left _ _)) hy
          simpa [bernsteinPolynomial,pow_succ] using h.trans ub
        · rw [bernsteinPolynomial.eq_zero_of_lt ℝ (by omega : m+1 < i+1)]
          simpa using hx.trans (le_max_left x (1-x))

lemma max_integral : (∫ x : ℝ in 0..1, max x (1-x))=3/4 := by
  let f := fun x : ℝ => max x (1-x)
  have hf : Continuous f := continuous_id.max (continuous_const.sub continuous_id)
  change (∫ x in (0:ℝ)..1, f x)=_
  rw [←intervalIntegral.integral_add_adjacent_intervals (b:=(1/2:ℝ)) (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)]
  have l : (∫ x in (0:ℝ)..1/2, f x)=∫ x in (0:ℝ)..1/2, 1-x := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le (by norm_num)] at hx
    exact max_eq_right (by linarith [hx.2])
  have r : (∫ x in (1/2:ℝ)..1, f x)=∫ x in (1/2:ℝ)..1, x := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le (by norm_num)] at hx
    exact max_eq_left (by linarith [hx.1])
  rw [l,r,intervalIntegral.integral_sub (f:=fun _ : ℝ => (1:ℝ)) (g:=fun x : ℝ => x) (continuous_const.intervalIntegrable _ _) (continuous_id.intervalIntegrable _ _),
    intervalIntegral.integral_const,integral_id,integral_id]
  norm_num

lemma beta_bounds (n : ℕ) (hn : 2 ≤ n) :
    let K := fun (k : ℕ) => betaTail n k ((k : ℝ)/n) - betaTail n k (((k : ℝ)-1)/n)
    (∀ k ∈ Finset.Icc 1 n, (1:ℝ)/n ≤ K k) ∧ ∑ k ∈ Finset.Icc 1 n, K k ≤ 3*(n:ℝ)/4 := by
  let A := fun k : ℕ => (k:ℝ)/n
  let F := fun (k : ℕ) (x : ℝ) => (n:ℝ)*(bernsteinPolynomial ℝ (n-1) k).eval x
  let K := fun k : ℕ => betaTail n k ((k:ℝ)/n) - betaTail n k (((k:ℝ)-1)/n)
  have pn : (0:ℝ)<n := by positivity
  have mn : (0:ℕ)<n := by omega
  have cont (k : ℕ) : Continuous (F k) := continuous_const.mul (bernsteinPolynomial ℝ (n-1) k).continuous
  have eg (k : ℕ) (hk : k<n) : K (k+1) = ∫ x in A k..A (k+1), F k x := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=A k) (b:=A (k+1))
      (fun x _ => beta_tail_deriv n k mn hk x) ((cont k).intervalIntegrable _ _)
    simpa only [K,A,F,Nat.cast_add,Nat.cast_one,add_sub_cancel_right] using h.symm
  have inc (k : ℕ) : A k ≤ A (k+1) := by dsimp [A]; apply div_le_div_of_nonneg_right _ pn.le; exact_mod_cast Nat.le_succ k
  have dom (k : ℕ) (hk : k<n) : A (k+1) ≤ 1 := by
    apply (div_le_one pn).mpr; exact_mod_cast hk
  constructor
  · intro j hj
    obtain ⟨hj₁,hj₂⟩ := Finset.mem_Icc.mp hj
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
    change (1:ℝ)/n ≤ K (k+1)
    rw [eg k (by omega)]
    have low : (∫ _ : ℝ in A k..A (k+1), (1:ℝ))=1/n := by
      simp [intervalIntegral.integral_const,A,add_div]
    rw [←low]
    apply intervalIntegral.integral_mono_on_of_le_Ioo (inc k) (continuous_const.intervalIntegrable _ _) ((cont k).intervalIntegrable _ _)
    intro x hx
    have x0 : 0<x := lt_of_le_of_lt (show 0 ≤ A k by dsimp [A]; positivity) hx.1
    have x1 : x<1 := hx.2.trans_le (dom k (by omega))
    have hx₁ := (div_lt_iff₀ pn).mp hx.1
    have hx₂ := (lt_div_iff₀ pn).mp hx.2
    simp only [Nat.cast_add,Nat.cast_one] at hx₂
    have eq : ((n-1:ℕ):ℝ)+1=n := by rw [Nat.cast_sub (by omega : 1≤n)]; norm_num
    have bm := binomial_mode (n-1) k (by omega) x x0 x1 (by rw [eq]; linarith) (by rw [eq]; linarith)
    rw [eq] at bm
    simpa only [F,mul_comm] using (div_le_iff₀ pn).mp bm
  · let g := fun x : ℝ => (n:ℝ)*max x (1-x)
    have cg : Continuous g := continuous_const.mul (continuous_id.max (continuous_const.sub continuous_id))
    change ∑ k ∈ Finset.Icc 1 n, K k ≤ _
    rw [←Finset.Ico_add_one_right_eq_Icc]
    have sh := Finset.sum_Ico_add' K 0 n 1
    simp only [zero_add] at sh
    rw [←sh]
    calc
      _ ≤ ∑ k ∈ Finset.Ico 0 n, ∫ x in A k..A (k+1), g x := by
        apply Finset.sum_le_sum
        intro k hk
        have kn := (Finset.mem_Ico.mp hk).2
        rw [eg k kn]
        apply intervalIntegral.integral_mono_on (inc k) ((cont k).intervalIntegrable _ _) (cg.intervalIntegrable _ _)
        intro x hx
        exact mul_le_mul_of_nonneg_left (mass_upper (n-1) k (by omega)
          ((show 0 ≤ A k by dsimp [A]; positivity).trans hx.1) (hx.2.trans (dom k kn))) pn.le
      _ = ∫ x in A 0..A n, g x := intervalIntegral.sum_integral_adjacent_intervals_Ico (Nat.zero_le _) (fun _ _ => cg.intervalIntegrable _ _)
      _ = _ := by simp [A,g,pn.ne',intervalIntegral.integral_const_mul,max_integral]; ring

lemma geometric_bounds (hker : ∀ n : ℕ, 2 ≤ n →
    let K := fun (k : ℕ) => betaTail n k ((k : ℝ)/n) - betaTail n k (((k : ℝ)-1)/n)
    (∀ k ∈ Finset.Icc 1 n, (1:ℝ)/n ≤ K k) ∧ ∑ k ∈ Finset.Icc 1 n, K k ≤ 3*(n:ℝ)/4) {W : ℕ → ℝ} (hW : WinRecurrence W) (n : ℕ) :
    ((n:ℝ)+1)^2*(1/16:ℝ)^n ≤ W n ∧ W n ≤ (8/7:ℝ)*(7/8:ℝ)^n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h0 : n=0
    · subst n; norm_num [hW.1]
    by_cases h1 : n=1
    · subst n; norm_num [hW.2.1]
    have hn : 2 ≤ n := by omega
    have hn' : (0:ℝ) < n := by positivity
    let K := fun (k : ℕ) => betaTail n k ((k : ℝ)/n) - betaTail n k (((k : ℝ)-1)/n)
    obtain ⟨hlo,hhi⟩ := hker n hn
    change (∀ k ∈ Finset.Icc 1 n, (1:ℝ)/n ≤ K k) at hlo
    change ∑ k ∈ Finset.Icc 1 n, K k ≤ 3*(n:ℝ)/4 at hhi
    have child (k : ℕ) (hk : k ∈ Finset.Icc 1 n) :
        0 ≤ W (k-1) ∧ 0 ≤ W (n-k) ∧ 0 ≤ K k := by
      obtain ⟨a,b⟩ := Finset.mem_Icc.mp hk
      exact ⟨le_trans (by positivity) (ih _ (by omega : k-1<n)).1,
        le_trans (by positivity) (ih _ (by omega : n-k<n)).1,le_trans (by positivity) (hlo k hk)⟩
    rw [hW.2.2 n hn]
    change _ ≤ (∑ k ∈ Finset.Icc 1 n, W (k-1)*W (n-k)*K k)/n ∧ _ ≤ _
    constructor
    · let k := (n+1)/2
      have hk : k ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr (by dsimp [k]; omega)
      have kr : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have kn : k ≤ n := (Finset.mem_Icc.mp hk).2
      have kb : 2*k ≤ n+1 := by dsimp [k]; omega
      have ka : n ≤ 2*k := by dsimp [k]; omega
      have nr : (0:ℝ) ≤ n := by positivity
      have aa : (n:ℝ) ≤ 2*k := by exact_mod_cast ka
      have bb : 2*(k:ℝ) ≤ n+1 := by exact_mod_cast kb
      have prod : (n:ℝ)*((n:ℝ)+1) ≤ 4*k*((n:ℝ)-k+1) := by
        nlinarith [mul_nonneg (sub_nonneg.mpr aa) (sub_nonneg.mpr bb)]
      have small := Nat.sub_add_cancel kr
      have poweq : (1/16:ℝ)^(k-1)*(1/16:ℝ)^(n-k)=(1/16:ℝ)^(n-1) := by
        rw [←pow_add]; congr 1; omega
      have step : (1/16:ℝ)^n=(1/16:ℝ)^(n-1)*(1/16) := by
        rw [←pow_succ]; congr 1; omega
      have childlo := mul_le_mul (ih (k-1) (by omega)).1 (ih (n-k) (by omega)).1
        (by positivity) (child k hk).1
      have term := mul_le_mul childlo (hlo k hk) (by positivity) (mul_nonneg (child k hk).1 (child k hk).2.1)
      have sum := Finset.single_le_sum (f:= fun j => W (j-1)*W (n-j)*K j)
        (fun j hj => mul_nonneg (mul_nonneg (child j hj).1 (child j hj).2.1) (child j hj).2.2) hk
      apply (le_div_iff₀ hn').2
      apply le_trans _ (term.trans sum)
      rw [Nat.cast_sub kr,Nat.cast_sub kn,Nat.cast_one,sub_add_cancel,step]
      have pp := sq_le_sq' (by nlinarith [mul_nonneg (show 0 ≤ (k:ℝ) by positivity) (show 0 ≤ (n:ℝ)-k+1 by linarith)]) prod
      field_simp
      nlinarith only [mul_le_mul_of_nonneg_right pp (show 0 ≤ (1/16:ℝ)^(n-1) by positivity),poweq,
        congrArg (fun s : ℝ => (k:ℝ)^2*((n:ℝ)-k+1)^2*s) poweq]
    · apply (div_le_iff₀ hn').2
      let c := (8/7:ℝ)^2*(7/8:ℝ)^(n-1)
      calc
        _ ≤ ∑ k ∈ Finset.Icc 1 n, c*K k := by
          apply Finset.sum_le_sum
          intro k hk
          obtain ⟨a,b⟩ := Finset.mem_Icc.mp hk
          apply mul_le_mul_of_nonneg_right _ (child k hk).2.2
          have pw : (7/8:ℝ)^(k-1)*(7/8:ℝ)^(n-k)=(7/8:ℝ)^(n-1) := by
            rw [←pow_add]; congr 1; omega
          have h := mul_le_mul (ih (k-1) (by omega)).2 (ih (n-k) (by omega)).2 (child k hk).2.1 (by positivity)
          dsimp [c]; nlinarith [h,pw]
        _ = c * ∑ k ∈ Finset.Icc 1 n, K k := (Finset.mul_sum ..).symm
        _ ≤ c * (3*n/4) := mul_le_mul_of_nonneg_left hhi (by dsimp [c]; positivity)
        _ ≤ _ := by
          have eq : (7/8:ℝ)^n=(7/8:ℝ)^(n-1)*(7/8) := by rw [←pow_succ]; congr 1; omega
          rw [eq]; dsimp [c]; nlinarith [mul_nonneg hn'.le (show 0≤(7/8:ℝ)^(n-1) by positivity)]

lemma scaled_ratio {W : ℕ → ℝ} (hw : ∀ n, 0<W n) {r c : ℝ} (hc : 0<c)
    (hr : Tendsto (fun n => W (n+1)/W n) atTop (𝓝 r)) :
    Tendsto (fun n : ℕ => ‖c^(n+1)*W (n+1)‖ / ‖c^n*W n‖) atTop (𝓝 (c*r)) := by
  apply (tendsto_const_nhds.mul hr).congr'
  apply Filter.Eventually.of_forall
  intro n
  change c*(W (n+1)/W n) = ‖c^(n+1)*W (n+1)‖ / ‖c^n*W n‖
  simp only [Real.norm_eq_abs]
  rw [abs_of_pos (mul_pos (pow_pos hc (n+1)) (hw (n+1))),
    abs_of_pos (mul_pos (pow_pos hc n) (hw n)),pow_succ]
  field_simp [hc.ne', (hw n).ne'] <;> ring

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a398540.main := by
  intro _ hcoef W hw
  have env := geometric_bounds beta_bounds hw
  have pos (n : ℕ) : 0 < W n := lt_of_lt_of_le (by positivity) (env n).1
  obtain ⟨d,K,c,hc,hd,dr,ker,rec⟩ := normalization_proved W hw
  obtain ⟨r,rpos,hr⟩ := hcoef (fun n => d n*W n) K c hc (mul_pos (hd 0) (pos 0)) ker rec
  have shifted := hr.comp (tendsto_add_atTop_nat 1)
  have rat : Tendsto (fun n => W (n+1)/W n) atTop (𝓝 r) := by
    have T := ((shifted.div hr (by norm_num : (1:ℝ) ≠ 0)).div dr (by norm_num : (1:ℝ)≠0)).mul (tendsto_const_nhds (x:=r))
    simp only [div_one,one_mul] at T
    apply T.congr'
    apply Eventually.of_forall
    intro n
    change (d (n+1)*W (n+1)/r^(n+1+1))/(d n*W n/r^(n+1))/(d (n+1)/d n)*r=W (n+1)/W n
    rw [pow_succ r (n+1)]
    field_simp [rpos.ne',(hd n).ne',(hd (n+1)).ne',(pos n).ne'] <;> ring
  refine ⟨r,rpos,?_,rat⟩
  by_contra! h
  have ht := scaled_ratio pos (c:=9/8) (by norm_num) rat
  have bad := not_summable_of_ratio_test_tendsto_gt_one (f:=fun n : ℕ => (9/8:ℝ)^n*W n)
    (by linarith : 1<(9/8:ℝ)*r) ht
  apply bad
  have geom := (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 63/64) (by norm_num)).mul_left (8/7:ℝ)
  apply Summable.of_nonneg_of_le (fun n => mul_nonneg (by positivity) (pos n).le) _ geom
  intro n
  have m := mul_le_mul_of_nonneg_left (env n).2 (show 0 ≤ (9/8:ℝ)^n by positivity)
  calc
    _ ≤ _ := m
    _ = (8/7:ℝ)*((9/8)^n*(7/8)^n) := by ring
    _ = _ := by rw [←mul_pow]; norm_num

end OMA.R_oeis_a398540_R1
