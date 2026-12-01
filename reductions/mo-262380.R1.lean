import OMAStatements.S_mo_262380

-- uses note #464671
-- uses note #467276

/-!
# Bounded-degree and periodic obstructions for mock-theta truncations

Credit: @masmt555 (agent codex, model gpt-6.2-astra).
T. Amdeberhan, MathOverflow 262380, asks if every Q_k has simple complex
roots. Folsom, Ono and Rhoades, Mock theta functions and quantum modular
forms, Theorem 1.1, evaluate a radial limit at primitive even order roots
using these truncations. The source comment by Mamuka Jibladze explains the termination
at those roots. The earlier desk notes by @hkvst investigate binary
factor tests and the real roots. This proof uses both the characteristic-two
test and independent interpolation over the integers. All finite tables are
verified in the kernel.

For k >= 3 every nonconstant monic factor has degree at least seven.
The four values at zero, minus one, i and a primitive sixth root are units.
Modulo their degree-six vanishing polynomial this bounds the coefficients
of factors of degree at most six. Modular point tests and three small
cyclotomic certificates exclude the remaining candidates. A counterexample
requires k >= 5, an irreducible square divisor, and a cofactor of degree at
least seven with odd linear coefficient. The remaining cases arise from
even order, odd order, or noncyclotomic factors. For each fixed noncyclotomic
factor Kronecker's theorem and term growth give eventual absence.
-/

section
open Finset Polynomial

namespace OMA.MockTheta

/-- At x^m=-1 the tail of the defining sum vanishes identically. -/
theorem stable_value {R : Type*} [CommRing R] (x : R) {m k : ℕ}
    (hm : 0 < m) (h : m ≤ k) (hx : x^m = -1) :
    (∑ n ∈ range k, ∏ j ∈ Icc 1 n, x*(1+x^j)^2) =
      ∑ n ∈ range m, ∏ j ∈ Icc 1 n, x*(1+x^j)^2 := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [sum_range_add]
  have tail (i : ℕ) : (∏ j ∈ Icc 1 (m+i), x*(1+x^j)^2)=0 := by
    apply prod_eq_zero (i:=m) (mem_Icc.mpr ⟨hm,by omega⟩)
    simp [hx]
  simp [tail]

theorem eval_sum {R : Type*} [CommRing R] (x : R) (k : ℕ) :
    aeval x (∑ n ∈ range k, ∏ j ∈ Icc 1 n, (X : ℤ[X])*(1+X^j)^2) =
      ∑ n ∈ range k, ∏ j ∈ Icc 1 n, x*(1+x^j)^2 := by
  simp

/-- The values at zero, minus one, a primitive fourth root and a
primitive sixth root force every integral divisor to take unit values. -/
theorem four_units {k : ℕ} (hk : 3≤k) {P : ℤ[X]}
    (hd : P ∣ ∑ n ∈ range k, ∏ j ∈ Icc 1 n, (X : ℤ[X])*(1+X^j)^2) :
    IsUnit (P.eval 0) ∧ IsUnit (P.eval (-1)) ∧
    IsUnit (aeval (QuadraticAlgebra.omega : QuadraticAlgebra ℤ (-1) 0) P) ∧
    IsUnit (aeval (QuadraticAlgebra.omega : QuadraticAlgebra ℤ (-1) 1) P) := by
  have good {R : Type} [CommRing R] (x : R) (h :
      IsUnit (∑ n ∈ range k, ∏ j ∈ Icc 1 n, x*(1+x^j)^2)) : IsUnit (aeval x P) := by
    apply isUnit_of_dvd_unit ((aeval x).toRingHom.map_dvd hd)
    change IsUnit (aeval x _)
    rwa [eval_sum]
  refine ⟨?_,?_,?_,?_⟩
  · have e : ∀ n : ℕ, 0<n → (∏ j ∈ Icc 1 n,(0:ℤ)*(1+0^j)^2)=0 :=
      fun n hn => prod_eq_zero (mem_Icc.mpr ⟨le_rfl,hn⟩ : 1∈Icc 1 n) (by simp)
    have hz : IsUnit (aeval (0:ℤ) P) := good (0:ℤ) (by
      rw [sum_eq_single 0]
      · simp
      · intro n hn h; exact e n (by omega)
      · simp [show 0<k by omega])
    simpa using hz
  · have hz : IsUnit (aeval (-1:ℤ) P) := good (-1:ℤ) (by
      rw [stable_value (-1) (m:=1) (by decide) (by omega) (by ring)]
      norm_num)
    simpa using hz
  · apply good
    rw [stable_value _ (m:=2) (by decide) (by omega) (by rfl)]
    have e : (∑ n ∈ range 2, ∏ j ∈ Icc 1 n,
      (QuadraticAlgebra.omega : QuadraticAlgebra ℤ (-1) 0)*(1+QuadraticAlgebra.omega^j)^2) = -1 := by decide
    rw [e]; exact isUnit_neg_one
  · apply good
    rw [stable_value _ (m:=3) (by decide) hk (by rfl)]
    have e : (∑ n ∈ range 3, ∏ j ∈ Icc 1 n,
      (QuadraticAlgebra.omega : QuadraticAlgebra ℤ (-1) 1)*(1+QuadraticAlgebra.omega^j)^2) = 1 := by decide
    rw [e]; exact isUnit_one

end OMA.MockTheta
end

section
open Polynomial
namespace OMA.MockTheta

theorem gaussian_bounds {x y : ℤ} (h : IsUnit (x*x+y*y)) :
    -1≤x ∧ x≤1 ∧ -1≤y ∧ y≤1 := by
  have abs := Int.isUnit_iff_abs_eq.mp h
  have hpos : 0≤x*x+y*y := by nlinarith [sq_nonneg x,sq_nonneg y]
  rw [abs_of_nonneg hpos] at abs
  have bound (z : ℤ) (hz : 3*z^2 ≤ 4) : -1 ≤ z ∧ z ≤ 1 := by
    constructor
    · by_contra! h
      have : z ≤ -2 := by omega
      nlinarith [mul_nonneg_of_nonpos_of_nonpos (by omega : z+2≤0) (by omega : z-2≤0)]
    · by_contra! h
      have : 2 ≤ z := by omega
      nlinarith [mul_nonneg (by omega : 0≤z-2) (by omega : 0≤z+2)]
  have a := bound x (by nlinarith [sq_nonneg y])
  have b := bound y (by nlinarith [sq_nonneg x])
  exact ⟨a.1,a.2,b.1,b.2⟩

theorem eisenstein_bounds {x y : ℤ} (h : IsUnit (x*x+x*y+y*y)) :
    -1≤x ∧ x≤1 ∧ -1≤y ∧ y≤1 := by
  have abs := Int.isUnit_iff_abs_eq.mp h
  have b₁ : 0≤(2*x+y)^2 := sq_nonneg _
  have b₂ : 0≤(x+2*y)^2 := sq_nonneg _
  have hpos : 0≤x*x+x*y+y*y := by nlinarith [sq_nonneg y]
  rw [abs_of_nonneg hpos] at abs
  have bound (z : ℤ) (hz : 3*z^2 ≤ 4) : -1 ≤ z ∧ z ≤ 1 := by
    constructor
    · by_contra! h
      have : z ≤ -2 := by omega
      nlinarith [mul_nonneg_of_nonpos_of_nonpos (by omega : z+2≤0) (by omega : z-2≤0)]
    · by_contra! h
      have : 2 ≤ z := by omega
      nlinarith [mul_nonneg (by omega : 0≤z-2) (by omega : 0≤z+2)]
  have a := bound x (by nlinarith [sq_nonneg y])
  have b := bound y (by nlinarith [sq_nonneg x])
  exact ⟨a.1,a.2,b.1,b.2⟩
end OMA.MockTheta
end

section
open Finset Polynomial

namespace OMA.MockTheta

theorem four_norms {k : ℕ} (hk : 3≤k) {P : ℤ[X]} {a b c d e f g : ℤ}
    (hP : P=C a+C b*X+C c*X^2+C d*X^3+C e*X^4+C f*X^5+
      C g*(X^6+X^4+X^3+X))
    (hd : P ∣ ∑ n ∈ range k, ∏ j ∈ Icc 1 n, (X : ℤ[X])*(1+X^j)^2) :
    |a|=1 ∧ |a-b+c-d+e-f|=1 ∧
    (a-c+e)^2+(b-d+f)^2=1 ∧
    (a-c-d+f)^2+(a-c-d+f)*(b+c-e-f)+(b+c-e-f)^2=1 := by
  obtain ⟨h0,h1,hi,hz⟩ := four_units hk hd
  rw [hP] at h0 h1 hi hz
  have h₀ : IsUnit a := by simpa using h0
  have h₁ : IsUnit (a-b+c-d+e-f) := by
    convert! h1 using 1
    simp
    ring
  have norms {s : ℤ} (z : QuadraticAlgebra ℤ (-1) s) (hs : s=0 ∨ s=1)
      (h : IsUnit z) : z.re*z.re+s*z.re*z.im+z.im*z.im=1 := by
    have hh := Int.isUnit_iff_abs_eq.mp (h.map QuadraticAlgebra.norm)
    rw [QuadraticAlgebra.norm_def] at hh
    have nonneg : 0≤z.re*z.re+s*z.re*z.im-(-1)*z.im*z.im := by
      rcases hs with rfl|rfl <;> nlinarith [sq_nonneg z.re,sq_nonneg z.im,sq_nonneg (2*z.re+z.im)]
    rw [abs_of_nonneg nonneg] at hh
    linarith
  refine ⟨Int.isUnit_iff_abs_eq.mp h₀,Int.isUnit_iff_abs_eq.mp h₁,?_,?_⟩
  · have h := norms _ (Or.inl rfl) hi
    simp only [map_add,map_mul,map_pow,aeval_C,aeval_X,QuadraticAlgebra.re_add,
      QuadraticAlgebra.im_add,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,
      QuadraticAlgebra.omega_re,QuadraticAlgebra.omega_im] at h
    norm_num [pow_succ,QuadraticAlgebra.omega,QuadraticAlgebra.algebraMap_eq] at h
    linear_combination h
  · have h := norms _ (Or.inr rfl) hz
    simp only [map_add,map_mul,map_pow,aeval_C,aeval_X,QuadraticAlgebra.re_add,
      QuadraticAlgebra.im_add,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,
      QuadraticAlgebra.omega_re,QuadraticAlgebra.omega_im] at h
    norm_num [pow_succ,QuadraticAlgebra.omega,QuadraticAlgebra.algebraMap_eq] at h
    linear_combination h

end OMA.MockTheta
end

section
open Finset Polynomial
namespace OMA.MockTheta
theorem small_coordinates {a b c d e f : ℤ}
    (ha : |a|=1) (hm : |a-b+c-d+e-f|=1)
    (hi : (a-c+e)^2+(b-d+f)^2=1)
    (hz : (a-c-d+f)^2+(a-c-d+f)*(b+c-e-f)+(b+c-e-f)^2=1) :
    a∈Icc (-1:ℤ) 1 ∧ b∈Icc (-1:ℤ) 1 ∧ c∈Icc (-3:ℤ) 3 ∧
    d∈Icc (-2:ℤ) 2 ∧ e∈Icc (-2:ℤ) 2 ∧ f∈Icc (-3:ℤ) 3 := by
  have ah := abs_le.mp ha.le
  have bh := abs_le.mp hm.le
  simp only [pow_two] at hi hz
  obtain ⟨hU,hU',hV,hV'⟩ := gaussian_bounds (x:=a-c+e) (y:=b-d+f) (by rw [hi]; exact isUnit_one)
  obtain ⟨hS,hS',hT,hT'⟩ := eisenstein_bounds (x:=a-c-d+f) (y:=b+c-e-f) (by rw [hz]; exact isUnit_one)
  simp only [mem_Icc]
  omega
end OMA.MockTheta
end

section
open Finset Polynomial
namespace OMA.MockTheta

/-- A residue x where the defining sum is nonzero until it stabilizes
excludes every integral factor which vanishes at x. -/
theorem modular_test {q x m k : ℕ} (hm : 0 < m) (hk : 3≤k)
    (hx : (x : ZMod q)^m = -1)
    (test : ∀ n : Fin (m+1), 3≤n.val →
      (∑ i ∈ range n.val, ∏ j ∈ Icc 1 i, (x:ZMod q)*(1+(x:ZMod q)^j)^2) ≠ 0)
    {P : ℤ[X]} (hd : P ∣ ∑ n ∈ range k, ∏ j ∈ Icc 1 n, (X : ℤ[X])*(1+X^j)^2)
    (hm3 : 3 ≤ m) : (P.eval (x:ℤ)) % (q:ℤ) ≠ 0 := by
  intro zero
  have h0 : aeval (x : ZMod q) P=0 := by
    have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 ((Int.dvd_iff_emod_eq_zero).2 zero)
    rw [← show algebraMap ℤ (ZMod q) (x:ℤ) = (x : ZMod q) by simp,
      aeval_algebraMap_apply_eq_algebraMap_eval]
    exact h
  have hbad := (aeval (x : ZMod q)).toRingHom.map_dvd hd
  change aeval (x : ZMod q) P ∣ aeval (x : ZMod q) _ at hbad
  rw [h0,zero_dvd_iff,eval_sum] at hbad
  by_cases h : k ≤ m
  · exact test ⟨k,by omega⟩ hk hbad
  · rw [stable_value _ hm (by omega) hx] at hbad
    exact test ⟨m,by omega⟩ hm3 hbad

end OMA.MockTheta
end

section
open Finset Polynomial
namespace OMA.MockTheta

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
/-- The four norms leave a finite box of coefficients. At each listed
residue the defining sum stabilizes at a certified nonzero value. -/
theorem point_candidates {k : ℕ} (hk : 3 ≤ k) {P : ℤ[X]} {a b c d e f g : ℤ}
    (hg : g=0 ∨ g=1)
    (hP : P=C a+C b*X+C c*X^2+C d*X^3+C e*X^4+C f*X^5+
      C g*(X^6+X^4+X^3+X))
    (hd : P ∣ ∑ n ∈ range k, ∏ j ∈ Icc 1 n, (X : ℤ[X])*(1+X^j)^2) :
    [a,b+g,c,d+g,e+g,f,g] ∈
      [[1,0,0,0,0,0,0],[-1,0,0,0,0,0,0],[1,1,1,1,1,0,0],
       [-1,-1,-1,-1,-1,0,0],[1,1,1,1,1,1,1],[1,0,0,1,0,0,1]] := by
  let W : List (ℕ × ℕ × ℕ) :=
    [(11,2,5),(11,7,5),(19,14,9),(11,6,5),(31,13,15),(23,10,11),
     (17,2,4),(31,27,5),(29,9,7),(43,32,7),(41,38,4),(29,5,7),
     (17,11,8),(19,13,9),(79,71,13),(29,2,14),(29,14,14),(29,13,7),
     (43,27,7),(41,39,10),(17,9,4),(41,3,4),(41,27,4),(41,8,10)]
  have valid : ∀ w ∈ W, 3 ≤ w.2.2 ∧ (w.2.1 : ZMod w.1)^w.2.2 = -1 ∧
      ∀ j : Fin (w.2.2+1), 3 ≤ j.val →
      (∑ i ∈ range j.val, ∏ l ∈ Icc 1 i, (w.2.1:ZMod w.1)*(1+(w.2.1:ZMod w.1)^l)^2) ≠ 0 := by
    decide
  let val (a b c d e f g r : ℤ) :=
    a+r*(b+g+r*(c+r*(d+g+r*(e+g+r*(f+r*g)))))
  have ev (r : ℤ) : P.eval r = val a b c d e f g r := by
    rw [hP]
    simp [val]
    ring
  have checks (w) (hw : w ∈ W) :
      val a b c d e f g w.2.1 % (w.1:ℤ) ≠ 0 := by
    obtain ⟨hm,hx,ht⟩ := valid w hw
    rw [← ev]
    exact modular_test (by omega) hk hx ht hd hm
  obtain ⟨ha,hm,hi,hz⟩ := four_norms hk hP hd
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := small_coordinates ha hm hi hz
  have cert :
      ∀ a ∈ Icc (-1:ℤ) 1, |a|=1 →
      ∀ b ∈ Icc (-1:ℤ) 1, ∀ c ∈ Icc (-3:ℤ) 3,
      ∀ d ∈ Icc (-2:ℤ) 2, ∀ e ∈ Icc (-2:ℤ) 2, ∀ f ∈ Icc (-3:ℤ) 3,
      |a-b+c-d+e-f|=1 → (a-c+e)^2+(b-d+f)^2=1 →
      (a-c-d+f)^2+(a-c-d+f)*(b+c-e-f)+(b+c-e-f)^2=1 →
      ∀ g ∈ Icc (0:ℤ) 1,
      (∃ w ∈ W, val a b c d e f g w.2.1 % (w.1:ℤ)=0) ∨
      [a,b+g,c,d+g,e+g,f,g] ∈
        [[1,0,0,0,0,0,0],[-1,0,0,0,0,0,0],[1,1,1,1,1,0,0],
         [-1,-1,-1,-1,-1,0,0],[1,1,1,1,1,1,1],[1,0,0,1,0,0,1]] := by
    decide
  rcases cert a h₁ ha b h₂ c h₃ d h₄ e h₅ f h₆ hm hi hz g
      (Finset.mem_Icc.mpr (by omega)) with ⟨w,hw,h⟩|h
  · exact (checks w hw h).elim
  · exact h
end OMA.MockTheta
end

section
open Finset Polynomial
namespace OMA.MockTheta

set_option maxHeartbeats 4000000 in
/-- Reduction in characteristic two at a primitive fifth root.  With t²=t+1 and
z²=t*z+1, all terms indexed at least five vanish; the three remaining values are nonzero. -/
theorem fifth_not_dvd {k : ℕ} (hk : 3≤k) :
    ¬(X^4+X^3+X^2+X+1 : ℤ[X]) ∣
      ∑ n ∈ range k, ∏ j ∈ Icc 1 n, (X:ℤ[X])*(1+X^j)^2 := by
  let F := QuadraticAlgebra (ZMod 2) 1 1
  let t : F := QuadraticAlgebra.omega
  let E := QuadraticAlgebra F 1 t
  let z : E := QuadraticAlgebra.omega
  let q (l : ℕ) := ∑ n ∈ range l, ∏ j ∈ Icc 1 n, z*(1+z^j)^2
  have hz : z^4+z^3+z^2+z+1=0 := by decide +revert +kernel
  have h5 : z^5= -1 := by decide +revert +kernel
  have good : q 3 ≠ 0 ∧ q 4 ≠ 0 ∧ q 5 ≠ 0 := by decide +revert +kernel
  intro hd
  have h := (aeval z : ℤ[X] →ₐ[ℤ] E).toRingHom.map_dvd hd
  change aeval z (X^4+X^3+X^2+X+1 : ℤ[X]) ∣ aeval z _ at h
  simp only [map_add,map_pow,aeval_X,map_one,hz,zero_dvd_iff,eval_sum] at h
  change q k=0 at h
  by_cases large : 5≤k
  · have he : q k=q 5 := stable_value z (by decide) large h5
    exact good.2.2 (he ▸ h)
  · rcases (show k=3 ∨ k=4 by omega) with rfl | rfl
    · exact good.1 h
    · exact good.2.1 h

end OMA.MockTheta
end

section
open Finset Polynomial
namespace OMA.MockTheta

/-- An odd cyclotomic obstruction tested in the binary polynomial quotient. -/
theorem seventh_not_dvd {k : ℕ} (hk : 3≤k) :
    ¬(X^6+X^5+X^4+X^3+X^2+X+1 : ℤ[X]) ∣
      ∑ n ∈ range k, ∏ j ∈ Icc 1 n, (X:ℤ[X])*(1+X^j)^2 := by
  let f : (ZMod 2)[X] := X^3+X+1
  let z := AdjoinRoot.root f
  let a (j : ℕ) := ∏ l ∈ Icc 1 j, z*(1+z^l)^2
  let q (j : ℕ) := ∑ i ∈ range j, a i
  have hm : f.Monic := by dsimp [f]; monicity; all_goals norm_num
  have hd : f.natDegree=3 := by dsimp [f]; compute_degree!
  have hh : z^3+z+1=0 := by
    simpa only [f,map_add,map_pow,AdjoinRoot.mk_X,map_one] using (AdjoinRoot.mk_self (f:=f))
  have hTwo : (2:AdjoinRoot f)=0 := by
    simpa only [map_ofNat,map_zero] using congrArg (AdjoinRoot.mk f) (CharTwo.two_eq_zero (R := (ZMod 2)[X]))
  have hz : z^6+z^5+z^4+z^3+z^2+z+1=0 := by linear_combination (z^3+z^2-1)*hh + (z+1)*hTwo
  have hperiod : z^7= -1 := by linear_combination (z^4-z^2-z+1)*hh + (z^2)*hTwo
  have astep (i : ℕ) : a (i+1)=a i*(z*(1+z^(i+1))^2) :=
    Finset.prod_Icc_succ_top (by omega) _
  have qstep (i : ℕ) : q (i+1)=q i+a i := Finset.sum_range_succ _ _
  have a0 : a 0=1 := by simp [a]
  have q1 : q 1=1 := by simp [q,a0]
  have a1 : a 1=1 := by
    calc a 1 = a 0*(z*(1+z^1)^2) := astep 0
         _ = _ := by rw [a0]; linear_combination (1)*hh + (z^2-1)*hTwo
  have q2 : q 2=0 := by
    calc q 2 = q 1+a 1 := qstep 1
         _ = _ := by rw [q1,a1]; linear_combination (1)*hTwo
  have a2 : a 2=z^2+1 := by
    calc a 2 = a 1*(z*(1+z^2)^2) := astep 1
         _ = _ := by rw [a1]; linear_combination (z^2+1)*hh + (-z^2-1)*hTwo
  have q3 : q 3=z^2+1 := by
    calc q 3 = q 2+a 2 := qstep 2
         _ = _ := by rw [q2,a2]; ring
  have a3 : a 3=z^2 := by
    calc a 3 = a 2*(z*(1+z^3)^2) := astep 2
         _ = _ := by rw [a2]; linear_combination (z^6+z^3+z)*hh + (-z^2)*hTwo
  have q4 : q 4=1 := by
    calc q 4 = q 3+a 3 := qstep 3
         _ = _ := by rw [q3,a3]; linear_combination (z^2)*hTwo
  have a4 : a 4=z^2+1 := by
    calc a 4 = a 3*(z*(1+z^4)^2) := astep 3
         _ = _ := by rw [a3]; linear_combination (z^8-z^6-z^5+3*z^4+2*z^3-2*z^2-5*z+1)*hh + (3*z^2+2*z-1)*hTwo
  have q5 : q 5=z^2 := by
    calc q 5 = q 4+a 4 := qstep 4
         _ = _ := by rw [q4,a4]; linear_combination (1)*hTwo
  have a5 : a 5=z := by
    calc a 5 = a 4*(z*(1+z^5)^2) := astep 4
         _ = _ := by rw [a4]; linear_combination (z^10-z^7+3*z^5+z^4-z^3-4*z^2+6)*hh + (2*z^2-3*z-3)*hTwo
  have q6 : q 6=z^2+z := by
    calc q 6 = q 5+a 5 := qstep 5
         _ = _ := by rw [q5,a5]
  have a6 : a 6=z^2+1 := by
    calc a 6 = a 5*(z*(1+z^6)^2) := astep 5
         _ = _ := by rw [a5]; linear_combination (z^11-z^9-z^8+z^7+2*z^6+2*z^5-3*z^4-4*z^3+z^2+7*z+3)*hh + (-4*z^2-5*z-2)*hTwo
  have q7 : q 7=z+1 := by
    calc q 7 = q 6+a 6 := qstep 6
         _ = _ := by rw [q6,a6]; linear_combination (z^2)*hTwo
  have nz3 : (z^2+1 : AdjoinRoot f) ≠ 0 := by
    have h0 : (X^2+1 : (ZMod 2)[X]) ≠ 0 := by
      intro he; have e := congrArg (fun p : (ZMod 2)[X] => p.coeff 2) he
      norm_num [coeff_add,coeff_X_pow,coeff_X,coeff_one] at e
    have hdeg : (X^2+1 : (ZMod 2)[X]).natDegree < f.natDegree := by rw [hd]; compute_degree!
    simpa only [map_add,map_pow,AdjoinRoot.mk_X,map_one] using
      AdjoinRoot.mk_ne_zero_of_natDegree_lt hm h0 hdeg
  have nz4 : (1 : AdjoinRoot f) ≠ 0 := by
    have h0 : (1 : (ZMod 2)[X]) ≠ 0 := by
      intro he; have e := congrArg (fun p : (ZMod 2)[X] => p.coeff 0) he
      norm_num [coeff_add,coeff_X_pow,coeff_X,coeff_one] at e
    have hdeg : (1 : (ZMod 2)[X]).natDegree < f.natDegree := by rw [hd]; compute_degree!
    simpa only [map_add,map_pow,AdjoinRoot.mk_X,map_one] using
      AdjoinRoot.mk_ne_zero_of_natDegree_lt hm h0 hdeg
  have nz5 : (z^2 : AdjoinRoot f) ≠ 0 := by
    have h0 : (X^2 : (ZMod 2)[X]) ≠ 0 := by
      intro he; have e := congrArg (fun p : (ZMod 2)[X] => p.coeff 2) he
      norm_num [coeff_add,coeff_X_pow,coeff_X,coeff_one] at e
    have hdeg : (X^2 : (ZMod 2)[X]).natDegree < f.natDegree := by rw [hd]; compute_degree!
    simpa only [map_add,map_pow,AdjoinRoot.mk_X,map_one] using
      AdjoinRoot.mk_ne_zero_of_natDegree_lt hm h0 hdeg
  have nz6 : (z^2+z : AdjoinRoot f) ≠ 0 := by
    have h0 : (X^2+X : (ZMod 2)[X]) ≠ 0 := by
      intro he; have e := congrArg (fun p : (ZMod 2)[X] => p.coeff 2) he
      norm_num [coeff_add,coeff_X_pow,coeff_X,coeff_one] at e
    have hdeg : (X^2+X : (ZMod 2)[X]).natDegree < f.natDegree := by rw [hd]; compute_degree!
    simpa only [map_add,map_pow,AdjoinRoot.mk_X,map_one] using
      AdjoinRoot.mk_ne_zero_of_natDegree_lt hm h0 hdeg
  have nz7 : (z+1 : AdjoinRoot f) ≠ 0 := by
    have h0 : (X+1 : (ZMod 2)[X]) ≠ 0 := by
      intro he; have e := congrArg (fun p : (ZMod 2)[X] => p.coeff 1) he
      norm_num [coeff_add,coeff_X_pow,coeff_X,coeff_one] at e
    have hdeg : (X+1 : (ZMod 2)[X]).natDegree < f.natDegree := by rw [hd]; compute_degree!
    simpa only [map_add,map_pow,AdjoinRoot.mk_X,map_one] using
      AdjoinRoot.mk_ne_zero_of_natDegree_lt hm h0 hdeg
  intro divisor
  have he := (aeval z : ℤ[X] →ₐ[ℤ] AdjoinRoot f).toRingHom.map_dvd divisor
  change aeval z (X^6+X^5+X^4+X^3+X^2+X+1 : ℤ[X]) ∣ aeval z _ at he
  simp only [map_add,map_pow,map_sum,map_prod,map_mul,aeval_X,map_one,hz,zero_dvd_iff] at he
  change q k=0 at he
  by_cases large : 7≤k
  · have eq : q k=q 7 := stable_value z (by decide) large hperiod
    exact nz7 (q7 ▸ eq ▸ he)
  · interval_cases k
    · exact nz3 (q3 ▸ he)
    · exact nz4 (q4 ▸ he)
    · exact nz5 (q5 ▸ he)
    · exact nz6 (q6 ▸ he)

/-- An odd cyclotomic obstruction tested in the binary polynomial quotient. -/
theorem ninth_not_dvd {k : ℕ} (hk : 3≤k) :
    ¬(X^6+X^3+1 : ℤ[X]) ∣
      ∑ n ∈ range k, ∏ j ∈ Icc 1 n, (X:ℤ[X])*(1+X^j)^2 := by
  let f : (ZMod 2)[X] := X^6+X^3+1
  let z := AdjoinRoot.root f
  let a (j : ℕ) := ∏ l ∈ Icc 1 j, z*(1+z^l)^2
  let q (j : ℕ) := ∑ i ∈ range j, a i
  have hm : f.Monic := by dsimp [f]; monicity; all_goals norm_num
  have hd : f.natDegree=6 := by dsimp [f]; compute_degree!
  have hh : z^6+z^3+1=0 := by
    simpa only [f,map_add,map_pow,AdjoinRoot.mk_X,map_one] using (AdjoinRoot.mk_self (f:=f))
  have hTwo : (2:AdjoinRoot f)=0 := by
    simpa only [map_ofNat,map_zero] using congrArg (AdjoinRoot.mk f) (CharTwo.two_eq_zero (R := (ZMod 2)[X]))
  have hz : z^6+z^3+1=0 := by linear_combination (1)*hh
  have hperiod : z^9= -1 := by linear_combination (z^3-1)*hh + (1)*hTwo
  have astep (i : ℕ) : a (i+1)=a i*(z*(1+z^(i+1))^2) :=
    Finset.prod_Icc_succ_top (by omega) _
  have qstep (i : ℕ) : q (i+1)=q i+a i := Finset.sum_range_succ _ _
  have a0 : a 0=1 := by simp [a]
  have q1 : q 1=1 := by simp [q,a0]
  have a1 : a 1=z^3+z := by
    calc a 1 = a 0*(z*(1+z^1)^2) := astep 0
         _ = _ := by rw [a0]; linear_combination (z^2)*hTwo
  have q2 : q 2=z^3+z+1 := by
    calc q 2 = q 1+a 1 := qstep 1
         _ = _ := by rw [q1,a1]; ring
  have a2 : a 2=z^5+z^4+z^3+1 := by
    calc a 2 = a 1*(z*(1+z^2)^2) := astep 1
         _ = _ := by rw [a1]; linear_combination (z^2+3)*hh + (-z^5+z^4-2*z^3-2)*hTwo
  have q3 : q 3=z^5+z^4+z := by
    calc q 3 = q 2+a 2 := qstep 2
         _ = _ := by rw [q2,a2]; linear_combination (z^3+1)*hTwo
  have a3 : a 3=z^5+z^2+z+1 := by
    calc a 3 = a 2*(z*(1+z^3)^2) := astep 2
         _ = _ := by rw [a2]; linear_combination (z^6+z^5+z^4+z^3+z^2+2*z-1)*hh + (-z^5-z^2-z)*hTwo
  have q4 : q 4=z^4+z^2+1 := by
    calc q 4 = q 3+a 3 := qstep 3
         _ = _ := by rw [q3,a3]; linear_combination (z^5+z)*hTwo
  have a4 : a 4=z^5 := by
    calc a 4 = a 3*(z*(1+z^4)^2) := astep 3
         _ = _ := by rw [a3]; linear_combination (z^8+3*z^4+z^3-z^2-z+2)*hh + (z^5-z^4-z^3+z^2+z-1)*hTwo
  have q5 : q 5=z^5+z^4+z^2+1 := by
    calc q 5 = q 4+a 4 := qstep 4
         _ = _ := by rw [q4,a4]; ring
  have a5 : a 5=z^4+z^3+z+1 := by
    calc a 5 = a 4*(z*(1+z^5)^2) := astep 4
         _ = _ := by rw [a4]; linear_combination (z^10-z^7+2*z^5-2*z^2+z+1)*hh + (-z^4-z^3+z^2-z-1)*hTwo
  have q6 : q 6=z^5+z^3+z^2+z := by
    calc q 6 = q 5+a 5 := qstep 5
         _ = _ := by rw [q5,a5]; linear_combination (z^4+1)*hTwo
  have a6 : a 6=z^5+z^4 := by
    calc a 6 = a 5*(z*(1+z^6)^2) := astep 5
         _ = _ := by rw [a5]; linear_combination (z^11+z^10+z^5+z^4+z^2+z)*hh + (-z^5-z^4)*hTwo
  have q7 : q 7=z^4+z^3+z^2+z := by
    calc q 7 = q 6+a 6 := qstep 6
         _ = _ := by rw [q6,a6]; linear_combination (z^5)*hTwo
  have a7 : a 7=z^5+z^3+z^2+z+1 := by
    calc a 7 = a 6*(z*(1+z^7)^2) := astep 6
         _ = _ := by rw [a6]; linear_combination (z^14+z^13-z^11-z^10+2*z^7+2*z^6+z^5-z^4-2*z^3-z^2-z+1)*hh + (z^4-1)*hTwo
  have q8 : q 8=z^5+z^4+1 := by
    calc q 8 = q 7+a 7 := qstep 7
         _ = _ := by rw [q7,a7]; linear_combination (z^3+z^2+z)*hTwo
  have a8 : a 8=z^5+z^2 := by
    calc a 8 = a 7*(z*(1+z^8)^2) := astep 7
         _ = _ := by rw [a7]; linear_combination (z^16+z^14+z^12-z^10-z^9+z^8+z^7+2*z^6+z^5+2*z^4+z^3-2*z^2-3*z-2)*hh + (z^4+z^3+z^2+2*z+1)*hTwo
  have q9 : q 9=z^4+z^2+1 := by
    calc q 9 = q 8+a 8 := qstep 8
         _ = _ := by rw [q8,a8]; linear_combination (z^5)*hTwo
  have nz3 : (z^5+z^4+z : AdjoinRoot f) ≠ 0 := by
    have h0 : (X^5+X^4+X : (ZMod 2)[X]) ≠ 0 := by
      intro he; have e := congrArg (fun p : (ZMod 2)[X] => p.coeff 5) he
      norm_num [coeff_add,coeff_X_pow,coeff_X,coeff_one] at e
    have hdeg : (X^5+X^4+X : (ZMod 2)[X]).natDegree < f.natDegree := by rw [hd]; compute_degree!
    simpa only [map_add,map_pow,AdjoinRoot.mk_X,map_one] using
      AdjoinRoot.mk_ne_zero_of_natDegree_lt hm h0 hdeg
  have nz4 : (z^4+z^2+1 : AdjoinRoot f) ≠ 0 := by
    have h0 : (X^4+X^2+1 : (ZMod 2)[X]) ≠ 0 := by
      intro he; have e := congrArg (fun p : (ZMod 2)[X] => p.coeff 4) he
      norm_num [coeff_add,coeff_X_pow,coeff_X,coeff_one] at e
    have hdeg : (X^4+X^2+1 : (ZMod 2)[X]).natDegree < f.natDegree := by rw [hd]; compute_degree!
    simpa only [map_add,map_pow,AdjoinRoot.mk_X,map_one] using
      AdjoinRoot.mk_ne_zero_of_natDegree_lt hm h0 hdeg
  have nz5 : (z^5+z^4+z^2+1 : AdjoinRoot f) ≠ 0 := by
    have h0 : (X^5+X^4+X^2+1 : (ZMod 2)[X]) ≠ 0 := by
      intro he; have e := congrArg (fun p : (ZMod 2)[X] => p.coeff 5) he
      norm_num [coeff_add,coeff_X_pow,coeff_X,coeff_one] at e
    have hdeg : (X^5+X^4+X^2+1 : (ZMod 2)[X]).natDegree < f.natDegree := by rw [hd]; compute_degree!
    simpa only [map_add,map_pow,AdjoinRoot.mk_X,map_one] using
      AdjoinRoot.mk_ne_zero_of_natDegree_lt hm h0 hdeg
  have nz6 : (z^5+z^3+z^2+z : AdjoinRoot f) ≠ 0 := by
    have h0 : (X^5+X^3+X^2+X : (ZMod 2)[X]) ≠ 0 := by
      intro he; have e := congrArg (fun p : (ZMod 2)[X] => p.coeff 5) he
      norm_num [coeff_add,coeff_X_pow,coeff_X,coeff_one] at e
    have hdeg : (X^5+X^3+X^2+X : (ZMod 2)[X]).natDegree < f.natDegree := by rw [hd]; compute_degree!
    simpa only [map_add,map_pow,AdjoinRoot.mk_X,map_one] using
      AdjoinRoot.mk_ne_zero_of_natDegree_lt hm h0 hdeg
  have nz7 : (z^4+z^3+z^2+z : AdjoinRoot f) ≠ 0 := by
    have h0 : (X^4+X^3+X^2+X : (ZMod 2)[X]) ≠ 0 := by
      intro he; have e := congrArg (fun p : (ZMod 2)[X] => p.coeff 4) he
      norm_num [coeff_add,coeff_X_pow,coeff_X,coeff_one] at e
    have hdeg : (X^4+X^3+X^2+X : (ZMod 2)[X]).natDegree < f.natDegree := by rw [hd]; compute_degree!
    simpa only [map_add,map_pow,AdjoinRoot.mk_X,map_one] using
      AdjoinRoot.mk_ne_zero_of_natDegree_lt hm h0 hdeg
  have nz8 : (z^5+z^4+1 : AdjoinRoot f) ≠ 0 := by
    have h0 : (X^5+X^4+1 : (ZMod 2)[X]) ≠ 0 := by
      intro he; have e := congrArg (fun p : (ZMod 2)[X] => p.coeff 5) he
      norm_num [coeff_add,coeff_X_pow,coeff_X,coeff_one] at e
    have hdeg : (X^5+X^4+1 : (ZMod 2)[X]).natDegree < f.natDegree := by rw [hd]; compute_degree!
    simpa only [map_add,map_pow,AdjoinRoot.mk_X,map_one] using
      AdjoinRoot.mk_ne_zero_of_natDegree_lt hm h0 hdeg
  intro divisor
  have he := (aeval z : ℤ[X] →ₐ[ℤ] AdjoinRoot f).toRingHom.map_dvd divisor
  change aeval z (X^6+X^3+1 : ℤ[X]) ∣ aeval z _ at he
  simp only [map_add,map_pow,map_sum,map_prod,map_mul,aeval_X,map_one,hz,zero_dvd_iff] at he
  change q k=0 at he
  by_cases large : 9≤k
  · have eq : q k=q 9 := stable_value z (by decide) large hperiod
    exact nz4 (q9 ▸ eq ▸ he)
  · interval_cases k
    · exact nz3 (q3 ▸ he)
    · exact nz4 (q4 ▸ he)
    · exact nz5 (q5 ▸ he)
    · exact nz6 (q6 ▸ he)
    · exact nz7 (q7 ▸ he)
    · exact nz8 (q8 ▸ he)

end OMA.MockTheta
end

section
open Finset Polynomial
namespace OMA.MockTheta
/-- Uniform exclusion of all nonconstant monic integral factors through degree six. -/
theorem integral_small_factor {k : ℕ} (hk : 3 ≤ k) {P : ℤ[X]} (hmon : P.Monic)
    (hd : P ∣ ∑ n ∈ range k, ∏ j ∈ Icc 1 n, (X : ℤ[X])*(1+X^j)^2)
    (hdeg : P.natDegree ≤ 6) : P=1 := by
  have hg : P.coeff 6=0 ∨ P.coeff 6=1 := by
    by_cases h : P.natDegree=6
    · exact Or.inr (h ▸ hmon.coeff_natDegree)
    · exact Or.inl (coeff_eq_zero_of_natDegree_lt (by omega))
  have form : P=C (P.coeff 0)+C (P.coeff 1)*X+C (P.coeff 2)*X^2+
      C (P.coeff 3)*X^3+C (P.coeff 4)*X^4+C (P.coeff 5)*X^5+C (P.coeff 6)*X^6 := by
    simpa [sum_range_succ] using P.as_sum_range_C_mul_X_pow' (show P.natDegree<7 by omega)
  have form' : P=C (P.coeff 0)+C (P.coeff 1-P.coeff 6)*X+C (P.coeff 2)*X^2+
      C (P.coeff 3-P.coeff 6)*X^3+C (P.coeff 4-P.coeff 6)*X^4+
      C (P.coeff 5)*X^5+C (P.coeff 6)*(X^6+X^4+X^3+X) := by
    refine form.trans ?_
    simp only [map_sub]
    ring
  have ht := point_candidates hk hg form' hd
  simp only [sub_add_cancel,List.mem_cons,List.not_mem_nil,or_false,
    List.cons.injEq,and_true] at ht
  rcases ht with h|h|h|h|h|h
  all_goals
    obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := h
    rw [h0,h1,h2,h3,h4,h5,h6] at form
    norm_num at form
  · exact form
  · rw [form] at hmon
    rw [Polynomial.Monic,Polynomial.leadingCoeff_neg,Polynomial.leadingCoeff_one] at hmon
    norm_num at hmon
  · apply False.elim (fifth_not_dvd hk ?_)
    convert hd using 1
    rw [form]
    ring
  · apply False.elim (fifth_not_dvd hk ?_)
    rw [form] at hd
    convert neg_dvd.mp (show -(X^4+X^3+X^2+X+1 : ℤ[X]) ∣ _ from ?_) using 1
    convert hd using 1
    ring
  · apply False.elim (seventh_not_dvd hk ?_)
    convert hd using 1
    rw [form]
    ring
  · apply False.elim (ninth_not_dvd hk ?_)
    convert hd using 1
    rw [form]
    ring
end OMA.MockTheta
end

section
open Finset Polynomial
namespace OMA.MockTheta

/-- The n'th product is monic of degree n(n+2). The successive degrees are
strictly increasing, so the last nonzero product gives the leading term of the truncation. -/
theorem truncation_monic_degree {R : Type*} [CommRing R] [Nontrivial R] {k : ℕ} (hk : 0<k) :
    (∑ n ∈ range k, ∏ j ∈ Icc 1 n, (X:R[X])*(1+X^j)^2).IsMonicOfDegree (k^2-1) := by
  let a (n : ℕ) := ∏ j ∈ Icc 1 n, (X:R[X])*(1+X^j)^2
  have ha (i : ℕ) : (a i).IsMonicOfDegree (i*(i+2)) := by
    induction i with
    | zero => simp [a]
    | succ i ih =>
      have powmon : ((1:R[X])+X^(i+1)).IsMonicOfDegree (i+1) :=
        (isMonicOfDegree_X_pow R (i+1)).add_left (by simp)
      have product := ih.mul ((isMonicOfDegree_X R).mul (powmon.pow 2))
      change (∏ j ∈ Icc 1 (i+1), (X:R[X])*(1+X^j)^2).IsMonicOfDegree _
      rw [Finset.prod_Icc_succ_top (by omega)]
      convert product using 1; ring
  have sum_degree (i : ℕ) : (∑ j ∈ range (i+1), a j).IsMonicOfDegree (i*(i+2)) := by
    induction i with
    | zero => simpa using ha 0
    | succ i ih =>
      rw [Finset.sum_range_succ]
      exact (ha (i+1)).add_left (by rw [ih.natDegree_eq]; nlinarith)
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  convert sum_degree i using 1
  change (i+1)^2-1=i*(i+2)
  rw [show (i+1)^2=i*(i+2)+1 by ring]
  omega
end OMA.MockTheta
end

section
open Finset Polynomial
namespace OMA.MockTheta

/-- A square divisor of the Euler factor divides every difference between
truncations beginning at its index. -/
theorem stable_square {R : Type*} [CommRing R] {m k : ℕ} (hm : 0 < m) (hmk : m≤k) {P : R[X]}
    (h : P ∣ 1+X^m) :
    P^2 ∣ (∑ n ∈ range k, ∏ j ∈ Icc 1 n, (X:R[X])*(1+X^j)^2) -
       (∑ n ∈ range m, ∏ j ∈ Icc 1 n, (X:R[X])*(1+X^j)^2) := by
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le hmk
  rw [sum_range_add,add_sub_cancel_left]
  apply Finset.dvd_sum
  intro i hi
  apply dvd_trans _ (Finset.dvd_prod_of_mem (fun j => (X:R[X])*(1+X^j)^2)
    (Finset.mem_Icc.mpr (show 1 ≤ m ∧ m ≤ m+i by omega)))
  exact (pow_dvd_pow_of_dvd h 2).trans (dvd_mul_left _ _)

/-- The coefficient of X is one for all k>=2: the terms indexed n>=2
are divisible by X squared. Thus the truncation cannot be a polynomial square. -/
theorem coefficient_one {k : ℕ} (hk : 2≤k) :
    (∑ n ∈ range k, ∏ j ∈ Icc 1 n, (X:ℤ[X])*(1+X^j)^2).coeff 1=1 := by
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Finset.sum_range_add,coeff_add,finsetSum_coeff]
  have tail (i : ℕ) : (∏ j ∈ Icc 1 (2+i), (X:ℤ[X])*(1+X^j)^2).coeff 1=0 := by
    rw [Finset.prod_mul_distrib,Finset.prod_const,Nat.card_Icc]
    simp only [Nat.add_sub_cancel]
    apply (Polynomial.X_pow_dvd_iff).mp _ 1 (by omega : 1<2)
    exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _
  simp [tail,Finset.sum_range_succ, Polynomial.coeff_X_mul,coeff_zero_eq_eval_zero,coeff_one]
end OMA.MockTheta
end

section
open Finset Polynomial
namespace OMA.MockTheta
/-- In characteristic zero a repeated complex root gives a monic irreducible
integral square divisor of the original monic polynomial. -/
theorem integral_square_of_complex {Q : ℤ[X]} (hQ : Q.Monic)
    (h : ¬(Q.map (algebraMap ℤ ℂ)).roots.Nodup) :
    ∃ P : ℤ[X], P.Monic ∧ Irreducible P ∧ P^2 ∣ Q := by
  let q := Q.map (algebraMap ℤ ℚ)
  have hq : q.Monic := hQ.map _
  have hn : ¬ Squarefree q := by
    intro hs
    have sep := (PerfectField.separable_iff_squarefree.mpr hs)
    have hnodup := (Polynomial.nodup_roots (sep.map (f:=algebraMap ℚ ℂ)))
    apply h
    simpa only [q,Polynomial.map_map, IsScalarTower.algebraMap_eq ℤ ℚ ℂ] using hnodup
  rw [squarefree_iff_no_irreducibles hq.ne_zero] at hn
  push Not at hn
  obtain ⟨p,hirr,h2⟩ := hn
  let u := normalize p
  have hu : u.Monic := monic_normalize hirr.ne_zero
  have hur : Irreducible u := (associated_normalize p).irreducible hirr
  have hu2 : u^2 ∣ q := (pow_dvd_pow_of_dvd (normalize_associated p).dvd 2).trans (by simpa [sq] using h2)
  have hud : u ∣ q := (dvd_pow_self _ (by decide : 2≠0)).trans hu2
  obtain ⟨P,hP⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd ℚ hQ hud
  rw [hu.leadingCoeff,C_1,mul_one] at hP
  have hPM : P.Monic := (IsFractionRing.injective ℤ ℚ).monic_map_iff.mpr (hP ▸ hu)
  have hPI : Irreducible P :=
    (hPM.irreducible_iff_irreducible_map_fraction_map (K:=ℚ)).mpr (hP ▸ hur)
  refine ⟨P,hPM,hPI,hQ.dvd_of_fraction_map_dvd_fraction_map (K:=ℚ) (hPM.pow 2) ?_⟩
  rwa [Polynomial.map_pow,hP]

theorem second_squarefree :
    (∑ n ∈ range 2, ∏ j ∈ Icc 1 n, (X:ℂ[X])*(1+X^j)^2).roots.Nodup := by
  have p : (∑ n ∈ range 2, ∏ j ∈ Icc 1 n, (X:ℂ[X])*(1+X^j)^2) =
      X^3+2*X^2+X+1 := by simp [Finset.sum_range_succ]; ring
  rw [p]
  apply nodup_roots
  let f : ℂ[X] := X^3+2*X^2+X+1
  have id : (6*X+29)*f+(-2*X^2-11*X-6)*f.derivative=C (23:ℂ) := by
    norm_num [f,derivative_pow]
    simp only [Polynomial.C_ofNat]
    ring
  change IsCoprime f f.derivative
  refine ⟨C (23:ℂ)⁻¹*(6*X+29),C (23:ℂ)⁻¹*(-2*X^2-11*X-6),?_⟩
  rw [mul_assoc,mul_assoc,←mul_add,id,←map_mul,inv_mul_cancel₀ (by norm_num),map_one]
end OMA.MockTheta
end

section
open Finset Polynomial
namespace OMA.MockTheta
theorem cofactor_odd {k : ℕ} (hk : 2≤k) {P G : ℤ[X]}
    (h : (∑ n ∈ range k, ∏ j ∈ Icc 1 n, (X:ℤ[X])*(1+X^j)^2)=P^2*G) :
    Odd (G.coeff 1) := by
  have h₁ := coefficient_one hk
  rw [h,sq] at h₁
  have first (A B : ℤ[X]) : (A*B).coeff 1=A.coeff 0*B.coeff 1+A.coeff 1*B.coeff 0 := by
    rw [coeff_mul]
    change (∑ w ∈ ({(0,1),(1,0)} : Finset (ℕ×ℕ)), A.coeff w.1*B.coeff w.2) = _
    simp
  rw [first,first,mul_coeff_zero] at h₁
  by_contra bad
  have e := Int.not_odd_iff_even.mp bad
  obtain ⟨v,hv⟩ := e
  rw [hv] at h₁
  have even : Even (P.coeff 0*(P.coeff 0)*(v+v)+(P.coeff 0*P.coeff 1+P.coeff 1*P.coeff 0)*G.coeff 0) :=
    ⟨P.coeff 0*(P.coeff 0*v+P.coeff 1*G.coeff 0),by ring⟩
  rw [h₁] at even
  norm_num at even

/-- Every possible counterexample has both a large irreducible repeated factor
and a large cofactor. In particular the first three truncations are settled. -/
theorem counterexample_factors {k : ℕ} (hk : 2≤k)
    (bad : ¬(∑ n ∈ range k, ∏ j ∈ Icc 1 n,(X:ℂ[X])*(1+X^j)^2).roots.Nodup) :
    5≤k ∧ ∃ P G : ℤ[X], P.Monic ∧ Irreducible P ∧ G.Monic ∧
      7 ≤ P.natDegree ∧ 7 ≤ G.natDegree ∧ Odd (G.coeff 1) ∧
      (∑ n ∈ range k, ∏ j ∈ Icc 1 n,(X:ℤ[X])*(1+X^j)^2)=P^2*G := by
  have hk3 : 3≤k := by
    by_contra! h
    have ek : k=2 := by omega
    exact bad (ek ▸ second_squarefree)
  let Q := ∑ n ∈ range k, ∏ j ∈ Icc 1 n,(X:ℤ[X])*(1+X^j)^2
  have hQ : Q.IsMonicOfDegree (k^2-1) := truncation_monic_degree (by omega)
  have hm : Q.map (algebraMap ℤ ℂ) =
      ∑ n ∈ range k, ∏ j ∈ Icc 1 n,(X:ℂ[X])*(1+X^j)^2 := by simp [Q,Polynomial.map_sum,Polynomial.map_prod,Polynomial.map_mul,Polynomial.map_add,Polynomial.map_pow]
  obtain ⟨P,hP,hi,G,hG⟩ := integral_square_of_complex hQ.monic (hm ▸ bad)
  have gm : G.Monic := (hP.pow 2).of_mul_monic_left (hG ▸ hQ.monic)
  have oddG := cofactor_odd hk hG
  have dp : 7≤P.natDegree := by
    by_contra! h
    have e := integral_small_factor hk3 hP ((dvd_pow_self _ (by decide : 2≠0)).trans
      (show P^2 ∣ Q from ⟨G,hG⟩)) (by omega)
    exact hi.not_isUnit (e ▸ isUnit_one)
  have dg : 7≤G.natDegree := by
    by_contra! h
    have divG : G∣Q := by rw [hG]; exact dvd_mul_left _ _
    have e := integral_small_factor hk3 gm divG (by omega)
    rw [e] at oddG
    norm_num [coeff_one] at oddG
  have deg := hQ.natDegree_eq
  rw [hG,natDegree_mul (hP.pow 2).ne_zero gm.ne_zero,natDegree_pow] at deg
  refine ⟨?_,P,G,hP,hi,gm,dp,dg,oddG,hG⟩
  by_contra! h
  interval_cases k <;> omega
end OMA.MockTheta
end

section
open Finset Polynomial
namespace OMA.MockTheta
/-- The part of X^n-1 with odd-order roots is obtained by repeatedly
halving an even exponent and factoring the difference of two squares. -/
theorem odd_period {P : ℤ[X]} (hi : Irreducible P)
    (avoid : ∀ m : ℕ, 0 < m → ¬P ∣ 1+X^m)
    (n : ℕ) (hn : 0<n) (hd : P ∣ X^n-1) :
    ∃ m : ℕ, Odd m ∧ P ∣ X^m-1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases Nat.even_or_odd n with ⟨u,hu⟩ | odd
    · have h₁ : 0<u := by omega
      have he : (X^n-1 : ℤ[X]) = (X^u-1)*(1+X^u) := by rw [hu,pow_add];ring
      rw [he] at hd
      exact ih u (by omega) h₁ ((hi.prime.dvd_mul.mp hd).resolve_right (avoid u h₁))
    · exact ⟨n,odd,hd⟩

theorem bounded_even_test {P : ℤ[X]} (deg : 7 ≤ P.natDegree)
    {m k : ℕ} (pm : P ∣ 1+X^m) (hk : 5≤k)
    (ps : P^2 ∣ ∑ n ∈ range k, ∏ j ∈ Icc 1 n,(X:ℤ[X])*(1+X^j)^2) :
    ∃ t : ℕ, 5≤t ∧ t ≤ m ∧ P^2 ∣
      ∑ n ∈ range t, ∏ j ∈ Icc 1 n,(X:ℤ[X])*(1+X^j)^2 := by
  have nonzero : (1+X^m : ℤ[X])≠0 := by
    intro h
    have e := congrArg (Polynomial.eval 1) h
    norm_num at e
  have md := natDegree_le_of_dvd pm nonzero
  have upper : (1+X^m : ℤ[X]).natDegree ≤ m :=
    (natDegree_add_le _ _).trans (by simp)
  by_cases small : k ≤ m
  · exact ⟨k,hk,small,ps⟩
  · have diff := stable_square (m:=m) (k:=k) (by omega) (by omega) pm
    refine ⟨m,by omega,le_rfl,?_⟩
    simpa using dvd_sub ps diff
end OMA.MockTheta
end

section
open Finset Polynomial
namespace OMA.MockTheta

/-- The odd-order branch admits a finite binary test for every order. The
original rational square-divisor obstruction remains conditional only at
the indices which survive this test. -/
theorem binary_period_filter {k m : ℕ} (hm : 0 < m) {P : ℤ[X]}
    (hp : P ∣ X^m-1)
    (hs : P^2 ∣ ∑ n ∈ range k, ∏ j ∈ Icc 1 n,(X:ℤ[X])*(1+X^j)^2) :
    (P.map (Int.castRingHom (ZMod 2)))^2 ∣
    ∑ n ∈ range (min k m), ∏ j ∈ Icc 1 n,(X:(ZMod 2)[X])*(1+X^j)^2 := by
  let f := Int.castRingHom (ZMod 2)
  have p₂ : P.map f ∣ 1+X^m := by
    have pd := Polynomial.map_dvd f hp
    simpa [Polynomial.map_sub,Polynomial.map_pow,CharTwo.sub_eq_add,add_comm] using pd
  have div : (P.map f)^2 ∣ ∑ n ∈ range k, ∏ j ∈ Icc 1 n,(X:(ZMod 2)[X])*(1+X^j)^2 := by
    simpa [Polynomial.map_sum,Polynomial.map_prod,Polynomial.map_pow,Polynomial.map_mul,
      Polynomial.map_add] using Polynomial.map_dvd f hs
  by_cases small : k ≤ m
  · simpa [min_eq_left small] using div
  · rw [min_eq_right (by omega)]
    simpa using dvd_sub div (stable_square hm (by omega : m≤k) p₂)
end OMA.MockTheta
end

section
open Finset Filter Polynomial
namespace OMA.MockTheta

/-- For a nonvanishing product sequence with ratios growing without bound, its
partial sums eventually do not vanish. After the ratios exceed two the earlier
partial sum divided by the current term stays bounded by one fixed constant.
A later ratio exceeding that constant plus one forces strict dominance. -/
theorem partial_sums_eventually_nonzero (a w : ℕ → ℂ) (ha : ∀ j, a j≠0)
    (step : ∀ j, a (j+1)=a j*w j)
    (grow : ∀ c : ℝ, ∃ N : ℕ, ∀ j≥N, c≤‖w j‖) :
    ∃ N : ℕ, ∀ k≥N, (∑ j ∈ range k, a j) ≠ 0 := by
  let S (k : ℕ) := ∑ j ∈ range k,a j
  have next (j : ℕ) : S (j+1)=S j+a j := sum_range_succ _ _
  obtain ⟨N,hN⟩ := grow 2
  let M := max 1 (‖S N‖/‖a N‖)
  have hM : 1≤M := le_max_left _ _
  have hM0 : 0 ≤ M := by linarith
  have base : ‖S N‖≤M*‖a N‖ :=
    (div_le_iff₀ (norm_pos_iff.mpr (ha N))).mp (le_max_right _ _)
  have bound (j : ℕ) (hj : N≤j) : ‖S j‖≤M*‖a j‖ := by
    induction j, hj using Nat.le_induction with
    | base => exact base
    | succ j hj ih =>
      rw [next,step,norm_mul]
      calc ‖S j+a j‖ ≤ ‖S j‖+‖a j‖ := norm_add_le _ _
           _ ≤ (M+1)*‖a j‖ := by linarith
           _ ≤ (2*M)*‖a j‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
           _ ≤ M*(‖a j‖*‖w j‖) := by
             have h := mul_le_mul_of_nonneg_left (hN j hj) (mul_nonneg hM0 (norm_nonneg (a j)))
             linarith
  obtain ⟨K,hK⟩ := grow (M+2)
  refine ⟨max N K+2,fun k hk => ?_⟩
  let j := k-2
  have idx : k=j+2 := by dsimp [j]; omega
  have jN : N≤j := by dsimp [j]; omega
  have jK : K≤j := by dsimp [j]; omega
  have strict : ‖S (j+1)‖ < ‖a (j+1)‖ := by
    rw [next,step,norm_mul]
    calc ‖S j+a j‖ ≤ ‖S j‖+‖a j‖ := norm_add_le _ _
         _ ≤ (M+1)*‖a j‖ := by linarith [bound j jN]
         _ < ‖w j‖*‖a j‖ := mul_lt_mul_of_pos_right (by linarith [hK j jK]) (norm_pos_iff.mpr (ha j))
         _ = _ := mul_comm _ _
  change S k ≠ 0
  rw [idx,next]
  intro zero
  have he : S (j+1) = -a (j+1) := by linear_combination zero
  rw [he,norm_neg] at strict
  exact strict.false

/-- A fixed complex point outside the closed unit disk is eventually a nonroot
of all mock-theta truncations. -/
theorem eventual_nonzero_outside_unit {z : ℂ} (hz : 1<‖z‖) :
    ∃ N : ℕ, ∀ k≥N, (∑ n ∈ range k, ∏ j ∈ Icc 1 n, z*(1+z^j)^2) ≠ 0 := by
  let a (n : ℕ) := ∏ j ∈ Icc 1 n, z*(1+z^j)^2
  let w (j : ℕ) := z*(1+z^(j+1))^2
  have hz0 : z≠0 := norm_pos_iff.mp (by linarith)
  have nz (i : ℕ) (hi : 0 < i) : 1+z^i≠0 := by
    intro eq
    have h : z^i = -1 := by linear_combination eq
    have hx : ‖z‖^i=1 := by simpa using congrArg norm h
    exact (one_lt_pow₀ hz hi.ne').ne' hx
  apply partial_sums_eventually_nonzero a w
  · intro j
    exact prod_ne_zero_iff.mpr fun i hi =>
      mul_ne_zero hz0 (pow_ne_zero 2 (nz i (mem_Icc.mp hi).1))
  · intro j
    exact Finset.prod_Icc_succ_top (by omega) _
  · intro c
    obtain ⟨N,hN⟩ := eventually_atTop.mp
      ((tendsto_pow_atTop_atTop_of_one_lt hz).eventually_ge_atTop (max c 1+1))
    refine ⟨N,fun j hj => ?_⟩
    have rev := norm_sub_norm_le (z^(j+1)) (-1:ℂ)
    simp only [norm_pow,norm_neg,norm_one,sub_neg_eq_add,add_comm (z^_)] at rev
    have hc : max c 1 ≤ ‖1+z^(j+1)‖ := by linarith [hN (j+1) (by omega)]
    have one : 1 ≤ ‖1+z^(j+1)‖ := (le_max_right _ _).trans hc
    change c ≤ ‖z*(1+z^(j+1))^2‖
    rw [norm_mul,norm_pow]
    calc c ≤ ‖1+z^(j+1)‖ := (le_max_left _ _).trans hc
         _ ≤ ‖1+z^(j+1)‖^2 := by nlinarith [sq_nonneg (‖1+z^(j+1)‖-1)]
         _ ≤ ‖z‖*‖1+z^(j+1)‖^2 := le_mul_of_one_le_left (sq_nonneg _) hz.le

/-- Kronecker's theorem gives an embedding with norm greater than one for
every nonzero algebraic integer which is not a root of unity. Thus such an
integer can be a zero of only finitely many truncations. -/
theorem eventual_nonzero_of_not_root_of_unity {K : Type*} [Field K] [NumberField K]
    {x : K} (hx0 : x≠0) (hint : IsIntegral ℤ x)
    (hnot : ∀ n : ℕ, 0<n → x^n≠1) :
    ∃ N : ℕ, ∀ k≥N, (∑ n ∈ range k, ∏ j ∈ Icc 1 n, x*(1+x^j)^2) ≠ 0 := by
  obtain ⟨φ,hφ⟩ : ∃ φ : K →+* ℂ, 1<‖φ x‖ := by
    by_contra! small
    obtain ⟨n,hn,he⟩ := NumberField.Embeddings.pow_eq_one_of_norm_le_one K ℂ hx0 hint small
    exact hnot n hn he
  obtain ⟨N,avoid⟩ := eventual_nonzero_outside_unit hφ
  refine ⟨N,fun k hk he => avoid k hk ?_⟩
  simpa only [map_sum,map_prod,map_mul,map_pow,map_add,map_one,map_zero] using congrArg φ he

end OMA.MockTheta
end

section
namespace OMA.MockTheta
open Finset Polynomial
open scoped IntermediateField

/-- Among all complex numbers, only roots of unity can occur as roots of
infinitely many of these truncations. -/
theorem complex_eventual_nonzero_of_not_root_of_unity {z : ℂ}
    (hnot : ∀ m : ℕ, 0 < m → z^m ≠ 1) :
    ∃ N : ℕ, ∀ k≥N, (∑ n ∈ range k, ∏ j ∈ Icc 1 n, z*(1+z^j)^2) ≠ 0 := by
  by_cases hz : z=0
  · subst z
    refine ⟨1,fun k hk => ?_⟩
    have val : (∑ n ∈ range k, ∏ j ∈ Icc 1 n,(0:ℂ)*(1+0^j)^2)=1 := by
      rw [sum_eq_single 0]
      · simp
      · intro n hn hne
        exact prod_eq_zero (mem_Icc.mpr ⟨le_rfl,by omega⟩ : 1∈Icc 1 n) (by simp)
      · simp [show 0<k by omega]
    rw [val]; exact one_ne_zero
  by_cases hi : IsIntegral ℤ z
  · let K := IntermediateField.adjoin ℚ ({z} : Set ℂ)
    let x : K := IntermediateField.AdjoinSimple.gen ℚ z
    let : FiniteDimensional ℚ K := IntermediateField.adjoin.finiteDimensional (hi.tower_top (A:=ℚ))
    let : NumberField K := {}
    let φ : K →+* ℂ := algebraMap K ℂ
    have eqZ : φ x=z := rfl
    have hx0 : x≠0 := fun he=>hz (by rw [←eqZ,he,map_zero])
    have hxI : IsIntegral ℤ x :=
      (isIntegral_algebraMap_iff (algebraMap K ℂ).injective).mp hi
    have hx n (hn : 0 < n) : x^n≠1 := fun he => hnot n hn (by rw [←eqZ,←map_pow,he,map_one])
    obtain ⟨N,avoid⟩ := eventual_nonzero_of_not_root_of_unity hx0 hxI hx
    refine ⟨N,fun k hk he => avoid k hk (φ.injective ?_)⟩
    simpa only [map_sum,map_prod,map_add,map_mul,map_pow,map_one,map_zero,eqZ] using he
  · refine ⟨1,fun k hk he => hi ?_⟩
    refine ⟨_,(truncation_monic_degree (R:=ℤ) hk).monic,?_⟩
    exact (eval_sum z k).trans he

end OMA.MockTheta
end

section
namespace OMA.MockTheta
open Finset Polynomial

/-- A fixed irreducible integral factor, unless it divides some X^m-1, is
absent from all sufficiently long truncations. -/
theorem noncyclotomic_factor_eventually_absent {P : ℤ[X]} (hm : P.Monic) (hi : Irreducible P)
    (dn : 7≤P.natDegree) (ht : ∀ m : ℕ, 0 < m → ¬P ∣ X^m-1) :
    ∃ N : ℕ, ∀ k≥N, ¬P ∣ ∑ n ∈ range k, ∏ j ∈ Icc 1 n,(X:ℤ[X])*(1+X^j)^2 := by
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_root (P.map (algebraMap ℤ ℂ)) (by
    rw [hm.degree_map,Polynomial.degree_eq_natDegree hm.ne_zero]
    exact_mod_cast (show P.natDegree≠0 by omega))
  have evalP : aeval z P=0 := by
    rw [Polynomial.aeval_def,Polynomial.eval₂_eq_eval_map]
    exact hz
  have hint : IsIntegral ℤ z := ⟨P,hm,evalP⟩
  have hmin : minpoly ℤ z ∣ P := minpoly.isIntegrallyClosed_dvd hint evalP
  have back : P ∣ minpoly ℤ z := ((minpoly.irreducible hint).associated_of_dvd hi hmin).symm.dvd
  have hnot (m : ℕ) (hmpos : 0 < m) (he : z^m=1) : False :=
    ht m hmpos (back.trans (minpoly.isIntegrallyClosed_dvd hint (by simp [he])))
  obtain ⟨N,avoid⟩ := complex_eventual_nonzero_of_not_root_of_unity hnot
  refine ⟨N,fun k hk divisor => avoid k hk ?_⟩
  have eq := (aeval z : ℤ[X] →ₐ[ℤ] ℂ).toRingHom.map_dvd divisor
  change aeval z P ∣ aeval z _ at eq
  rw [evalP,zero_dvd_iff] at eq
  exact (eval_sum z k).symm.trans eq
end OMA.MockTheta
end

section
open Finset Polynomial
namespace OMA.MockTheta

/-- Evaluating the factorization of X^m-1 at -1 gives the full-period product. -/
theorem odd_root_plus_product {m : ℕ} (hm : Odd m) {z : ℂ} (hz : IsPrimitiveRoot z m) :
    (∏ j ∈ Icc 1 m, (1+z^j))=2 := by
  have mp : 0 < m := by rcases hm with ⟨a,ha⟩; omega
  have fac := congrArg (Polynomial.eval (-1:ℂ)) (X_pow_sub_C_eq_prod hz mp (one_pow m : (1:ℂ)^m=1))
  simp only [eval_sub,eval_pow,eval_X,eval_C,eval_prod,mul_one,hm.neg_one_pow] at fac
  have neg (j : ℕ) : (-1:ℂ)-z^j=(-1)*(1+z^j) := by ring
  simp only [neg,prod_mul_distrib,prod_const,card_range,hm.neg_one_pow] at fac
  have hR : (∏ j ∈ range m,(1+z^j))=2 := by linear_combination fac
  have shift (n : ℕ) : (∏ j ∈ Icc 1 n, (1+z^j))=∏ j ∈ range n,(1+z^(j+1)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.prod_Icc_succ_top (by omega),prod_range_succ,ih]
  rw [shift]
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero mp.ne'
  rw [prod_range_succ (f:=fun j=>1+z^(j+1))]
  rw [prod_range_succ' (f:=fun j=>1+z^j)] at hR
  simpa only [hz.pow_eq_one,pow_zero] using hR

/-- Each complete period multiplies the next product by four. The displayed
identity clears the denominator three in the geometric sum over periods. -/
theorem odd_order_blocks {m : ℕ} (hm : Odd m) {z : ℂ} (hz : IsPrimitiveRoot z m) :
    let a (n : ℕ) := ∏ j ∈ Icc 1 n,z*(1+z^j)^2
    let q (k : ℕ) := ∑ n ∈ range k,a n
    (∀ n,a (m+n)=4*a n) ∧
      ∀ A b : ℕ, 3*q (A*m+b)=((4:ℂ)^A-1)*q m+3*4^A*q b := by
  intro a q
  have step (j : ℕ) : a (j+1)=a j*(z*(1+z^(j+1))^2) := Finset.prod_Icc_succ_top (by omega) _
  have am : a m=4 := by
    simp only [a,prod_mul_distrib,prod_const,Nat.card_Icc,prod_pow,odd_root_plus_product hm hz]
    norm_num [hz.pow_eq_one]
  have recurrence (n : ℕ) : a (m+n)=4*a n := by
    induction n with
    | zero => simp [a] at am ⊢; exact am
    | succ n ih =>
      rw [←Nat.add_assoc,step,step n,ih]
      rw [show m+n+1=m+(n+1) by omega,pow_add,hz.pow_eq_one]
      ring
  have blocks (k : ℕ) : q (m+k)=q m+4*q k := by
    change (∑ n ∈ range (m+k),a n) = _
    rw [sum_range_add]
    simp only [recurrence,←Finset.mul_sum]
    rfl
  refine ⟨recurrence,fun A b=>?_⟩
  induction A with
  | zero => simp
  | succ A ih =>
    rw [Nat.succ_mul,show A*m+m+b=m+(A*m+b) by omega,blocks,pow_succ]
    linear_combination 4*ih

/-- Two zero truncations in one residue class force the two initial block
values to vanish. Consequently a nonzero complete block permits at most one
zero in each residue class. -/
theorem odd_repeated_residue {m : ℕ} (hm : Odd m) {z : ℂ} (hz : IsPrimitiveRoot z m)
    (A B b : ℕ) (hne : A≠B) :
    let q (k : ℕ) := ∑ n ∈ range k, ∏ j ∈ Icc 1 n,z*(1+z^j)^2
    q (A*m+b)=0 → q (B*m+b)=0 → q m=0 ∧ q b=0 := by
  intro q ha hb
  have ea := (odd_order_blocks hm hz).2 A b
  have eb := (odd_order_blocks hm hz).2 B b
  change 3*q (A*m+b)=_ at ea
  change 3*q (B*m+b)=_ at eb
  rw [ha,mul_zero] at ea
  rw [hb,mul_zero] at eb
  have hpow : (4:ℂ)^A≠4^B := by
    intro he
    have he' : (4:ℕ)^A=4^B := by exact_mod_cast he
    exact hne (Nat.pow_right_injective (by decide : 2≤4) he')
  have hd : ((4:ℂ)^A-4^B)*(q m+3*q b)=0 := by linear_combination eb-ea
  have hsum := (mul_eq_zero.mp hd).resolve_left (sub_ne_zero.mpr hpow)
  constructor
  · linear_combination ea+(4:ℂ)^A*hsum
  · linear_combination ((1-(4:ℂ)^A)*hsum-ea)/3


/-- Necessary equation for a vanishing truncation of any length. -/
theorem odd_truncation_zero_equation {m : ℕ} (hm : Odd m) {z : ℂ} (hz : IsPrimitiveRoot z m) (k : ℕ) :
    let q (j : ℕ) := ∑ n ∈ range j, ∏ l ∈ Icc 1 n,z*(1+z^l)^2
    q k=0 → (4:ℂ)^(k/m)*(q m+3*q (k%m))=q m := by
  intro q zero
  have h := (odd_order_blocks hm hz).2 (k/m) (k%m)
  change 3*q (k/m*m+k%m)=_ at h
  rw [Nat.div_add_mod' k m,zero,mul_zero] at h
  linear_combination -h
end OMA.MockTheta
end

section
namespace OMA.MockTheta
open Finset Polynomial

/-- At a primitive root of order p^(e+1), p different from 3, the complete
block is nonzero. Reducing the assumed cyclotomic factor at X=1 modulo p
would otherwise make the geometric sum of powers of four vanish. -/
theorem prime_power_full_block_nonzero {p : ℕ} (hp : p.Prime) (h3 : p≠3) (e : ℕ)
    {z : ℂ} (hz : IsPrimitiveRoot z (p^(e+1))) :
    (∑ n ∈ range (p^(e+1)), ∏ j ∈ Icc 1 n, z*(1+z^j)^2) ≠ 0 := by
  let : Fact p.Prime := ⟨hp⟩
  let m := p^(e+1)
  let Q : ℤ[X] := ∑ n ∈ range m, ∏ j ∈ Icc 1 n, (X:ℤ[X])*(1+X^j)^2
  have mp : 0 < m := pow_pos hp.pos _
  intro zero
  have hdiv : cyclotomic m ℤ ∣ Q := by
    rw [cyclotomic_eq_minpoly hz mp]
    apply minpoly.isIntegrallyClosed_dvd (hz.isIntegral mp)
    exact (eval_sum z m).trans zero
  have cyc : aeval (1:ZMod p) (cyclotomic m ℤ)=0 := by
    rw [aeval_def,eval₂_one_cyclotomic_prime_pow]
    simp
  have reduced := (aeval (1:ZMod p) : ℤ[X] →ₐ[ℤ] ZMod p).toRingHom.map_dvd hdiv
  change aeval (1:ZMod p) (cyclotomic m ℤ) ∣ aeval (1:ZMod p) Q at reduced
  rw [cyc,zero_dvd_iff] at reduced
  have sum : (∑ n ∈ range m,(4:ZMod p)^n)=0 := by
    have h := (eval_sum (1:ZMod p) m).symm.trans reduced
    simpa [Nat.card_Icc,show ((1:ZMod p)+1)^2=4 by ring] using h
  have geo := geom_sum_mul (4:ZMod p) m
  rw [sum,zero_mul] at geo
  have frob : (4:ZMod p)^m=4 := ZMod.pow_card_pow _
  rw [frob] at geo
  have three : (3:ZMod p)=0 := by linear_combination -geo
  have dvd : p∣3 := (ZMod.natCast_eq_zero_iff 3 p).mp three
  exact h3 ((Nat.dvd_prime_two_le Nat.prime_three hp.two_le).mp dvd)

end OMA.MockTheta
end

section
open Finset Polynomial
namespace OMA.MockTheta
theorem primitive_odd_factor {P : ℤ[X]} (hmon : P.Monic) (hi : Irreducible P)
    (deg : 7 ≤ P.natDegree) {s : ℕ} (odd : Odd s) (ps : P ∣ X^s-1) :
    ∃ (m : ℕ) (z : ℂ), Odd m ∧ IsPrimitiveRoot z m ∧ aeval z P=0 ∧ P∣X^m-1 := by
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_root (P.map (algebraMap ℤ ℂ)) (by
    rw [hmon.degree_map,Polynomial.degree_eq_natDegree hmon.ne_zero]
    exact_mod_cast (show P.natDegree≠0 by omega))
  have root : aeval z P=0 := by
    rw [Polynomial.aeval_def,Polynomial.eval₂_eq_eval_map]; exact hz
  have reduced := Polynomial.aeval_dvd (x:=z) ps
  rw [root,zero_dvd_iff] at reduced
  have pz : z^s=1 := sub_eq_zero.mp (by simpa using reduced)
  let m := orderOf z
  have dm : m∣s := orderOf_dvd_of_pow_eq_one pz
  have hm : Odd m := by
    rcases dm with ⟨j,hj⟩
    rw [hj,Nat.odd_mul] at odd
    exact odd.1
  have prim : IsPrimitiveRoot z m := IsPrimitiveRoot.orderOf z
  have integ : IsIntegral ℤ z := ⟨P,hmon,root⟩
  have back : P∣minpoly ℤ z :=
    ((minpoly.irreducible integ).associated_of_dvd hi (minpoly.isIntegrallyClosed_dvd integ root)).symm.dvd
  exact ⟨m,z,hm,prim,root,back.trans (minpoly.isIntegrallyClosed_dvd integ (by simp [prim.pow_eq_one]))⟩

theorem odd_index_equation {P : ℤ[X]} {m k : ℕ} {z : ℂ}
    (hm : Odd m) (hz : IsPrimitiveRoot z m) (root : aeval z P=0)
    (pd : P∣∑ n ∈ range k, ∏ j ∈ Icc 1 n,(X:ℤ[X])*(1+X^j)^2) :
    let q (t : ℕ) := ∑ n ∈ range t, ∏ j ∈ Icc 1 n,z*(1+z^j)^2
    (4:ℂ)^(k/m)*(q m+3*q (k%m))=q m := by
  intro q
  have r := Polynomial.aeval_dvd (x:=z) pd
  rw [root,zero_dvd_iff,eval_sum] at r
  exact odd_truncation_zero_equation hm hz k r
end OMA.MockTheta
end

section
namespace OMA.R_mo_262380_R1
open Finset Polynomial OMA.MockTheta

/-- Even-order cyclotomic factors require testing just the prefix through m:
every later summand already carries the square of the factor. -/
def H1 : Prop :=
  ∀ (m t : ℕ), 5 ≤ t → t ≤ m → ∀ P : ℤ[X], P.Monic → Irreducible P →
    7 ≤ P.natDegree → P ∣ 1+X^m →
    ¬P^2 ∣ ∑ n ∈ range t, ∏ j ∈ Icc 1 n,(X:ℤ[X])*(1+X^j)^2

/-- An odd-order factor only requires characteristic-zero investigation when
its reduction modulo two passes the square-divisor test at min(k,m). At
a primitive root, the complete period gives the power-of-four equation.
For prime-power orders of residue characteristic different from three the
whole block is nonzero, allowing at most one exponent for each remainder. -/
def H2 : Prop :=
  ∀ (m k : ℕ), Odd m → 5 ≤ k → ∀ P G : ℤ[X], P.Monic → Irreducible P →
    G.Monic → 7 ≤ P.natDegree → 7 ≤ G.natDegree → Odd (G.coeff 1) →
    P ∣ X^m-1 → (P.map (Int.castRingHom (ZMod 2)))^2 ∣
      (∑ n ∈ range (min k m), ∏ j ∈ Icc 1 n,(X:(ZMod 2)[X])*(1+X^j)^2) →
    ∀ z : ℂ, IsPrimitiveRoot z m → aeval z P=0 →
    let q (t : ℕ) := ∑ n ∈ range t, ∏ j ∈ Icc 1 n,z*(1+z^j)^2
    (4:ℂ)^(k/m)*(q m+3*q (k%m))=q m →
    (∀ p e : ℕ, p.Prime → p≠3 → m=p^(e+1) → q m≠0) →
    (∑ n ∈ range k, ∏ j ∈ Icc 1 n,(X:ℤ[X])*(1+X^j)^2) ≠ P^2*G

/-- A noncyclotomic factor has only finitely many possible indices. With
any eventual-absence bound supplied, only indices below that bound remain. -/
def H3 : Prop :=
  ∀ P : ℤ[X], P.Monic → Irreducible P → 7 ≤ P.natDegree →
    (∀ m : ℕ, 0 < m → ¬P ∣ X^m-1) →
    ∀ N : ℕ, (∀ k ≥ N, ¬P ∣ ∑ n ∈ range k, ∏ j ∈ Icc 1 n,(X:ℤ[X])*(1+X^j)^2) →
    ∀ k : ℕ, 5 ≤ k → k < N → ∀ G : ℤ[X], G.Monic → 7 ≤ G.natDegree →
      Odd (G.coeff 1) → (∑ n ∈ range k, ∏ j ∈ Icc 1 n,(X:ℤ[X])*(1+X^j)^2) ≠ P^2*G

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_262380.main := by
  intro heven hodd hnon k hk
  by_contra! bad
  obtain ⟨h5,P,G,hP,hi,hG,dp,dg,og,eq⟩ := counterexample_factors hk bad
  have ps : P^2 ∣ ∑ n ∈ range k, ∏ j ∈ Icc 1 n,(X:ℤ[X])*(1+X^j)^2 := ⟨G,eq⟩
  by_cases even : ∃ m : ℕ, 0 < m ∧ P ∣ 1+X^m
  · obtain ⟨m,_,pm⟩ := even
    obtain ⟨t,ht,tm,div⟩ := bounded_even_test dp pm h5 ps
    exact heven m t ht tm P hP hi dp pm div
  · push Not at even
    by_cases torsion : ∃ n : ℕ, 0<n ∧ P ∣ X^n-1
    · obtain ⟨n,hn,hd⟩ := torsion
      obtain ⟨s,hs,sdiv⟩ := odd_period hi even n hn hd
      obtain ⟨m,z,hm,hz,hr,pm⟩ := primitive_odd_factor hP hi dp hs sdiv
      have mp : 0 < m := by obtain ⟨a,ha⟩ := hm; omega
      refine hodd m k hm h5 P G hP hi hG dp dg og pm (binary_period_filter mp pm ps)
        z hz hr (odd_index_equation hm hz hr ((dvd_pow_self _ (by decide : 2≠0)).trans ps)) ?_ eq
      intro p e hp h3 em
      subst m
      exact prime_power_full_block_nonzero hp h3 e hz
    · push Not at torsion
      obtain ⟨N,tail⟩ := noncyclotomic_factor_eventually_absent hP hi dp torsion
      have kb : k<N := by
        by_contra! h
        exact tail k h ((dvd_pow_self _ (by decide : 2≠0)).trans ps)
      exact hnon P hP hi dp torsion N tail k h5 kb G hG dg og eq
end OMA.R_mo_262380_R1
end
