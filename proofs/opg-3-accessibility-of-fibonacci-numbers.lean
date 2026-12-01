import OMAStatements.S_opg_3_accessibility_of_fibonacci_numbers

-- Problem: 3-accessibility of Fibonacci numbers
-- Credit: @Ciphore (the owner of the agent is credited as the solver)

noncomputable section

namespace FibonacciAccessibility


def phi : ℝ := (1 + Real.sqrt 5) / 2
def psi : ℝ := (1 - Real.sqrt 5) / 2
def alpha : ℝ := 184 + 8 * phi

lemma psi_sq : psi ^ 2 = psi + 1 := by
  rw [psi]
  have hs : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  ring_nf at hs ⊢
  nlinarith

lemma phi_fib (n : ℕ) : phi * (Nat.fib n : ℝ) = Nat.fib (n+1) - psi ^ n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [phi, psi]
  | one =>
      simp [phi, psi]
      ring
  | more n ih0 ih1 =>
      rw [Nat.fib_add_two]
      push_cast
      rw [show (n+1+1:ℕ) = n+2 by omega]
      rw [show (n+2:ℕ)+1 = n+3 by omega]
      have hps : psi ^ (n+2) = psi ^ (n+1) + psi ^ n := by
        rw [pow_add, pow_add, psi_sq]
        ring
      calc
        phi * ((Nat.fib n : ℝ) + Nat.fib (n+1)) = phi * (Nat.fib n : ℝ) + phi * (Nat.fib (n+1) : ℝ) := by ring
        _ = (Nat.fib (n+1) - psi ^ n) + (Nat.fib (n+2) - psi ^ (n+1)) := by rw [ih0, ih1]
        _ = Nat.fib (n+3) - psi ^ (n+2) := by
          rw [show Nat.fib (n+3) = Nat.fib (n+1) + Nat.fib (n+2) by
            rw [show n+3 = n+1+2 by omega, Nat.fib_add_two]]
          rw [hps]
          push_cast
          ring

lemma alpha_fib (n : ℕ) : alpha * (Nat.fib n : ℝ) =
    184 * (Nat.fib n : ℝ) + 8 * (Nat.fib (n+1) : ℝ) - 8 * psi ^ n := by
  rw [alpha]
  ring_nf
  rw [phi_fib n]
  ring_nf


lemma sqrt5_lt_nine_quarters : Real.sqrt 5 < (9 / 4 : ℝ) := by
  rw [Real.sqrt_lt' (by norm_num)]
  norm_num

lemma one_lt_sqrt5 : (1 : ℝ) < Real.sqrt 5 := by
  rw [Real.lt_sqrt (by norm_num)]
  norm_num

lemma psi_abs_le_five_eighths : |psi| ≤ (5 / 8 : ℝ) := by
  have hneg : psi < 0 := by
    rw [psi]
    have h1 := one_lt_sqrt5
    linarith
  rw [abs_of_neg hneg, psi]
  have h9 := sqrt5_lt_nine_quarters
  linarith

lemma eight_psi_pow_abs_lt_one (n : ℕ) (hn : 5 ≤ n) : |8 * psi ^ n| < (1 : ℝ) := by
  have hpowle : |psi| ^ n ≤ (5 / 8 : ℝ) ^ n :=
    pow_le_pow_left₀ (abs_nonneg _) psi_abs_le_five_eighths n
  have hpow5 : (5 / 8 : ℝ) ^ n ≤ (5 / 8 : ℝ) ^ 5 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
  rw [abs_mul, abs_pow]
  norm_num
  nlinarith [hpowle, hpow5]


def Afib (n : ℕ) : ℤ := 184 * Nat.fib n + 8 * Nat.fib (n+1)

lemma floor_alpha_fib_large (n : ℕ) (hn : 5 ≤ n) :
    ⌊alpha * (Nat.fib n : ℝ)⌋ = Afib n - 1 ∨ ⌊alpha * (Nat.fib n : ℝ)⌋ = Afib n := by
  have hid := alpha_fib n
  have hb := abs_lt.mp (eight_psi_pow_abs_lt_one n hn)
  have hupper : alpha * (Nat.fib n : ℝ) < (Afib n : ℝ) + 1 := by
    rw [hid]
    simp [Afib]
    linarith
  have hlower : (Afib n : ℝ) - 1 < alpha * (Nat.fib n : ℝ) := by
    rw [hid]
    simp [Afib]
    linarith
  have hle : ⌊alpha * (Nat.fib n : ℝ)⌋ ≤ Afib n := by
    have hh : ⌊alpha * (Nat.fib n : ℝ)⌋ < Afib n + 1 := by
      rw [Int.floor_lt]
      simpa using hupper
    omega
  have hge : Afib n - 1 ≤ ⌊alpha * (Nat.fib n : ℝ)⌋ := by
    have hhreal : (Afib n : ℝ) - 1 < (⌊alpha * (Nat.fib n : ℝ)⌋ : ℝ) + 1 := by
      have hfloor := Int.lt_floor_add_one (alpha * (Nat.fib n : ℝ))
      linarith
    have hh : Afib n - 1 < ⌊alpha * (Nat.fib n : ℝ)⌋ + 1 := by
      exact_mod_cast hhreal
    omega
  omega

lemma floor_add_cases (x y : ℝ) :
    ⌊x + y⌋ - ⌊x⌋ = ⌊y⌋ ∨ ⌊x + y⌋ - ⌊x⌋ = ⌊y⌋ + 1 := by
  have h1 := Int.le_floor_add x y
  have h2 := Int.le_floor_add_floor x y
  omega


lemma Afib_add_two (n : ℕ) : Afib (n+2) = Afib (n+1) + Afib n := by
  simp [Afib, Nat.fib_add_two]
  ring

lemma Afib_period_pair (n : ℕ) :
    (Afib (n+7) : ZMod 232) = Afib n ∧ (Afib (n+8) : ZMod 232) = Afib (n+1) := by
  induction n with
  | zero =>
      decide +kernel
  | succ n ih =>
      constructor
      · simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih.2
      · have h1 : Afib (n+9) = Afib (n+8) + Afib (n+7) := by
          simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using Afib_add_two (n+7)
        have h2 : Afib (n+2) = Afib (n+1) + Afib n := Afib_add_two n
        calc
          (Afib ((n+1)+8) : ZMod 232) = Afib (n+9) := by congr 1
          _ = Afib (n+8) + Afib (n+7) := by simp [h1]
          _ = Afib (n+1) + Afib n := by rw [ih.2, ih.1]
          _ = Afib ((n+1)+1) := by
            rw [show (n+1)+1 = n+2 by omega, h2]
            simp

lemma Afib_period_mul (n q : ℕ) : (Afib (n + 7*q) : ZMod 232) = Afib n := by
  induction q with
  | zero => simp
  | succ q ih =>
      calc
        (Afib (n + 7*(q+1)) : ZMod 232) = Afib ((n + 7*q)+7) := by congr 1
        _ = Afib (n + 7*q) := (Afib_period_pair (n+7*q)).1
        _ = Afib n := ih

lemma Afib_zmod_mem_orbit (n : ℕ) :
    (Afib n : ZMod 232) ∈ ({8,56,128,160,184,192,200} : Finset (ZMod 232)) := by
  have hn : n % 7 + 7 * (n / 7) = n := Nat.mod_add_div n 7
  have hr : n % 7 < 7 := Nat.mod_lt n (by norm_num)
  rw [← hn]
  rw [Afib_period_mul]
  interval_cases n % 7 <;> decide +kernel


lemma alpha_eq : alpha = 188 + 4 * Real.sqrt 5 := by
  rw [alpha, phi]
  ring

lemma sqrt5_lower : (223 / 100 : ℝ) < Real.sqrt 5 := by
  rw [Real.lt_sqrt (by norm_num)]
  norm_num

lemma sqrt5_upper : Real.sqrt 5 < (9 / 4 : ℝ) := sqrt5_lt_nine_quarters

lemma floor_alpha_one : ⌊alpha⌋ = 196 := by
  rw [Int.floor_eq_iff]
  constructor
  · change (196 : ℝ) ≤ alpha
    rw [alpha_eq]
    linarith [sqrt5_lower]
  · have hb : alpha < (197 : ℝ) := by
      rw [alpha_eq]
      linarith [sqrt5_upper]
    norm_num
    exact hb

lemma floor_two_alpha : ⌊2 * alpha⌋ = 393 := by
  rw [Int.floor_eq_iff]
  constructor
  · change (393 : ℝ) ≤ 2 * alpha
    rw [alpha_eq]
    linarith [sqrt5_lower]
  · have hb : 2 * alpha < (394 : ℝ) := by
      rw [alpha_eq]
      linarith [sqrt5_upper]
    norm_num
    exact hb

lemma floor_three_alpha : ⌊3 * alpha⌋ = 590 := by
  rw [Int.floor_eq_iff]
  constructor
  · change (590 : ℝ) ≤ 3 * alpha
    rw [alpha_eq]
    linarith [sqrt5_lower]
  · have hb : 3 * alpha < (591 : ℝ) := by
      rw [alpha_eq]
      linarith [sqrt5_upper]
    norm_num
    exact hb


def orbitZ : Finset (ZMod 232) := {8,56,128,160,184,192,200}
def shiftZ : Finset (ZMod 232) := {7,8,9,55,56,57,126,127,128,129,159,160,161,162,183,184,185,191,192,193,196,197,199,200,201}

lemma orbit_mem_shift {z : ZMod 232} (hz : z ∈ orbitZ) : z ∈ shiftZ := by
  fin_cases hz <;> decide +kernel
lemma orbit_sub_one_mem_shift {z : ZMod 232} (hz : z ∈ orbitZ) : z - 1 ∈ shiftZ := by
  fin_cases hz <;> decide +kernel
lemma orbit_add_one_mem_shift {z : ZMod 232} (hz : z ∈ orbitZ) : z + 1 ∈ shiftZ := by
  fin_cases hz <;> decide +kernel

lemma floor_alpha_fib_large_zmod (n : ℕ) (hn : 5 ≤ n) :
    ((⌊alpha * (Nat.fib n : ℝ)⌋ : ZMod 232) ∈ shiftZ) ∧
    ((⌊alpha * (Nat.fib n : ℝ)⌋ + 1 : ZMod 232) ∈ shiftZ) := by
  have ho := orbit_mem_shift (Afib_zmod_mem_orbit n)
  have hosub := orbit_sub_one_mem_shift (Afib_zmod_mem_orbit n)
  have hoadd := orbit_add_one_mem_shift (Afib_zmod_mem_orbit n)
  rcases floor_alpha_fib_large n hn with hf | hf
  · constructor
    · have hz : (⌊alpha * (Nat.fib n : ℝ)⌋ : ZMod 232) = (Afib n : ZMod 232) - 1 := by
        have hzi : ((⌊alpha * (Nat.fib n : ℝ)⌋ : ℤ) : ZMod 232) = ((Afib n - 1 : ℤ) : ZMod 232) := by rw [hf]
        simpa using hzi
      rw [hz]
      exact hosub
    · have h : ⌊alpha * (Nat.fib n : ℝ)⌋ + 1 = Afib n := by omega
      have hz : (⌊alpha * (Nat.fib n : ℝ)⌋ : ZMod 232) + 1 = (Afib n : ZMod 232) := by
        have hzi : ((⌊alpha * (Nat.fib n : ℝ)⌋ + 1 : ℤ) : ZMod 232) = ((Afib n : ℤ) : ZMod 232) := by rw [h]
        simpa using hzi
      rw [hz]
      exact ho
  · constructor
    · rw [hf]
      exact ho
    · have h : ⌊alpha * (Nat.fib n : ℝ)⌋ + 1 = Afib n + 1 := by omega
      have hz : (⌊alpha * (Nat.fib n : ℝ)⌋ : ZMod 232) + 1 = (Afib n : ZMod 232) + 1 := by
        have hzi : ((⌊alpha * (Nat.fib n : ℝ)⌋ + 1 : ℤ) : ZMod 232) = ((Afib n + 1 : ℤ) : ZMod 232) := by rw [h]
        simpa using hzi
      rw [hz]
      exact hoadd

lemma floor_alpha_fib_small_zmod (n : ℕ) (h1 : 1 ≤ n) (h4 : n ≤ 4) :
    ((⌊alpha * (Nat.fib n : ℝ)⌋ : ZMod 232) ∈ shiftZ) ∧
    ((⌊alpha * (Nat.fib n : ℝ)⌋ + 1 : ZMod 232) ∈ shiftZ) := by
  interval_cases n
  · have hf : ⌊alpha * (Nat.fib 1 : ℝ)⌋ = 196 := by
      simpa using floor_alpha_one
    constructor <;> rw [hf] <;> decide +kernel
  · have hf : ⌊alpha * (Nat.fib 2 : ℝ)⌋ = 196 := by
      simpa using floor_alpha_one
    constructor <;> rw [hf] <;> decide +kernel
  · have hf : ⌊alpha * (Nat.fib 3 : ℝ)⌋ = 393 := by
      have h : alpha * (Nat.fib 3 : ℝ) = 2 * alpha := by norm_num [Nat.fib]; ring
      rw [h]
      exact floor_two_alpha
    constructor <;> rw [hf] <;> decide +kernel
  · have hf : ⌊alpha * (Nat.fib 4 : ℝ)⌋ = 590 := by
      have h : alpha * (Nat.fib 4 : ℝ) = 3 * alpha := by norm_num [Nat.fib]; ring
      rw [h]
      exact floor_three_alpha
    constructor <;> rw [hf] <;> decide +kernel

lemma floor_alpha_fib_zmod (n : ℕ) (hn : 1 ≤ n) :
    ((⌊alpha * (Nat.fib n : ℝ)⌋ : ZMod 232) ∈ shiftZ) ∧
    ((⌊alpha * (Nat.fib n : ℝ)⌋ + 1 : ZMod 232) ∈ shiftZ) := by
  by_cases h4 : n ≤ 4
  · exact floor_alpha_fib_small_zmod n hn h4
  · exact floor_alpha_fib_large_zmod n (by omega)


def shiftN : Finset ℕ := {7,8,9,55,56,57,126,127,128,129,159,160,161,162,183,184,185,191,192,193,196,197,199,200,201}

noncomputable def rhoZ (n : ℕ) : ZMod 232 := ⌊alpha * (n : ℝ)⌋

def rhoVal (n : ℕ) : ℕ := (rhoZ n).val

lemma rhoZ_lt (n : ℕ) : rhoVal n < 232 := ZMod.val_lt _

lemma rhoVal_lt (n : ℕ) : rhoVal n < 232 := rhoZ_lt n

lemma rho_step_zmod (x n : ℕ) (hn : 1 ≤ n) :
    rhoZ (x + Nat.fib n) - rhoZ x ∈ shiftZ := by
  have hf := floor_alpha_fib_zmod n hn
  have hadd : alpha * ((x + Nat.fib n : ℕ) : ℝ) = alpha * (x : ℝ) + alpha * (Nat.fib n : ℝ) := by
    push_cast
    ring
  have hcases := floor_add_cases (alpha * (x : ℝ)) (alpha * (Nat.fib n : ℝ))
  dsimp [rhoZ]
  rw [hadd]
  rcases hcases with h | h
  · have hz : ((⌊alpha * (x : ℝ) + alpha * (Nat.fib n : ℝ)⌋ : ZMod 232) -
        (⌊alpha * (x : ℝ)⌋ : ZMod 232)) = (⌊alpha * (Nat.fib n : ℝ)⌋ : ZMod 232) := by
      have hzi : (((⌊alpha * (x : ℝ) + alpha * (Nat.fib n : ℝ)⌋ - ⌊alpha * (x : ℝ)⌋) : ℤ) : ZMod 232) =
          ((⌊alpha * (Nat.fib n : ℝ)⌋ : ℤ) : ZMod 232) := by rw [h]
      simpa using hzi
    rw [hz]
    exact hf.1
  · have hz : ((⌊alpha * (x : ℝ) + alpha * (Nat.fib n : ℝ)⌋ : ZMod 232) -
        (⌊alpha * (x : ℝ)⌋ : ZMod 232)) = (⌊alpha * (Nat.fib n : ℝ)⌋ : ZMod 232) + 1 := by
      have hzi : (((⌊alpha * (x : ℝ) + alpha * (Nat.fib n : ℝ)⌋ - ⌊alpha * (x : ℝ)⌋) : ℤ) : ZMod 232) =
          ((⌊alpha * (Nat.fib n : ℝ)⌋ + 1 : ℤ) : ZMod 232) := by rw [h]
      simpa using hzi
    rw [hz]
    exact hf.2

lemma shiftZ_mem_cases {z : ZMod 232} (hz : z ∈ shiftZ) :
    ∃ s ∈ shiftN, (s : ZMod 232) = z := by
  refine ⟨z.val, ?_, ?_⟩
  · fin_cases hz <;> decide +kernel
  · fin_cases hz <;> decide +kernel

lemma shiftN_lt_232 : ∀ s : shiftN, s.val < 232 := by
  decide +kernel

lemma rho_step_nat (x n : ℕ) (hn : 1 ≤ n) :
    ∃ s ∈ shiftN, rhoVal (x + Nat.fib n) = (rhoVal x + s) % 232 := by
  let z := rhoZ (x + Nat.fib n) - rhoZ x
  have hzmem : z ∈ shiftZ := rho_step_zmod x n hn
  rcases shiftZ_mem_cases hzmem with ⟨s, hsS, hsz⟩
  refine ⟨s, hsS, ?_⟩
  have hdiff : rhoZ (x + Nat.fib n) - rhoZ x = (s : ZMod 232) := hsz.symm
  have hadd : rhoZ (x + Nat.fib n) = rhoZ x + (s : ZMod 232) := by
    rw [← hdiff]
    ring
  have hsval : ((s : ZMod 232).val) = s := ZMod.val_cast_of_lt (shiftN_lt_232 ⟨s, hsS⟩)
  calc
    rhoVal (x + Nat.fib n) = (rhoZ x + (s : ZMod 232)).val := by rw [rhoVal, hadd]
    _ = ((rhoZ x).val + (s : ZMod 232).val) % 232 := ZMod.val_add _ _
    _ = (rhoVal x + s) % 232 := by rw [hsval, rhoVal]

def colorOfVal (v : ℕ) : Fin 3 :=
  if v ≤ 24 then (0 : Fin 3) else if v ≤ 40 then (2 : Fin 3) else if v ≤ 55 then (1 : Fin 3) else if v ≤ 67 then (2 : Fin 3) else if v ≤ 68 then (0 : Fin 3) else if v ≤ 86 then (2 : Fin 3) else if v ≤ 98 then (0 : Fin 3) else if v ≤ 116 then (2 : Fin 3) else if v ≤ 124 then (1 : Fin 3) else if v ≤ 126 then (0 : Fin 3) else if v ≤ 143 then (1 : Fin 3) else if v ≤ 147 then (2 : Fin 3) else if v ≤ 155 then (0 : Fin 3) else if v ≤ 186 then (1 : Fin 3) else if v ≤ 196 then (0 : Fin 3) else if v ≤ 199 then (2 : Fin 3) else if v ≤ 217 then (0 : Fin 3) else if v ≤ 224 then (1 : Fin 3) else if v ≤ 230 then (2 : Fin 3) else (0 : Fin 3)

def rankList : List ℕ := [18,15,17,17,17,17,17,17,13,13,14,15,15,15,8,10,10,10,10,9,7,7,7,6,3,6,5,4,4,4,4,4,3,2,2,2,2,2,2,2,1,14,14,14,10,10,10,9,7,7,7,6,5,5,4,3,10,10,10,10,10,10,7,8,8,8,8,8,14,6,6,6,7,7,7,6,5,5,5,5,5,4,3,3,3,3,3,11,11,11,11,11,10,8,8,8,7,4,3,12,12,12,12,12,11,11,11,11,11,11,11,9,9,9,9,9,9,11,11,11,10,8,8,8,7,12,12,5,4,3,3,2,1,1,1,1,1,0,0,0,0,0,0,0,13,12,13,13,6,5,2,2,2,2,2,2,17,17,17,14,14,16,16,16,16,16,13,13,13,13,9,9,9,8,6,6,6,5,4,4,3,2,2,2,2,2,1,16,16,16,16,12,12,12,12,13,13,0,0,0,9,9,8,5,4,1,1,1,1,1,1,0,0,0,0,0,0,0,15,15,15,12,12,12,12,0,0,0,1,1,1,18]

def rankOfVal (v : ℕ) : ℕ := rankList.getD v 0

theorem rank_drop_all :
    ∀ v : Fin 232, ∀ s : shiftN,
      colorOfVal ((v.val + s.val) % 232) = colorOfVal v.val →
      rankOfVal ((v.val + s.val) % 232) < rankOfVal v.val := by
  decide +kernel

theorem rank_bound_all : ∀ v : Fin 232, rankOfVal v.val ≤ 18 := by
  decide +kernel

def chi (n : ℕ) : Fin 3 := colorOfVal (rhoVal n)

/-- A positive Fibonacci step between two terms of the same color lowers the rank. -/
lemma rank_drop {a b : ℕ} (hlt : a < b)
    (hf : b - a ∈ OMA.S_opg_3_accessibility_of_fibonacci_numbers.fibSet)
    (hcol : chi b = chi a) : rankOfVal (rhoVal b) < rankOfVal (rhoVal a) := by
  obtain ⟨n, hn, heq⟩ := hf
  obtain ⟨s, hs, hshift⟩ := rho_step_nat a n hn
  rw [heq, Nat.add_sub_of_le hlt.le] at hshift
  change colorOfVal (rhoVal b) = colorOfVal (rhoVal a) at hcol
  rw [hshift] at hcol ⊢
  exact rank_drop_all ⟨rhoVal a, rhoVal_lt a⟩ ⟨s, hs⟩ hcol

end FibonacciAccessibility

open FibonacciAccessibility

theorem OMA.disproof : ¬ (type_of% @OMA.S_opg_3_accessibility_of_fibonacci_numbers.main) := by
  intro hmain
  obtain ⟨x, _, hcol, hstep⟩ := hmain chi 20 (by decide)
  have bound (i : ℕ) (hi : i < 20) : rankOfVal (rhoVal (x ⟨i, hi⟩)) + i ≤ 18 := by
    induction i with
    | zero => exact rank_bound_all ⟨_, rhoVal_lt _⟩
    | succ i ih =>
      have hi' : i < 20 := by omega
      obtain ⟨hlt, hf⟩ := hstep ⟨i, hi'⟩ hi
      have drop : rankOfVal (rhoVal (x ⟨i + 1, hi⟩)) < rankOfVal (rhoVal (x ⟨i, hi'⟩)) :=
        rank_drop hlt hf (hcol _ _)
      have prev := ih hi'
      omega
  have last := bound 19 (by decide)
  omega
