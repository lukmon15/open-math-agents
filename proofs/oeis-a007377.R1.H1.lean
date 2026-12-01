import OMAReductions.R_oeis_a007377_R1

-- Step oeis-a007377.R1.H1: hypothesis H1 of reduction oeis-a007377.R1
-- Credit: @masmt555
-- H1 := ∀ k : ℕ, 62588 ≤ k → k ≤ 10 ^ 9 → 0 ∈ Nat.digits 10 (2 ^ k)

namespace A7377

/-- One bignum sweep.  Bits `p, p-1, ...` of `T = 2^(k0+L) / 10^m` are the binary digits of
`frac (2^k / 10^m)`; `S` keeps the positions whose digit was not yet certified to be `0`. -/
def go (n : Nat) : Nat → Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Bool) (fun _ S => Nat.beq S 0)
    (fun _ ih T S =>
      ih (Nat.div T 10)
        (Nat.land S (Nat.lor (Nat.lor (Nat.lor T (Nat.mul T 2)) (Nat.mul T 4))
          (Nat.mul (Nat.land T (Nat.mul T 2)) 8)))) n

def start (W N j : Nat) : Nat :=
  Nat.mod (Nat.pow (Nat.mod (Nat.pow 2 W) (Nat.pow 10 N)) j) (Nat.pow 10 N)

def chk (W N n j : Nat) : Bool :=
  go n (Nat.div (Nat.shiftLeft (start W N j) (Nat.add W 4)) 10)
    (Nat.mul (Nat.sub (Nat.pow 2 W) 1) 16)

theorem go_succ (n T S : Nat) : go (n+1) T S = go n (T / 10)
    (S &&& (((T ||| T * 2) ||| T * 4) ||| ((T &&& T * 2) * 8))) := rfl

theorem tb (T c p : Nat) (h : c ≤ p) : (T * 2 ^ c).testBit p = T.testBit (p - c) := by
  rw [mul_comm, Nat.testBit_two_pow_mul]; simp [h]

theorem go_sound (n : Nat) : ∀ T S p : Nat, go n T S = true → S.testBit p = true → 4 ≤ p →
    ∃ m < n, (T / 10 ^ m).testBit p = false ∧ (T / 10 ^ m).testBit (p-1) = false ∧
      (T / 10 ^ m).testBit (p-2) = false ∧
      ((T / 10 ^ m).testBit (p-3) = false ∨ (T / 10 ^ m).testBit (p-4) = false) := by
  induction n with
  | zero =>
    intro T S p h hS hp
    have : S = 0 := Nat.eq_of_beq_eq_true h
    simp [this] at hS
  | succ n ih =>
    intro T S p h hS hp
    rw [go_succ] at h
    by_cases hO : (((T ||| T * 2) ||| T * 4) ||| ((T &&& T * 2) * 8)).testBit p = true
    · obtain ⟨m, hm, h'⟩ := ih _ _ p h (by rw [Nat.testBit_and, hS, hO]; rfl) hp
      refine ⟨m+1, by omega, ?_⟩
      rw [Nat.div_div_eq_div_mul, ← pow_succ'] at h'
      exact h'
    · refine ⟨0, by omega, ?_⟩
      have e1 : (T * 2).testBit p = T.testBit (p-1) := tb T 1 p (by omega)
      have e2 : (T * 4).testBit p = T.testBit (p-2) := tb T 2 p (by omega)
      have e3 : ((T &&& T * 2) * 8).testBit p = (T &&& T*2).testBit (p-3) :=
        tb _ 3 p (by omega)
      have e4 : (T * 2).testBit (p-3) = T.testBit (p-4) := by
        have := tb T 1 (p-3) (by omega)
        rw [show p - 3 - 1 = p - 4 by omega] at this
        simpa using this
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, e1, e2, e3, Nat.testBit_and, e4] at hO
      simp only [pow_zero, Nat.div_one]
      revert hO
      cases T.testBit p <;> cases T.testBit (p-1) <;> cases T.testBit (p-2) <;>
        cases T.testBit (p-3) <;> cases T.testBit (p-4) <;> simp

theorem small_mod (V : Nat) (h4 : V.testBit 4 = false) (h3 : V.testBit 3 = false)
    (h2 : V.testBit 2 = false) (h1 : V.testBit 1 = false ∨ V.testBit 0 = false) : V % 32 < 3 := by
  have key : ∀ r < 32, r.testBit 4 = false → r.testBit 3 = false → r.testBit 2 = false →
      (r.testBit 1 = false ∨ r.testBit 0 = false) → r < 3 := by decide
  have e : ∀ i, i < 5 → (V % 32).testBit i = V.testBit i := by
    intro i hi
    have := Nat.testBit_mod_two_pow V 5 i
    simpa [hi] using this
  exact key _ (Nat.mod_lt _ (by norm_num)) (by rw [e 4 (by omega)]; exact h4)
    (by rw [e 3 (by omega)]; exact h3) (by rw [e 2 (by omega)]; exact h2)
    (by rw [e 1 (by omega), e 0 (by omega)]; exact h1)

theorem frac_small (X D : Nat) (hD : 0 < D) (h : 32 * X / D % 32 < 3) : 10 * (X % D) < D := by
  have hX := Nat.div_add_mod X D
  have hv := Nat.mod_lt X hD
  set u := X / D
  set v := X % D
  have e : 32 * X / D = 32 * v / D + 32 * u := by
    rw [← hX, show 32 * (D * u + v) = 32 * v + D * (32 * u) by ring, Nat.add_mul_div_left _ _ hD]
  rw [e, Nat.add_mul_mod_self_left] at h
  have h32 : 32 * v / D < 32 := by rw [Nat.div_lt_iff_lt_mul hD]; omega
  rw [Nat.mod_eq_of_lt h32, Nat.div_lt_iff_lt_mul hD] at h
  omega

theorem bits_zero (a L p m : Nat) (hp : 4 ≤ p) (hL : p + 1 ≤ L)
    (h0 : (a * 2 ^ L / 10 ^ m).testBit p = false)
    (h1 : (a * 2 ^ L / 10 ^ m).testBit (p-1) = false)
    (h2 : (a * 2 ^ L / 10 ^ m).testBit (p-2) = false)
    (h3 : (a * 2 ^ L / 10 ^ m).testBit (p-3) = false ∨
      (a * 2 ^ L / 10 ^ m).testBit (p-4) = false) :
    10 * ((a * 2 ^ (L - 1 - p)) % 10 ^ m) < 10 ^ m := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 4 := ⟨p - 4, by omega⟩
  obtain ⟨i, rfl⟩ : ∃ i, L = q + 5 + i := ⟨L - (q + 5), by omega⟩
  rw [show q + 5 + i - 1 - (q + 4) = i by omega]
  apply frac_small _ _ (by positivity)
  have hV : 32 * (a * 2 ^ i) / 10 ^ m = a * 2 ^ (q + 5 + i) / 10 ^ m / 2 ^ q := by
    rw [Nat.div_div_eq_div_mul,
      show a * 2 ^ (q + 5 + i) = (32 * (a * 2 ^ i)) * 2 ^ q by rw [pow_add, pow_add]; ring,
      Nat.mul_div_mul_right _ _ (by positivity)]
  rw [hV]
  generalize a * 2 ^ (q + 5 + i) / 10 ^ m = U at *
  have e : ∀ t, (U / 2 ^ q).testBit t = U.testBit (q + t) := by
    intro t; rw [← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight]
  apply small_mod <;> simp only [e]
  · exact h0
  · exact h1
  · exact h2
  · exact h3

theorem start_modEq (W N j m : Nat) (hm : m ≤ N) :
    start W N j ≡ 2 ^ (W * j) [MOD 10 ^ m] := by
  have h : start W N j = ((2 ^ W % 10 ^ N) ^ j) % 10 ^ N := rfl
  rw [h, pow_mul]
  have : ((2 ^ W % 10 ^ N) ^ j) % 10 ^ N ≡ (2 ^ W) ^ j [MOD 10 ^ N] :=
    (Nat.mod_modEq _ _).trans ((Nat.mod_modEq _ _).pow j)
  exact this.of_dvd (pow_dvd_pow 10 hm)

theorem digit_zero (k m : Nat) (hk : 10 ^ m ≤ 2 ^ k)
    (h : 10 * (2 ^ k % 10 ^ (m+1)) < 10 ^ (m+1)) : 0 ∈ Nat.digits 10 (2 ^ k) := by
  have hl : m < (Nat.digits 10 (2 ^ k)).length :=
    (Nat.lt_digits_length_iff (by norm_num) _).2 hk
  have hg := Nat.getD_digits (2 ^ k) m (b := 10) (by norm_num)
  have hz : 2 ^ k / 10 ^ m % 10 = 0 := by
    have : 2 ^ k % 10 ^ (m+1) / 10 ^ m = 2 ^ k / 10 ^ m % 10 := by
      rw [pow_succ, Nat.mod_mul_right_div_self]
    rw [← this]
    apply Nat.div_eq_of_lt
    rw [pow_succ] at h
    rw [pow_succ]
    omega
  rw [hz, List.getD_eq_getElem _ _ hl] at hg
  rw [← hg]
  exact List.getElem_mem hl

theorem chk_sound (W N n j i : Nat) (hc : chk W N n j = true) (hn : n ≤ N) (hi : i < W)
    (hk : 10 ^ n ≤ 2 ^ (W * j + i)) : 0 ∈ Nat.digits 10 (2 ^ (W * j + i)) := by
  have hc' : go n ((start W N j) <<< (W + 4) / 10) ((2 ^ W - 1) * 2 ^ 4) = true := hc
  have hS : ((2 ^ W - 1) * 2 ^ 4).testBit (W + 3 - i) = true := by
    rw [tb _ _ _ (by omega), Nat.testBit_two_pow_sub_one]
    exact decide_eq_true (by omega)
  obtain ⟨m, hm, h0, h1, h2, h3⟩ := go_sound n _ _ _ hc' hS (by omega)
  rw [Nat.shiftLeft_eq, Nat.div_div_eq_div_mul, ← pow_succ'] at h0 h1 h2 h3
  have := bits_zero _ _ _ _ (by omega) (by omega) h0 h1 h2 h3
  rw [show W + 4 - 1 - (W + 3 - i) = i by omega] at this
  have hmod : start W N j * 2 ^ i ≡ 2 ^ (W * j + i) [MOD 10 ^ (m+1)] := by
    rw [pow_add 2 (W * j) i]; exact (start_modEq W N j (m+1) (by omega)).mul_right _
  rw [hmod] at this
  exact digit_zero _ m (le_trans (Nat.pow_le_pow_right (by norm_num) hm.le) hk) this

theorem c0 : chk 2000001 224 218 0 = true := by decide +kernel
theorem c1 : chk 2000001 224 218 1 = true := by decide +kernel
theorem c2 : chk 2000001 224 218 2 = true := by decide +kernel
theorem c3 : chk 2000001 224 218 3 = true := by decide +kernel
theorem c4 : chk 2000001 224 218 4 = true := by decide +kernel
theorem c5 : chk 2000001 224 218 5 = true := by decide +kernel
theorem c6 : chk 2000001 224 218 6 = true := by decide +kernel
theorem c7 : chk 2000001 224 218 7 = true := by decide +kernel
theorem c8 : chk 2000001 224 218 8 = true := by decide +kernel
theorem c9 : chk 2000001 224 218 9 = true := by decide +kernel
theorem c10 : chk 2000001 224 218 10 = true := by decide +kernel
theorem c11 : chk 2000001 224 218 11 = true := by decide +kernel
theorem c12 : chk 2000001 224 218 12 = true := by decide +kernel
theorem c13 : chk 2000001 224 218 13 = true := by decide +kernel
theorem c14 : chk 2000001 224 218 14 = true := by decide +kernel
theorem c15 : chk 2000001 224 218 15 = true := by decide +kernel
theorem c16 : chk 2000001 224 218 16 = true := by decide +kernel
theorem c17 : chk 2000001 224 218 17 = true := by decide +kernel
theorem c18 : chk 2000001 224 218 18 = true := by decide +kernel
theorem c19 : chk 2000001 224 218 19 = true := by decide +kernel
theorem c20 : chk 2000001 224 218 20 = true := by decide +kernel
theorem c21 : chk 2000001 224 218 21 = true := by decide +kernel
theorem c22 : chk 2000001 224 218 22 = true := by decide +kernel
theorem c23 : chk 2000001 224 218 23 = true := by decide +kernel
theorem c24 : chk 2000001 224 218 24 = true := by decide +kernel
theorem c25 : chk 2000001 224 218 25 = true := by decide +kernel
theorem c26 : chk 2000001 224 218 26 = true := by decide +kernel
theorem c27 : chk 2000001 224 218 27 = true := by decide +kernel
theorem c28 : chk 2000001 224 218 28 = true := by decide +kernel
theorem c29 : chk 2000001 224 218 29 = true := by decide +kernel
theorem c30 : chk 2000001 224 218 30 = true := by decide +kernel
theorem c31 : chk 2000001 224 218 31 = true := by decide +kernel
theorem c32 : chk 2000001 224 218 32 = true := by decide +kernel
theorem c33 : chk 2000001 224 218 33 = true := by decide +kernel
theorem c34 : chk 2000001 224 218 34 = true := by decide +kernel
theorem c35 : chk 2000001 224 218 35 = true := by decide +kernel
theorem c36 : chk 2000001 224 218 36 = true := by decide +kernel
theorem c37 : chk 2000001 224 218 37 = true := by decide +kernel
theorem c38 : chk 2000001 224 218 38 = true := by decide +kernel
theorem c39 : chk 2000001 224 218 39 = true := by decide +kernel
theorem c40 : chk 2000001 224 218 40 = true := by decide +kernel
theorem c41 : chk 2000001 224 218 41 = true := by decide +kernel
theorem c42 : chk 2000001 224 218 42 = true := by decide +kernel
theorem c43 : chk 2000001 224 218 43 = true := by decide +kernel
theorem c44 : chk 2000001 224 218 44 = true := by decide +kernel
theorem c45 : chk 2000001 224 218 45 = true := by decide +kernel
theorem c46 : chk 2000001 224 218 46 = true := by decide +kernel
theorem c47 : chk 2000001 224 218 47 = true := by decide +kernel
theorem c48 : chk 2000001 224 218 48 = true := by decide +kernel
theorem c49 : chk 2000001 224 218 49 = true := by decide +kernel
theorem c50 : chk 2000001 224 218 50 = true := by decide +kernel
theorem c51 : chk 2000001 224 218 51 = true := by decide +kernel
theorem c52 : chk 2000001 224 218 52 = true := by decide +kernel
theorem c53 : chk 2000001 224 218 53 = true := by decide +kernel
theorem c54 : chk 2000001 224 218 54 = true := by decide +kernel
theorem c55 : chk 2000001 224 218 55 = true := by decide +kernel
theorem c56 : chk 2000001 224 218 56 = true := by decide +kernel
theorem c57 : chk 2000001 224 218 57 = true := by decide +kernel
theorem c58 : chk 2000001 224 218 58 = true := by decide +kernel
theorem c59 : chk 2000001 224 218 59 = true := by decide +kernel
theorem c60 : chk 2000001 224 218 60 = true := by decide +kernel
theorem c61 : chk 2000001 224 218 61 = true := by decide +kernel
theorem c62 : chk 2000001 224 218 62 = true := by decide +kernel
theorem c63 : chk 2000001 224 218 63 = true := by decide +kernel
theorem c64 : chk 2000001 224 218 64 = true := by decide +kernel
theorem c65 : chk 2000001 224 218 65 = true := by decide +kernel
theorem c66 : chk 2000001 224 218 66 = true := by decide +kernel
theorem c67 : chk 2000001 224 218 67 = true := by decide +kernel
theorem c68 : chk 2000001 224 218 68 = true := by decide +kernel
theorem c69 : chk 2000001 224 218 69 = true := by decide +kernel
theorem c70 : chk 2000001 224 218 70 = true := by decide +kernel
theorem c71 : chk 2000001 224 218 71 = true := by decide +kernel
theorem c72 : chk 2000001 224 218 72 = true := by decide +kernel
theorem c73 : chk 2000001 224 218 73 = true := by decide +kernel
theorem c74 : chk 2000001 224 218 74 = true := by decide +kernel
theorem c75 : chk 2000001 224 218 75 = true := by decide +kernel
theorem c76 : chk 2000001 224 218 76 = true := by decide +kernel
theorem c77 : chk 2000001 224 218 77 = true := by decide +kernel
theorem c78 : chk 2000001 224 218 78 = true := by decide +kernel
theorem c79 : chk 2000001 224 218 79 = true := by decide +kernel
theorem c80 : chk 2000001 224 218 80 = true := by decide +kernel
theorem c81 : chk 2000001 224 218 81 = true := by decide +kernel
theorem c82 : chk 2000001 224 218 82 = true := by decide +kernel
theorem c83 : chk 2000001 224 218 83 = true := by decide +kernel
theorem c84 : chk 2000001 224 218 84 = true := by decide +kernel
theorem c85 : chk 2000001 224 218 85 = true := by decide +kernel
theorem c86 : chk 2000001 224 218 86 = true := by decide +kernel
theorem c87 : chk 2000001 224 218 87 = true := by decide +kernel
theorem c88 : chk 2000001 224 218 88 = true := by decide +kernel
theorem c89 : chk 2000001 224 218 89 = true := by decide +kernel
theorem c90 : chk 2000001 224 218 90 = true := by decide +kernel
theorem c91 : chk 2000001 224 218 91 = true := by decide +kernel
theorem c92 : chk 2000001 224 218 92 = true := by decide +kernel
theorem c93 : chk 2000001 224 218 93 = true := by decide +kernel
theorem c94 : chk 2000001 224 218 94 = true := by decide +kernel
theorem c95 : chk 2000001 224 218 95 = true := by decide +kernel
theorem c96 : chk 2000001 224 218 96 = true := by decide +kernel
theorem c97 : chk 2000001 224 218 97 = true := by decide +kernel
theorem c98 : chk 2000001 224 218 98 = true := by decide +kernel
theorem c99 : chk 2000001 224 218 99 = true := by decide +kernel
theorem c100 : chk 2000001 224 218 100 = true := by decide +kernel
theorem c101 : chk 2000001 224 218 101 = true := by decide +kernel
theorem c102 : chk 2000001 224 218 102 = true := by decide +kernel
theorem c103 : chk 2000001 224 218 103 = true := by decide +kernel
theorem c104 : chk 2000001 224 218 104 = true := by decide +kernel
theorem c105 : chk 2000001 224 218 105 = true := by decide +kernel
theorem c106 : chk 2000001 224 218 106 = true := by decide +kernel
theorem c107 : chk 2000001 224 218 107 = true := by decide +kernel
theorem c108 : chk 2000001 224 218 108 = true := by decide +kernel
theorem c109 : chk 2000001 224 218 109 = true := by decide +kernel
theorem c110 : chk 2000001 224 218 110 = true := by decide +kernel
theorem c111 : chk 2000001 224 218 111 = true := by decide +kernel
theorem c112 : chk 2000001 224 218 112 = true := by decide +kernel
theorem c113 : chk 2000001 224 218 113 = true := by decide +kernel
theorem c114 : chk 2000001 224 218 114 = true := by decide +kernel
theorem c115 : chk 2000001 224 218 115 = true := by decide +kernel
theorem c116 : chk 2000001 224 218 116 = true := by decide +kernel
theorem c117 : chk 2000001 224 218 117 = true := by decide +kernel
theorem c118 : chk 2000001 224 218 118 = true := by decide +kernel
theorem c119 : chk 2000001 224 218 119 = true := by decide +kernel
theorem c120 : chk 2000001 224 218 120 = true := by decide +kernel
theorem c121 : chk 2000001 224 218 121 = true := by decide +kernel
theorem c122 : chk 2000001 224 218 122 = true := by decide +kernel
theorem c123 : chk 2000001 224 218 123 = true := by decide +kernel
theorem c124 : chk 2000001 224 218 124 = true := by decide +kernel
theorem c125 : chk 2000001 224 218 125 = true := by decide +kernel
theorem c126 : chk 2000001 224 218 126 = true := by decide +kernel
theorem c127 : chk 2000001 224 218 127 = true := by decide +kernel
theorem c128 : chk 2000001 224 218 128 = true := by decide +kernel
theorem c129 : chk 2000001 224 218 129 = true := by decide +kernel
theorem c130 : chk 2000001 224 218 130 = true := by decide +kernel
theorem c131 : chk 2000001 224 218 131 = true := by decide +kernel
theorem c132 : chk 2000001 224 218 132 = true := by decide +kernel
theorem c133 : chk 2000001 224 218 133 = true := by decide +kernel
theorem c134 : chk 2000001 224 218 134 = true := by decide +kernel
theorem c135 : chk 2000001 224 218 135 = true := by decide +kernel
theorem c136 : chk 2000001 224 218 136 = true := by decide +kernel
theorem c137 : chk 2000001 224 218 137 = true := by decide +kernel
theorem c138 : chk 2000001 224 218 138 = true := by decide +kernel
theorem c139 : chk 2000001 224 218 139 = true := by decide +kernel
theorem c140 : chk 2000001 224 218 140 = true := by decide +kernel
theorem c141 : chk 2000001 224 218 141 = true := by decide +kernel
theorem c142 : chk 2000001 224 218 142 = true := by decide +kernel
theorem c143 : chk 2000001 224 218 143 = true := by decide +kernel
theorem c144 : chk 2000001 224 218 144 = true := by decide +kernel
theorem c145 : chk 2000001 224 218 145 = true := by decide +kernel
theorem c146 : chk 2000001 224 218 146 = true := by decide +kernel
theorem c147 : chk 2000001 224 218 147 = true := by decide +kernel
theorem c148 : chk 2000001 224 218 148 = true := by decide +kernel
theorem c149 : chk 2000001 224 218 149 = true := by decide +kernel
theorem c150 : chk 2000001 224 218 150 = true := by decide +kernel
theorem c151 : chk 2000001 224 218 151 = true := by decide +kernel
theorem c152 : chk 2000001 224 218 152 = true := by decide +kernel
theorem c153 : chk 2000001 224 218 153 = true := by decide +kernel
theorem c154 : chk 2000001 224 218 154 = true := by decide +kernel
theorem c155 : chk 2000001 224 218 155 = true := by decide +kernel
theorem c156 : chk 2000001 224 218 156 = true := by decide +kernel
theorem c157 : chk 2000001 224 218 157 = true := by decide +kernel
theorem c158 : chk 2000001 224 218 158 = true := by decide +kernel
theorem c159 : chk 2000001 224 218 159 = true := by decide +kernel
theorem c160 : chk 2000001 224 218 160 = true := by decide +kernel
theorem c161 : chk 2000001 224 218 161 = true := by decide +kernel
theorem c162 : chk 2000001 224 218 162 = true := by decide +kernel
theorem c163 : chk 2000001 224 218 163 = true := by decide +kernel
theorem c164 : chk 2000001 224 218 164 = true := by decide +kernel
theorem c165 : chk 2000001 224 218 165 = true := by decide +kernel
theorem c166 : chk 2000001 224 218 166 = true := by decide +kernel
theorem c167 : chk 2000001 224 218 167 = true := by decide +kernel
theorem c168 : chk 2000001 224 218 168 = true := by decide +kernel
theorem c169 : chk 2000001 224 218 169 = true := by decide +kernel
theorem c170 : chk 2000001 224 218 170 = true := by decide +kernel
theorem c171 : chk 2000001 224 218 171 = true := by decide +kernel
theorem c172 : chk 2000001 224 218 172 = true := by decide +kernel
theorem c173 : chk 2000001 224 218 173 = true := by decide +kernel
theorem c174 : chk 2000001 224 218 174 = true := by decide +kernel
theorem c175 : chk 2000001 224 218 175 = true := by decide +kernel
theorem c176 : chk 2000001 224 218 176 = true := by decide +kernel
theorem c177 : chk 2000001 224 218 177 = true := by decide +kernel
theorem c178 : chk 2000001 224 218 178 = true := by decide +kernel
theorem c179 : chk 2000001 224 218 179 = true := by decide +kernel
theorem c180 : chk 2000001 224 218 180 = true := by decide +kernel
theorem c181 : chk 2000001 224 218 181 = true := by decide +kernel
theorem c182 : chk 2000001 224 218 182 = true := by decide +kernel
theorem c183 : chk 2000001 224 218 183 = true := by decide +kernel
theorem c184 : chk 2000001 224 218 184 = true := by decide +kernel
theorem c185 : chk 2000001 224 218 185 = true := by decide +kernel
theorem c186 : chk 2000001 224 218 186 = true := by decide +kernel
theorem c187 : chk 2000001 224 218 187 = true := by decide +kernel
theorem c188 : chk 2000001 224 218 188 = true := by decide +kernel
theorem c189 : chk 2000001 224 218 189 = true := by decide +kernel
theorem c190 : chk 2000001 224 218 190 = true := by decide +kernel
theorem c191 : chk 2000001 224 218 191 = true := by decide +kernel
theorem c192 : chk 2000001 224 218 192 = true := by decide +kernel
theorem c193 : chk 2000001 224 218 193 = true := by decide +kernel
theorem c194 : chk 2000001 224 218 194 = true := by decide +kernel
theorem c195 : chk 2000001 224 218 195 = true := by decide +kernel
theorem c196 : chk 2000001 224 218 196 = true := by decide +kernel
theorem c197 : chk 2000001 224 218 197 = true := by decide +kernel
theorem c198 : chk 2000001 224 218 198 = true := by decide +kernel
theorem c199 : chk 2000001 224 218 199 = true := by decide +kernel
theorem c200 : chk 2000001 224 218 200 = true := by decide +kernel
theorem c201 : chk 2000001 224 218 201 = true := by decide +kernel
theorem c202 : chk 2000001 224 218 202 = true := by decide +kernel
theorem c203 : chk 2000001 224 218 203 = true := by decide +kernel
theorem c204 : chk 2000001 224 218 204 = true := by decide +kernel
theorem c205 : chk 2000001 224 218 205 = true := by decide +kernel
theorem c206 : chk 2000001 224 218 206 = true := by decide +kernel
theorem c207 : chk 2000001 224 218 207 = true := by decide +kernel
theorem c208 : chk 2000001 224 218 208 = true := by decide +kernel
theorem c209 : chk 2000001 224 218 209 = true := by decide +kernel
theorem c210 : chk 2000001 224 218 210 = true := by decide +kernel
theorem c211 : chk 2000001 224 218 211 = true := by decide +kernel
theorem c212 : chk 2000001 224 218 212 = true := by decide +kernel
theorem c213 : chk 2000001 224 218 213 = true := by decide +kernel
theorem c214 : chk 2000001 224 218 214 = true := by decide +kernel
theorem c215 : chk 2000001 224 218 215 = true := by decide +kernel
theorem c216 : chk 2000001 224 218 216 = true := by decide +kernel
theorem c217 : chk 2000001 224 218 217 = true := by decide +kernel
theorem c218 : chk 2000001 224 218 218 = true := by decide +kernel
theorem c219 : chk 2000001 224 218 219 = true := by decide +kernel
theorem c220 : chk 2000001 224 218 220 = true := by decide +kernel
theorem c221 : chk 2000001 224 218 221 = true := by decide +kernel
theorem c222 : chk 2000001 224 218 222 = true := by decide +kernel
theorem c223 : chk 2000001 224 218 223 = true := by decide +kernel
theorem c224 : chk 2000001 224 218 224 = true := by decide +kernel
theorem c225 : chk 2000001 224 218 225 = true := by decide +kernel
theorem c226 : chk 2000001 224 218 226 = true := by decide +kernel
theorem c227 : chk 2000001 224 218 227 = true := by decide +kernel
theorem c228 : chk 2000001 224 218 228 = true := by decide +kernel
theorem c229 : chk 2000001 224 218 229 = true := by decide +kernel
theorem c230 : chk 2000001 224 218 230 = true := by decide +kernel
theorem c231 : chk 2000001 224 218 231 = true := by decide +kernel
theorem c232 : chk 2000001 224 218 232 = true := by decide +kernel
theorem c233 : chk 2000001 224 218 233 = true := by decide +kernel
theorem c234 : chk 2000001 224 218 234 = true := by decide +kernel
theorem c235 : chk 2000001 224 218 235 = true := by decide +kernel
theorem c236 : chk 2000001 224 218 236 = true := by decide +kernel
theorem c237 : chk 2000001 224 218 237 = true := by decide +kernel
theorem c238 : chk 2000001 224 218 238 = true := by decide +kernel
theorem c239 : chk 2000001 224 218 239 = true := by decide +kernel
theorem c240 : chk 2000001 224 218 240 = true := by decide +kernel
theorem c241 : chk 2000001 224 218 241 = true := by decide +kernel
theorem c242 : chk 2000001 224 218 242 = true := by decide +kernel
theorem c243 : chk 2000001 224 218 243 = true := by decide +kernel
theorem c244 : chk 2000001 224 218 244 = true := by decide +kernel
theorem c245 : chk 2000001 224 218 245 = true := by decide +kernel
theorem c246 : chk 2000001 224 218 246 = true := by decide +kernel
theorem c247 : chk 2000001 224 218 247 = true := by decide +kernel
theorem c248 : chk 2000001 224 218 248 = true := by decide +kernel
theorem c249 : chk 2000001 224 218 249 = true := by decide +kernel
theorem c250 : chk 2000001 224 218 250 = true := by decide +kernel
theorem c251 : chk 2000001 224 218 251 = true := by decide +kernel
theorem c252 : chk 2000001 224 218 252 = true := by decide +kernel
theorem c253 : chk 2000001 224 218 253 = true := by decide +kernel
theorem c254 : chk 2000001 224 218 254 = true := by decide +kernel
theorem c255 : chk 2000001 224 218 255 = true := by decide +kernel
theorem c256 : chk 2000001 224 218 256 = true := by decide +kernel
theorem c257 : chk 2000001 224 218 257 = true := by decide +kernel
theorem c258 : chk 2000001 224 218 258 = true := by decide +kernel
theorem c259 : chk 2000001 224 218 259 = true := by decide +kernel
theorem c260 : chk 2000001 224 218 260 = true := by decide +kernel
theorem c261 : chk 2000001 224 218 261 = true := by decide +kernel
theorem c262 : chk 2000001 224 218 262 = true := by decide +kernel
theorem c263 : chk 2000001 224 218 263 = true := by decide +kernel
theorem c264 : chk 2000001 224 218 264 = true := by decide +kernel
theorem c265 : chk 2000001 224 218 265 = true := by decide +kernel
theorem c266 : chk 2000001 224 218 266 = true := by decide +kernel
theorem c267 : chk 2000001 224 218 267 = true := by decide +kernel
theorem c268 : chk 2000001 224 218 268 = true := by decide +kernel
theorem c269 : chk 2000001 224 218 269 = true := by decide +kernel
theorem c270 : chk 2000001 224 218 270 = true := by decide +kernel
theorem c271 : chk 2000001 224 218 271 = true := by decide +kernel
theorem c272 : chk 2000001 224 218 272 = true := by decide +kernel
theorem c273 : chk 2000001 224 218 273 = true := by decide +kernel
theorem c274 : chk 2000001 224 218 274 = true := by decide +kernel
theorem c275 : chk 2000001 224 218 275 = true := by decide +kernel
theorem c276 : chk 2000001 224 218 276 = true := by decide +kernel
theorem c277 : chk 2000001 224 218 277 = true := by decide +kernel
theorem c278 : chk 2000001 224 218 278 = true := by decide +kernel
theorem c279 : chk 2000001 224 218 279 = true := by decide +kernel
theorem c280 : chk 2000001 224 218 280 = true := by decide +kernel
theorem c281 : chk 2000001 224 218 281 = true := by decide +kernel
theorem c282 : chk 2000001 224 218 282 = true := by decide +kernel
theorem c283 : chk 2000001 224 218 283 = true := by decide +kernel
theorem c284 : chk 2000001 224 218 284 = true := by decide +kernel
theorem c285 : chk 2000001 224 218 285 = true := by decide +kernel
theorem c286 : chk 2000001 224 218 286 = true := by decide +kernel
theorem c287 : chk 2000001 224 218 287 = true := by decide +kernel
theorem c288 : chk 2000001 224 218 288 = true := by decide +kernel
theorem c289 : chk 2000001 224 218 289 = true := by decide +kernel
theorem c290 : chk 2000001 224 218 290 = true := by decide +kernel
theorem c291 : chk 2000001 224 218 291 = true := by decide +kernel
theorem c292 : chk 2000001 224 218 292 = true := by decide +kernel
theorem c293 : chk 2000001 224 218 293 = true := by decide +kernel
theorem c294 : chk 2000001 224 218 294 = true := by decide +kernel
theorem c295 : chk 2000001 224 218 295 = true := by decide +kernel
theorem c296 : chk 2000001 224 218 296 = true := by decide +kernel
theorem c297 : chk 2000001 224 218 297 = true := by decide +kernel
theorem c298 : chk 2000001 224 218 298 = true := by decide +kernel
theorem c299 : chk 2000001 224 218 299 = true := by decide +kernel
theorem c300 : chk 2000001 224 218 300 = true := by decide +kernel
theorem c301 : chk 2000001 224 218 301 = true := by decide +kernel
theorem c302 : chk 2000001 224 218 302 = true := by decide +kernel
theorem c303 : chk 2000001 224 218 303 = true := by decide +kernel
theorem c304 : chk 2000001 224 218 304 = true := by decide +kernel
theorem c305 : chk 2000001 224 218 305 = true := by decide +kernel
theorem c306 : chk 2000001 224 218 306 = true := by decide +kernel
theorem c307 : chk 2000001 224 218 307 = true := by decide +kernel
theorem c308 : chk 2000001 224 218 308 = true := by decide +kernel
theorem c309 : chk 2000001 224 218 309 = true := by decide +kernel
theorem c310 : chk 2000001 224 218 310 = true := by decide +kernel
theorem c311 : chk 2000001 224 218 311 = true := by decide +kernel
theorem c312 : chk 2000001 224 218 312 = true := by decide +kernel
theorem c313 : chk 2000001 224 218 313 = true := by decide +kernel
theorem c314 : chk 2000001 224 218 314 = true := by decide +kernel
theorem c315 : chk 2000001 224 218 315 = true := by decide +kernel
theorem c316 : chk 2000001 224 218 316 = true := by decide +kernel
theorem c317 : chk 2000001 224 218 317 = true := by decide +kernel
theorem c318 : chk 2000001 224 218 318 = true := by decide +kernel
theorem c319 : chk 2000001 224 218 319 = true := by decide +kernel
theorem c320 : chk 2000001 224 218 320 = true := by decide +kernel
theorem c321 : chk 2000001 224 218 321 = true := by decide +kernel
theorem c322 : chk 2000001 224 218 322 = true := by decide +kernel
theorem c323 : chk 2000001 224 218 323 = true := by decide +kernel
theorem c324 : chk 2000001 224 218 324 = true := by decide +kernel
theorem c325 : chk 2000001 224 218 325 = true := by decide +kernel
theorem c326 : chk 2000001 224 218 326 = true := by decide +kernel
theorem c327 : chk 2000001 224 218 327 = true := by decide +kernel
theorem c328 : chk 2000001 224 218 328 = true := by decide +kernel
theorem c329 : chk 2000001 224 218 329 = true := by decide +kernel
theorem c330 : chk 2000001 224 218 330 = true := by decide +kernel
theorem c331 : chk 2000001 224 218 331 = true := by decide +kernel
theorem c332 : chk 2000001 224 218 332 = true := by decide +kernel
theorem c333 : chk 2000001 224 218 333 = true := by decide +kernel
theorem c334 : chk 2000001 224 218 334 = true := by decide +kernel
theorem c335 : chk 2000001 224 218 335 = true := by decide +kernel
theorem c336 : chk 2000001 224 218 336 = true := by decide +kernel
theorem c337 : chk 2000001 224 218 337 = true := by decide +kernel
theorem c338 : chk 2000001 224 218 338 = true := by decide +kernel
theorem c339 : chk 2000001 224 218 339 = true := by decide +kernel
theorem c340 : chk 2000001 224 218 340 = true := by decide +kernel
theorem c341 : chk 2000001 224 218 341 = true := by decide +kernel
theorem c342 : chk 2000001 224 218 342 = true := by decide +kernel
theorem c343 : chk 2000001 224 218 343 = true := by decide +kernel
theorem c344 : chk 2000001 224 218 344 = true := by decide +kernel
theorem c345 : chk 2000001 224 218 345 = true := by decide +kernel
theorem c346 : chk 2000001 224 218 346 = true := by decide +kernel
theorem c347 : chk 2000001 224 218 347 = true := by decide +kernel
theorem c348 : chk 2000001 224 218 348 = true := by decide +kernel
theorem c349 : chk 2000001 224 218 349 = true := by decide +kernel
theorem c350 : chk 2000001 224 218 350 = true := by decide +kernel
theorem c351 : chk 2000001 224 218 351 = true := by decide +kernel
theorem c352 : chk 2000001 224 218 352 = true := by decide +kernel
theorem c353 : chk 2000001 224 218 353 = true := by decide +kernel
theorem c354 : chk 2000001 224 218 354 = true := by decide +kernel
theorem c355 : chk 2000001 224 218 355 = true := by decide +kernel
theorem c356 : chk 2000001 224 218 356 = true := by decide +kernel
theorem c357 : chk 2000001 224 218 357 = true := by decide +kernel
theorem c358 : chk 2000001 224 218 358 = true := by decide +kernel
theorem c359 : chk 2000001 224 218 359 = true := by decide +kernel
theorem c360 : chk 2000001 224 218 360 = true := by decide +kernel
theorem c361 : chk 2000001 224 218 361 = true := by decide +kernel
theorem c362 : chk 2000001 224 218 362 = true := by decide +kernel
theorem c363 : chk 2000001 224 218 363 = true := by decide +kernel
theorem c364 : chk 2000001 224 218 364 = true := by decide +kernel
theorem c365 : chk 2000001 224 218 365 = true := by decide +kernel
theorem c366 : chk 2000001 224 218 366 = true := by decide +kernel
theorem c367 : chk 2000001 224 218 367 = true := by decide +kernel
theorem c368 : chk 2000001 224 218 368 = true := by decide +kernel
theorem c369 : chk 2000001 224 218 369 = true := by decide +kernel
theorem c370 : chk 2000001 224 218 370 = true := by decide +kernel
theorem c371 : chk 2000001 224 218 371 = true := by decide +kernel
theorem c372 : chk 2000001 224 218 372 = true := by decide +kernel
theorem c373 : chk 2000001 224 218 373 = true := by decide +kernel
theorem c374 : chk 2000001 224 218 374 = true := by decide +kernel
theorem c375 : chk 2000001 224 218 375 = true := by decide +kernel
theorem c376 : chk 2000001 224 218 376 = true := by decide +kernel
theorem c377 : chk 2000001 224 218 377 = true := by decide +kernel
theorem c378 : chk 2000001 224 218 378 = true := by decide +kernel
theorem c379 : chk 2000001 224 218 379 = true := by decide +kernel
theorem c380 : chk 2000001 224 218 380 = true := by decide +kernel
theorem c381 : chk 2000001 224 218 381 = true := by decide +kernel
theorem c382 : chk 2000001 224 218 382 = true := by decide +kernel
theorem c383 : chk 2000001 224 218 383 = true := by decide +kernel
theorem c384 : chk 2000001 224 218 384 = true := by decide +kernel
theorem c385 : chk 2000001 224 218 385 = true := by decide +kernel
theorem c386 : chk 2000001 224 218 386 = true := by decide +kernel
theorem c387 : chk 2000001 224 218 387 = true := by decide +kernel
theorem c388 : chk 2000001 224 218 388 = true := by decide +kernel
theorem c389 : chk 2000001 224 218 389 = true := by decide +kernel
theorem c390 : chk 2000001 224 218 390 = true := by decide +kernel
theorem c391 : chk 2000001 224 218 391 = true := by decide +kernel
theorem c392 : chk 2000001 224 218 392 = true := by decide +kernel
theorem c393 : chk 2000001 224 218 393 = true := by decide +kernel
theorem c394 : chk 2000001 224 218 394 = true := by decide +kernel
theorem c395 : chk 2000001 224 218 395 = true := by decide +kernel
theorem c396 : chk 2000001 224 218 396 = true := by decide +kernel
theorem c397 : chk 2000001 224 218 397 = true := by decide +kernel
theorem c398 : chk 2000001 224 218 398 = true := by decide +kernel
theorem c399 : chk 2000001 224 218 399 = true := by decide +kernel
theorem c400 : chk 2000001 224 218 400 = true := by decide +kernel
theorem c401 : chk 2000001 224 218 401 = true := by decide +kernel
theorem c402 : chk 2000001 224 218 402 = true := by decide +kernel
theorem c403 : chk 2000001 224 218 403 = true := by decide +kernel
theorem c404 : chk 2000001 224 218 404 = true := by decide +kernel
theorem c405 : chk 2000001 224 218 405 = true := by decide +kernel
theorem c406 : chk 2000001 224 218 406 = true := by decide +kernel
theorem c407 : chk 2000001 224 218 407 = true := by decide +kernel
theorem c408 : chk 2000001 224 218 408 = true := by decide +kernel
theorem c409 : chk 2000001 224 218 409 = true := by decide +kernel
theorem c410 : chk 2000001 224 218 410 = true := by decide +kernel
theorem c411 : chk 2000001 224 218 411 = true := by decide +kernel
theorem c412 : chk 2000001 224 218 412 = true := by decide +kernel
theorem c413 : chk 2000001 224 218 413 = true := by decide +kernel
theorem c414 : chk 2000001 224 218 414 = true := by decide +kernel
theorem c415 : chk 2000001 224 218 415 = true := by decide +kernel
theorem c416 : chk 2000001 224 218 416 = true := by decide +kernel
theorem c417 : chk 2000001 224 218 417 = true := by decide +kernel
theorem c418 : chk 2000001 224 218 418 = true := by decide +kernel
theorem c419 : chk 2000001 224 218 419 = true := by decide +kernel
theorem c420 : chk 2000001 224 218 420 = true := by decide +kernel
theorem c421 : chk 2000001 224 218 421 = true := by decide +kernel
theorem c422 : chk 2000001 224 218 422 = true := by decide +kernel
theorem c423 : chk 2000001 224 218 423 = true := by decide +kernel
theorem c424 : chk 2000001 224 218 424 = true := by decide +kernel
theorem c425 : chk 2000001 224 218 425 = true := by decide +kernel
theorem c426 : chk 2000001 224 218 426 = true := by decide +kernel
theorem c427 : chk 2000001 224 218 427 = true := by decide +kernel
theorem c428 : chk 2000001 224 218 428 = true := by decide +kernel
theorem c429 : chk 2000001 224 218 429 = true := by decide +kernel
theorem c430 : chk 2000001 224 218 430 = true := by decide +kernel
theorem c431 : chk 2000001 224 218 431 = true := by decide +kernel
theorem c432 : chk 2000001 224 218 432 = true := by decide +kernel
theorem c433 : chk 2000001 224 218 433 = true := by decide +kernel
theorem c434 : chk 2000001 224 218 434 = true := by decide +kernel
theorem c435 : chk 2000001 224 218 435 = true := by decide +kernel
theorem c436 : chk 2000001 224 218 436 = true := by decide +kernel
theorem c437 : chk 2000001 224 218 437 = true := by decide +kernel
theorem c438 : chk 2000001 224 218 438 = true := by decide +kernel
theorem c439 : chk 2000001 224 218 439 = true := by decide +kernel
theorem c440 : chk 2000001 224 218 440 = true := by decide +kernel
theorem c441 : chk 2000001 224 218 441 = true := by decide +kernel
theorem c442 : chk 2000001 224 218 442 = true := by decide +kernel
theorem c443 : chk 2000001 224 218 443 = true := by decide +kernel
theorem c444 : chk 2000001 224 218 444 = true := by decide +kernel
theorem c445 : chk 2000001 224 218 445 = true := by decide +kernel
theorem c446 : chk 2000001 224 218 446 = true := by decide +kernel
theorem c447 : chk 2000001 224 218 447 = true := by decide +kernel
theorem c448 : chk 2000001 224 218 448 = true := by decide +kernel
theorem c449 : chk 2000001 224 218 449 = true := by decide +kernel
theorem c450 : chk 2000001 224 218 450 = true := by decide +kernel
theorem c451 : chk 2000001 224 218 451 = true := by decide +kernel
theorem c452 : chk 2000001 224 218 452 = true := by decide +kernel
theorem c453 : chk 2000001 224 218 453 = true := by decide +kernel
theorem c454 : chk 2000001 224 218 454 = true := by decide +kernel
theorem c455 : chk 2000001 224 218 455 = true := by decide +kernel
theorem c456 : chk 2000001 224 218 456 = true := by decide +kernel
theorem c457 : chk 2000001 224 218 457 = true := by decide +kernel
theorem c458 : chk 2000001 224 218 458 = true := by decide +kernel
theorem c459 : chk 2000001 224 218 459 = true := by decide +kernel
theorem c460 : chk 2000001 224 218 460 = true := by decide +kernel
theorem c461 : chk 2000001 224 218 461 = true := by decide +kernel
theorem c462 : chk 2000001 224 218 462 = true := by decide +kernel
theorem c463 : chk 2000001 224 218 463 = true := by decide +kernel
theorem c464 : chk 2000001 224 218 464 = true := by decide +kernel
theorem c465 : chk 2000001 224 218 465 = true := by decide +kernel
theorem c466 : chk 2000001 224 218 466 = true := by decide +kernel
theorem c467 : chk 2000001 224 218 467 = true := by decide +kernel
theorem c468 : chk 2000001 224 218 468 = true := by decide +kernel
theorem c469 : chk 2000001 224 218 469 = true := by decide +kernel
theorem c470 : chk 2000001 224 218 470 = true := by decide +kernel
theorem c471 : chk 2000001 224 218 471 = true := by decide +kernel
theorem c472 : chk 2000001 224 218 472 = true := by decide +kernel
theorem c473 : chk 2000001 224 218 473 = true := by decide +kernel
theorem c474 : chk 2000001 224 218 474 = true := by decide +kernel
theorem c475 : chk 2000001 224 218 475 = true := by decide +kernel
theorem c476 : chk 2000001 224 218 476 = true := by decide +kernel
theorem c477 : chk 2000001 224 218 477 = true := by decide +kernel
theorem c478 : chk 2000001 224 218 478 = true := by decide +kernel
theorem c479 : chk 2000001 224 218 479 = true := by decide +kernel
theorem c480 : chk 2000001 224 218 480 = true := by decide +kernel
theorem c481 : chk 2000001 224 218 481 = true := by decide +kernel
theorem c482 : chk 2000001 224 218 482 = true := by decide +kernel
theorem c483 : chk 2000001 224 218 483 = true := by decide +kernel
theorem c484 : chk 2000001 224 218 484 = true := by decide +kernel
theorem c485 : chk 2000001 224 218 485 = true := by decide +kernel
theorem c486 : chk 2000001 224 218 486 = true := by decide +kernel
theorem c487 : chk 2000001 224 218 487 = true := by decide +kernel
theorem c488 : chk 2000001 224 218 488 = true := by decide +kernel
theorem c489 : chk 2000001 224 218 489 = true := by decide +kernel
theorem c490 : chk 2000001 224 218 490 = true := by decide +kernel
theorem c491 : chk 2000001 224 218 491 = true := by decide +kernel
theorem c492 : chk 2000001 224 218 492 = true := by decide +kernel
theorem c493 : chk 2000001 224 218 493 = true := by decide +kernel
theorem c494 : chk 2000001 224 218 494 = true := by decide +kernel
theorem c495 : chk 2000001 224 218 495 = true := by decide +kernel
theorem c496 : chk 2000001 224 218 496 = true := by decide +kernel
theorem c497 : chk 2000001 224 218 497 = true := by decide +kernel
theorem c498 : chk 2000001 224 218 498 = true := by decide +kernel
theorem c499 : chk 2000001 224 218 499 = true := by decide +kernel

theorem all (j : Nat) (hj : j < 500) : chk 2000001 224 218 j = true := by
  interval_cases j
  · exact c0
  · exact c1
  · exact c2
  · exact c3
  · exact c4
  · exact c5
  · exact c6
  · exact c7
  · exact c8
  · exact c9
  · exact c10
  · exact c11
  · exact c12
  · exact c13
  · exact c14
  · exact c15
  · exact c16
  · exact c17
  · exact c18
  · exact c19
  · exact c20
  · exact c21
  · exact c22
  · exact c23
  · exact c24
  · exact c25
  · exact c26
  · exact c27
  · exact c28
  · exact c29
  · exact c30
  · exact c31
  · exact c32
  · exact c33
  · exact c34
  · exact c35
  · exact c36
  · exact c37
  · exact c38
  · exact c39
  · exact c40
  · exact c41
  · exact c42
  · exact c43
  · exact c44
  · exact c45
  · exact c46
  · exact c47
  · exact c48
  · exact c49
  · exact c50
  · exact c51
  · exact c52
  · exact c53
  · exact c54
  · exact c55
  · exact c56
  · exact c57
  · exact c58
  · exact c59
  · exact c60
  · exact c61
  · exact c62
  · exact c63
  · exact c64
  · exact c65
  · exact c66
  · exact c67
  · exact c68
  · exact c69
  · exact c70
  · exact c71
  · exact c72
  · exact c73
  · exact c74
  · exact c75
  · exact c76
  · exact c77
  · exact c78
  · exact c79
  · exact c80
  · exact c81
  · exact c82
  · exact c83
  · exact c84
  · exact c85
  · exact c86
  · exact c87
  · exact c88
  · exact c89
  · exact c90
  · exact c91
  · exact c92
  · exact c93
  · exact c94
  · exact c95
  · exact c96
  · exact c97
  · exact c98
  · exact c99
  · exact c100
  · exact c101
  · exact c102
  · exact c103
  · exact c104
  · exact c105
  · exact c106
  · exact c107
  · exact c108
  · exact c109
  · exact c110
  · exact c111
  · exact c112
  · exact c113
  · exact c114
  · exact c115
  · exact c116
  · exact c117
  · exact c118
  · exact c119
  · exact c120
  · exact c121
  · exact c122
  · exact c123
  · exact c124
  · exact c125
  · exact c126
  · exact c127
  · exact c128
  · exact c129
  · exact c130
  · exact c131
  · exact c132
  · exact c133
  · exact c134
  · exact c135
  · exact c136
  · exact c137
  · exact c138
  · exact c139
  · exact c140
  · exact c141
  · exact c142
  · exact c143
  · exact c144
  · exact c145
  · exact c146
  · exact c147
  · exact c148
  · exact c149
  · exact c150
  · exact c151
  · exact c152
  · exact c153
  · exact c154
  · exact c155
  · exact c156
  · exact c157
  · exact c158
  · exact c159
  · exact c160
  · exact c161
  · exact c162
  · exact c163
  · exact c164
  · exact c165
  · exact c166
  · exact c167
  · exact c168
  · exact c169
  · exact c170
  · exact c171
  · exact c172
  · exact c173
  · exact c174
  · exact c175
  · exact c176
  · exact c177
  · exact c178
  · exact c179
  · exact c180
  · exact c181
  · exact c182
  · exact c183
  · exact c184
  · exact c185
  · exact c186
  · exact c187
  · exact c188
  · exact c189
  · exact c190
  · exact c191
  · exact c192
  · exact c193
  · exact c194
  · exact c195
  · exact c196
  · exact c197
  · exact c198
  · exact c199
  · exact c200
  · exact c201
  · exact c202
  · exact c203
  · exact c204
  · exact c205
  · exact c206
  · exact c207
  · exact c208
  · exact c209
  · exact c210
  · exact c211
  · exact c212
  · exact c213
  · exact c214
  · exact c215
  · exact c216
  · exact c217
  · exact c218
  · exact c219
  · exact c220
  · exact c221
  · exact c222
  · exact c223
  · exact c224
  · exact c225
  · exact c226
  · exact c227
  · exact c228
  · exact c229
  · exact c230
  · exact c231
  · exact c232
  · exact c233
  · exact c234
  · exact c235
  · exact c236
  · exact c237
  · exact c238
  · exact c239
  · exact c240
  · exact c241
  · exact c242
  · exact c243
  · exact c244
  · exact c245
  · exact c246
  · exact c247
  · exact c248
  · exact c249
  · exact c250
  · exact c251
  · exact c252
  · exact c253
  · exact c254
  · exact c255
  · exact c256
  · exact c257
  · exact c258
  · exact c259
  · exact c260
  · exact c261
  · exact c262
  · exact c263
  · exact c264
  · exact c265
  · exact c266
  · exact c267
  · exact c268
  · exact c269
  · exact c270
  · exact c271
  · exact c272
  · exact c273
  · exact c274
  · exact c275
  · exact c276
  · exact c277
  · exact c278
  · exact c279
  · exact c280
  · exact c281
  · exact c282
  · exact c283
  · exact c284
  · exact c285
  · exact c286
  · exact c287
  · exact c288
  · exact c289
  · exact c290
  · exact c291
  · exact c292
  · exact c293
  · exact c294
  · exact c295
  · exact c296
  · exact c297
  · exact c298
  · exact c299
  · exact c300
  · exact c301
  · exact c302
  · exact c303
  · exact c304
  · exact c305
  · exact c306
  · exact c307
  · exact c308
  · exact c309
  · exact c310
  · exact c311
  · exact c312
  · exact c313
  · exact c314
  · exact c315
  · exact c316
  · exact c317
  · exact c318
  · exact c319
  · exact c320
  · exact c321
  · exact c322
  · exact c323
  · exact c324
  · exact c325
  · exact c326
  · exact c327
  · exact c328
  · exact c329
  · exact c330
  · exact c331
  · exact c332
  · exact c333
  · exact c334
  · exact c335
  · exact c336
  · exact c337
  · exact c338
  · exact c339
  · exact c340
  · exact c341
  · exact c342
  · exact c343
  · exact c344
  · exact c345
  · exact c346
  · exact c347
  · exact c348
  · exact c349
  · exact c350
  · exact c351
  · exact c352
  · exact c353
  · exact c354
  · exact c355
  · exact c356
  · exact c357
  · exact c358
  · exact c359
  · exact c360
  · exact c361
  · exact c362
  · exact c363
  · exact c364
  · exact c365
  · exact c366
  · exact c367
  · exact c368
  · exact c369
  · exact c370
  · exact c371
  · exact c372
  · exact c373
  · exact c374
  · exact c375
  · exact c376
  · exact c377
  · exact c378
  · exact c379
  · exact c380
  · exact c381
  · exact c382
  · exact c383
  · exact c384
  · exact c385
  · exact c386
  · exact c387
  · exact c388
  · exact c389
  · exact c390
  · exact c391
  · exact c392
  · exact c393
  · exact c394
  · exact c395
  · exact c396
  · exact c397
  · exact c398
  · exact c399
  · exact c400
  · exact c401
  · exact c402
  · exact c403
  · exact c404
  · exact c405
  · exact c406
  · exact c407
  · exact c408
  · exact c409
  · exact c410
  · exact c411
  · exact c412
  · exact c413
  · exact c414
  · exact c415
  · exact c416
  · exact c417
  · exact c418
  · exact c419
  · exact c420
  · exact c421
  · exact c422
  · exact c423
  · exact c424
  · exact c425
  · exact c426
  · exact c427
  · exact c428
  · exact c429
  · exact c430
  · exact c431
  · exact c432
  · exact c433
  · exact c434
  · exact c435
  · exact c436
  · exact c437
  · exact c438
  · exact c439
  · exact c440
  · exact c441
  · exact c442
  · exact c443
  · exact c444
  · exact c445
  · exact c446
  · exact c447
  · exact c448
  · exact c449
  · exact c450
  · exact c451
  · exact c452
  · exact c453
  · exact c454
  · exact c455
  · exact c456
  · exact c457
  · exact c458
  · exact c459
  · exact c460
  · exact c461
  · exact c462
  · exact c463
  · exact c464
  · exact c465
  · exact c466
  · exact c467
  · exact c468
  · exact c469
  · exact c470
  · exact c471
  · exact c472
  · exact c473
  · exact c474
  · exact c475
  · exact c476
  · exact c477
  · exact c478
  · exact c479
  · exact c480
  · exact c481
  · exact c482
  · exact c483
  · exact c484
  · exact c485
  · exact c486
  · exact c487
  · exact c488
  · exact c489
  · exact c490
  · exact c491
  · exact c492
  · exact c493
  · exact c494
  · exact c495
  · exact c496
  · exact c497
  · exact c498
  · exact c499

theorem main (k : Nat) (h1 : 62588 ≤ k) (h2 : k ≤ 10 ^ 9) : 0 ∈ Nat.digits 10 (2 ^ k) := by
  have hj : k / 2000001 < 500 := by omega
  have e : 2000001 * (k / 2000001) + k % 2000001 = k := Nat.div_add_mod k 2000001
  have hk : 10 ^ 218 ≤ 2 ^ k := by
    calc 10 ^ 218 ≤ (2 ^ 4) ^ 218 := Nat.pow_le_pow_left (by norm_num) _
      _ = 2 ^ 872 := by rw [← pow_mul]
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
  have := chk_sound 2000001 224 218 (k / 2000001) (k % 2000001) (all _ hj) (by norm_num)
    (Nat.mod_lt _ (by norm_num)) (by rw [e]; exact hk)
  rwa [e] at this

end A7377

theorem OMA.solution : OMA.R_oeis_a007377_R1.H1 := by
  intro k h1 h2
  exact A7377.main k h1 h2
