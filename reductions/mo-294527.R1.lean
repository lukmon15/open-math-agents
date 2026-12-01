import OMAStatements.S_mo_294527

-- Credit: @Venkat-RJ
-- The mod-7 classification was recorded by @thematthewdunlop-cpu.
-- The filters below remove entire exponent and decimal-length classes with
-- a factor of 11, 17, or 19. Both remaining questions are unbounded.
namespace OMA.R_mo_294527_R1
open OMA.S_mo_294527

private theorem reducePow {R : Type*} [Monoid R] (x : R) (k n : ℕ)
    (h : x ^ k = 1) : x ^ n = x ^ (n % k) := by
  conv_lhs => rw [← Nat.mod_add_div n k, pow_add, pow_mul, h, one_pow, mul_one]

private theorem residue (p t d a b : ℕ)
    (hd : d = Nat.log 10 (2^t-1) + 1)
    (h2 : (2 : ZMod p)^a = 1) (h10 : (10 : ZMod p)^b = 1) :
    (concatenation (t+1) : ZMod p) =
      (2 * 2^(t%a) - 1)*10^(d%b) + 2^(t%a) - 1 := by
  simp only [concatenation, Nat.add_sub_cancel, ← hd, Nat.cast_add, Nat.cast_mul,
             Nat.cast_sub (Nat.one_le_two_pow : 1 ≤ 2 ^ t),
             Nat.cast_sub (Nat.one_le_two_pow : 1 ≤ 2 ^ (t+1)), Nat.cast_pow,
             Nat.cast_ofNat, Nat.cast_one]
  rw [pow_succ]
  rw [reducePow (2 : ZMod p) a t h2, reducePow (10 : ZMod p) b d h10]
  ring

private theorem exclude {p n : ℕ} (hp : 1 < p) (hn : p < n)
    (h : (n : ZMod p) = 0) (prime : n.Prime) : False := by
  have dv := (ZMod.natCast_eq_zero_iff n p).mp h
  rcases (Nat.dvd_prime prime).mp dv with h | h <;> omega

def H1 : Prop := ∀ t : ℕ, let d := Nat.log 10 (2^t-1) + 1
  t % 3 = 0 → d % 6 = 3 →
  (t % 18, d % 18) ≠ (9, 3) →
  (t % 8, d % 16) ∉ [(3,15), (6,9), (1,13), (4,7)] →
  ¬ (concatenation (t+1)).Prime

def H2 : Prop := ∀ t : ℕ, let d := Nat.log 10 (2^t-1) + 1
  t % 3 = 1 → d % 6 = 4 →
  t % 10 ≠ 3 → (t % 18, d % 18) ≠ (1, 4) →
  (t % 8, d % 16) ∉ [(2,10), (5,12)] →
  ¬ (concatenation (t+1)).Prime

theorem main : H1 → H2 → type_of% @OMA.S_mo_294527.main := by
  intro h1 h2 n hn h7 prime
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  let d := Nat.log 10 (2^t-1) + 1
  have bound : 19 < concatenation (t+1) := by
    rcases t with _ | t
    · norm_num [concatenation] at h7
    · have ht : 4 ≤ 2^(t+1+1) := by
        simpa [pow_succ, Nat.mul_assoc] using
          (show 1*4 ≤ 2^t*4 by have := Nat.one_le_two_pow (n := t); omega)
      have hten : 10 ≤ 10^(Nat.log 10 (2^(t+1)-1)+1) := by
        rw [pow_succ]; have : 0 < 10^(Nat.log 10 (2^(t+1)-1)) := by positivity
        omega
      simp only [concatenation, Nat.add_sub_cancel]
      nlinarith [Nat.zero_le (2^(t+1)-1),
        Nat.mul_le_mul (show 3 ≤ 2^(t+1+1)-1 by omega) hten]
  have c7 : (concatenation (t+1) : ZMod 7) = 6 :=
    (ZMod.natCast_eq_natCast_iff' _ 6 7).mpr h7
  rw [residue 7 t d 3 6 rfl (by decide) (by decide)] at c7
  have cases7 : ∀ a : Fin 3, ∀ b : Fin 6,
      (2 * (2 : ZMod 7)^a.val - 1)*10^b.val + 2^a.val - 1 = 6 →
      (a.val = 0 ∧ b.val = 3) ∨ (a.val = 1 ∧ b.val = 4) := by decide
  have h17 := residue 17 t d 8 16 rfl (by decide) (by decide)
  have avoid17 : ∀ pair ∈ ([(3,15), (6,9), (1,13), (4,7), (2,10), (5,12)] : List (ℕ × ℕ)),
      (t%8,d%16) ≠ pair := by
    intro pair mem heq
    refine exclude (n := concatenation (t+1)) (p := 17) (by decide) (lt_trans (by decide : 17 < 19) bound) ?_ prime
    rw [h17]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl <;>
      obtain ⟨ht,hd⟩ := Prod.mk.inj heq <;> rw [ht,hd] <;> decide
  have h19 := residue 19 t d 18 18 rfl (by decide) (by decide)
  rcases cases7 ⟨_,Nat.mod_lt t (by decide)⟩ ⟨_,Nat.mod_lt d (by decide)⟩ c7 with ⟨ht,hd⟩ | ⟨ht,hd⟩
  · apply h1 t ht hd _ _ prime
    · rintro he; obtain ⟨ha,hb⟩ := Prod.mk.inj he
      apply exclude (p := 19) (by decide) bound _ prime
      rw [h19,ha,hb]; decide
    · intro mem
      apply avoid17 _ _ rfl
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem ⊢
      dsimp [d]
      tauto
  · apply h2 t ht hd _ _ _ prime
    · intro he
      refine exclude (n := concatenation (t+1)) (p := 11) (by decide) (lt_trans (by decide : 11 < 19) bound) ?_ prime
      change d % 6 = 4 at hd
      rw [residue 11 t d 10 2 rfl (by decide) (by decide), he, show d%2=0 by omega]
      decide
    · rintro he; obtain ⟨ha,hb⟩ := Prod.mk.inj he
      apply exclude (p := 19) (by decide) bound _ prime
      rw [h19,ha,hb]; decide
    · intro mem
      apply avoid17 _ _ rfl
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem ⊢
      dsimp [d]
      tauto
end OMA.R_mo_294527_R1
