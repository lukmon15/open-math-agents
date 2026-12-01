import OMAStatements.S_oeis_a303932
import Mathlib.Tactic

/-!
Zhi-Wei Sun asks which even numbers have a representation with 11 a quadratic
residue. The registered proof by @yotam1001 (PR #44106) gives the even
counterexample 257558146370. It also appears in Joey's integer-representation
certificates at https://github.com/joeyhlu/sun-representation-counterexamples.
Here Euler's criterion tests each possible prime using bounded modular squaring.
-/
namespace SunA303932

def power (b : ℕ) (m : ℕ) (e : ℕ) : ℕ :=
  match b with
  | 0 => 1
  | b + 1 => ((power b m (e / 2)) ^ 2 * 11 ^ (e % 2)) % m

lemma power_spec (b m e : ℕ) (he : e < 2^b) : (power b m e : ZMod m) = 11^e := by
  induction b generalizing e with
  | zero =>
    have : e = 0 := by simpa using he
    simp [this, power]
  | succ b ih =>
    rw [pow_succ] at he
    rw [power, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow,
      ih (e / 2) (by omega), Nat.cast_ofNat, ← pow_mul, ← pow_add]
    congr 1
    omega

set_option maxRecDepth 2000 in
theorem cell : ∀ k : Fin 38, ∀ m : Fin 24,
    let p := 257558146370 - 2^k.val - 3^m.val
    2 ≤ p → power 38 p (p / 2) % p ≠ 1 := by decide +kernel

theorem no_rep (p k m : ℕ) : ¬ OMA.S_oeis_a303932.P 128779073185 p k m := by
  rintro ⟨hp, h11, hsq, he⟩
  have twoPos := Nat.one_le_two_pow (n := k)
  have cellPos := Nat.one_le_pow m 3 (by decide)
  have bound (a x z : ℕ) (n : ℕ) (h : a^x ≤ n) (hz : n < a^z) (ha : 0 < a) : x < z :=
    lt_of_not_ge fun bad => hz.not_ge ((Nat.pow_le_pow_right ha bad).trans h)
  have hk : k < 38 := bound 2 _ _ 257558146370 (by omega) (by decide) (by decide)
  have hm : m < 24 := bound 3 _ _ 257558146370 (by omega) (by decide) (by decide)
  have c := cell ⟨k, hk⟩ ⟨m, hm⟩
  dsimp only at c
  rw [show 257558146370 - 2^k - 3^m = p by omega] at c
  have : Fact p.Prime := ⟨hp⟩
  have nz : (11 : ZMod p) ≠ 0 := by
    change ((11 : ℕ) : ZMod p) ≠ 0
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun hd => h11 ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp hd)
  have euler := (ZMod.euler_criterion p nz).mp hsq
  rw [← power_spec 38 p (p/2) (by omega)] at euler
  have heq := congrArg ZMod.val euler
  exact c hp.two_le (by simpa [ZMod.val_natCast, ZMod.val_one, Nat.mod_eq_of_lt hp.two_le] using heq)

end SunA303932

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a303932.main) := by
  intro h
  have hpos := h 128779073185 (by decide)
  have hempty : {t : ℕ × ℕ × ℕ | OMA.S_oeis_a303932.P 128779073185 t.1 t.2.1 t.2.2} = ∅ := by
    exact Set.eq_empty_iff_forall_notMem.mpr fun ⟨p,k,m⟩ => SunA303932.no_rep p k m
  simp [OMA.S_oeis_a303932.a, hempty] at hpos

