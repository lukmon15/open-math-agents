import OMAStatements.S_oeis_a083677

/-!
# A083677: a bounded wheel versus a large-divisor cover

A row is indexed by i = n-1. On a fixed width its value is B+A*k. H1 is a
bounded local sieve problem. H2 is a covering problem for the remaining
prime divisors on the union of the surviving widths. Each is necessary; no
uniform short-interval assertion about *individual* widths is assumed.
The formal wheel bound concerns extrapolation of a fixed polynomial: it does
not license substituting a separator whose actual decimal width is different.
-/
namespace OMA.R_oeis_a083677_R1

open OMA.S_oeis_a083677

/-- The pair is ordered (constant, slope); k=0 is a one-digit separator. -/
theorem affine_bridge (P : ℕ → ℕ) (hP : ∀ j, P j = Nat.nth Nat.Prime j)
    (i k : ℕ) :
    let C : ℕ → ℕ × ℕ := Nat.rec (2,0) fun j v =>
      let p := P (j+1); let t := 10 ^ digitLen p; let d := 10 ^ digitLen k
      (v.1*d*t+p, (v.2*d+1)*t)
    (C i).1 + (C i).2*k = f (i+1) k := by
  let C : ℕ → ℕ × ℕ := Nat.rec (2,0) fun j v =>
    let p := P (j+1); let t := 10 ^ digitLen p; let d := 10 ^ digitLen k
    (v.1*d*t+p, (v.2*d+1)*t)
  change (C i).1 + (C i).2*k = _
  induction i with
  | zero => simp [C, f]
  | succ i ih =>
    change (C i).1 * 10^digitLen k * 10^digitLen (P (i+1)) + P (i+1) +
      ((C i).2 * 10^digitLen k + 1) * 10^digitLen (P (i+1)) * k =
      concat10 (concat10 (f (i+1) k) k) (Nat.nth Nat.Prime (i+1))
    rw [← ih, hP]
    unfold concat10
    ring

private theorem concat_mod_three (x y : ℕ) : concat10 x y ≡ x+y [MOD 3] := by
  have h : 10 ≡ 1 [MOD 3] := by decide
  simpa [concat10] using ((h.pow (digitLen y)).mul_left x).add_right y

theorem row_mod_three (i k : ℕ) :
    f (i+1) k ≡ sumFirstPrimes (i+1) + i*k [MOD 3] := by
  induction i with
  | zero => simp [f, sumFirstPrimes, Nat.ModEq]
  | succ i ih =>
    calc
      f (i+1+1) k ≡ concat10 (f (i+1) k) k + Nat.nth Nat.Prime (i+1) [MOD 3] :=
        concat_mod_three _ _
      _ ≡ (sumFirstPrimes (i+1) + i*k + k) + Nat.nth Nat.Prime (i+1) [MOD 3] :=
        ((concat_mod_three _ _).trans (ih.add_right k)).add_right _
      _ = _ := by simp only [sumFirstPrimes, Finset.sum_range_succ, Nat.succ_mul]; ring

/-- Necessity uses just the actual one-digit offsets 0 and 1. -/
theorem exact_three_obstruction (i : ℕ) :
    (∀ k, 3 ∣ f (i+1) k) ↔ (i+1)%3 = 1 ∧ sumFirstPrimes (i+1)%3 = 0 := by
  constructor
  · intro h
    have z := ((row_mod_three i 0).symm.trans (Nat.modEq_zero_iff_dvd.2 (h 0)))
    have u := ((row_mod_three i 1).symm.trans (Nat.modEq_zero_iff_dvd.2 (h 1)))
    simp only [Nat.ModEq, mul_zero, add_zero, mul_one, Nat.zero_mod] at z u
    omega
  · rintro ⟨hi, hs⟩ k
    have hm : i ≡ 0 [MOD 3] := by change i%3 = 0; omega
    have hz : sumFirstPrimes (i+1) ≡ 0 [MOD 3] := hs
    apply Nat.modEq_zero_iff_dvd.1
    exact (row_mod_three i k).trans (by simpa only [zero_mul, zero_add] using hz.add (hm.mul_right k))

/-- In *every* M consecutive extrapolated offsets of a primitive affine
polynomial there is a wheel survivor. Thus arbitrarily many disjoint blocks
supply distinct offsets, even for the factorial wheel. Dirichlet supplies one
unit residue; translation and reduction give the quantitative gap ≤ M. -/
theorem wheel_block {A B M : ℕ} (hA : 0 < A) (hBA : B.Coprime A) (hM : 0 < M) (L : ℕ) :
    ∃ k, L ≤ k ∧ k < L+M ∧ (B+A*k).Coprime M := by
  have hs : B+A*L ≡ B [MOD A] := by simp [Nat.ModEq]
  have hc : (B+A*L).Coprime A := hs.gcd_eq.trans hBA
  obtain ⟨p, hp, hprime, he⟩ := Nat.forall_exists_prime_gt_and_modEq (max M (B+A*L)) hA.ne' hc
  have hMp : M < p := lt_of_le_of_lt (le_max_left _ _) hp
  have hBp : B+A*L ≤ p := (le_max_right _ _).trans hp.le
  obtain ⟨t, ht⟩ := (Nat.modEq_iff_exists_eq_add hBp).1 he.symm
  have hm : B + A*(L+t%M) ≡ p [MOD M] := by
    rw [ht, Nat.mul_add]
    simpa only [Nat.add_assoc] using ((Nat.mod_modEq t M).mul_left A).add_left (B+A*L)
  refine ⟨L+t%M, by omega, Nat.add_lt_add_left (Nat.mod_lt t hM) L, hm.gcd_eq.trans ?_⟩
  exact hprime.coprime_iff_not_dvd.2 (fun hd => (not_le_of_gt hMp) (Nat.le_of_dvd hM hd))

/-- A prime hit cannot have a systematically obstructed width if 0<A<B. -/
theorem prime_width_primitive {A B k : ℕ} (hA : 0 < A) (hAB : A < B)
    (hp : (B+A*k).Prime) : B.Coprime A := by
  by_contra hn
  obtain ⟨q, hq, hB, hD⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
  have hqA := Nat.le_of_dvd hA hD
  have hd : q ∣ B + A*k := dvd_add hB (dvd_mul_of_dvd_left hD k)
  have he := (Nat.prime_dvd_prime_iff_eq hq hp).1 hd
  omega

private theorem step_bounds {a b d t p : ℕ} (hab : a < b) (hd : 0 < d)
    (ht : 0 < t) (hp : 0 < p) :
    (a*d+1)*t < b*d*t+p ∧ 0 < (a*d+1)*t ∧ p < b*d*t+p := by
  have h := Nat.mul_le_mul_right d (show a+1 ≤ b from hab)
  rw [Nat.add_mul, one_mul] at h
  have hh := Nat.mul_le_mul_right t (show a*d+1 ≤ b*d by omega)
  have hpos := Nat.mul_pos (Nat.mul_pos (show 0 < b by omega) hd) ht
  exact ⟨by omega, Nat.mul_pos (Nat.succ_pos _) ht, by omega⟩

/-- The extra local conditions lose no prime hits: after the first prime,
the slope is positive, the constant exceeds both the slope and the last
prime, and a prime hit is a unit modulo the last prime's factorial. -/
theorem local_conditions_necessary (P : ℕ → ℕ) (hp : ∀ j, 0 < P j) (w i k : ℕ) :
    let C : ℕ → ℕ × ℕ := Nat.rec (2,0) fun j v =>
      let p := P (j+1); let t := 10^digitLen p; let d := 10^w
      (v.1*d*t+p, (v.2*d+1)*t)
    let v := C (i+1); let x := v.1+v.2*k
    x.Prime → v.1.Coprime v.2 ∧ P (i+1) < x ∧ x.Coprime (P (i+1)).factorial := by
  let C : ℕ → ℕ × ℕ := Nat.rec (2,0) fun j v =>
    let p := P (j+1); let t := 10^digitLen p; let d := 10^w
    (v.1*d*t+p, (v.2*d+1)*t)
  have step (j : ℕ) (h : (C j).2 < (C j).1) :
      (C (j+1)).2 < (C (j+1)).1 ∧ 0 < (C (j+1)).2 ∧ P (j+1) < (C (j+1)).1 :=
    step_bounds (d := 10^w) (t := 10^digitLen (P (j+1))) h (by positivity) (by positivity) (hp _)
  have dom (j : ℕ) : (C j).2 < (C j).1 := by
    induction j with
    | zero => exact (by decide : (0 : ℕ) < 2)
    | succ j ih => exact (step j ih).1
  obtain ⟨hd, ha, hlast⟩ := step i (dom i)
  change ((C (i+1)).1 + (C (i+1)).2*k).Prime →
    (C (i+1)).1.Coprime (C (i+1)).2 ∧ P (i+1) < (C (i+1)).1 + (C (i+1)).2*k ∧
    ((C (i+1)).1 + (C (i+1)).2*k).Coprime (P (i+1)).factorial
  intro hx
  have hlt : P (i+1) < (C (i+1)).1 + (C (i+1)).2*k := by omega
  exact ⟨prime_width_primitive ha hd hx, hlt, hx.coprime_factorial_of_lt hlt⟩

/-- The smallest rows do not need a sieve. -/
theorem finite_bound (i : ℕ) (hi : i < 4) (h3 : i+1 ≠ 3) :
    ∃ k < (i+1)*Nat.nth Nat.Prime i, Nat.Prime (f (i+1) k) := by
  interval_cases i
  · exact ⟨0, by rw [Nat.nth_prime_zero_eq_two]; decide,
      by simpa only [f, Nat.nth_prime_zero_eq_two] using Nat.prime_two⟩
  · refine ⟨2, by rw [Nat.nth_prime_one_eq_three]; decide, ?_⟩
    have h : f 2 2 = 223 := by
      simp only [f, Nat.reduceAdd, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three, concat10] <;> decide
    rw [h]; norm_num
  · exact (h3 rfl).elim
  · refine ⟨1, by rw [Nat.nth_prime_three_eq_seven]; decide, ?_⟩
    have h : f 4 1 = 2131517 := by
      simp only [f, Nat.reduceAdd, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three,
        Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven, concat10] <;> decide
    rw [h]; norm_num

-- An actual local obstruction other than the one at 3: an entire infinite
-- class of digit widths at the sixth row has the fixed divisor 13.
theorem six_width_obstruction (k j : ℕ) (hw : digitLen k = 6*j+1) : 13 ∣ f 6 k := by
  have fifth : Nat.nth Nat.Prime 5 = 13 := Nat.nth_count (by decide : Nat.Prime 13)
  have hpow : (10 : ZMod 13) ^ digitLen k = 10 := by
    rw [hw, pow_add, pow_mul, show (10 : ZMod 13)^6 = 1 by decide]
    simp
  let step (x q t : ℕ) := (x * (10 ^ digitLen k) + k) * t + q
  have h : f 6 k = step (step (step (step (step 2 3 10) 5 10) 7 10) 11 100) 13 100 := by
    simp only [f, concat10, Nat.reduceAdd, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three,
      Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven, Nat.nth_prime_four_eq_eleven, fifth] <;> rfl
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  rw [h]
  dsimp only [step]
  push_cast
  rw [hpow]
  calc
    _ = (2030507011013 : ZMod 13) + 101010100100 * (k : ZMod 13) := by ring
    _ = 0 := by
      rw [show (2030507011013 : ZMod 13) = 0 by decide, show (101010100100 : ZMod 13) = 0 by decide]
      simp

/-- A finite local computation: there is a legal offset on a primitive width
with no prime divisor at most the last appended prime. -/
def H1 : Prop :=
  let P := Nat.nth Nat.Prime
  let C (w : ℕ) : ℕ → ℕ × ℕ := Nat.rec (2,0) fun j v =>
    let p := P (j+1); let t := 10^digitLen p; let d := 10^w
    (v.1*d*t+p, (v.2*d+1)*t)
  let V (i k : ℕ) := (C (digitLen k) i).1 + (C (digitLen k) i).2*k
  let S (i : ℕ) := (Finset.range ((i+1)*P i)).filter fun k =>
    let v := C (digitLen k) i
    v.1.Coprime v.2 ∧ P i < V i k ∧ (V i k).Coprime (P i).factorial
  ∀ i : ℕ, 4 ≤ i → ¬ ((i+1)%3 = 1 ∧ (∑ j ∈ Finset.range (i+1), P j)%3 = 0) →
    (S i).Nonempty

/-- On any locally populated eligible row, no finite family of tail primes
covers the survivors by their proper-small-factor residue classes. In
particular it is the union of all legal widths that matters. -/
def H2 : Prop :=
  let P := Nat.nth Nat.Prime
  let C (w : ℕ) : ℕ → ℕ × ℕ := Nat.rec (2,0) fun j v =>
    let p := P (j+1); let t := 10^digitLen p; let d := 10^w
    (v.1*d*t+p, (v.2*d+1)*t)
  let V (i k : ℕ) := (C (digitLen k) i).1 + (C (digitLen k) i).2*k
  let S (i : ℕ) := (Finset.range ((i+1)*P i)).filter fun k =>
    let v := C (digitLen k) i
    v.1.Coprime v.2 ∧ P i < V i k ∧ (V i k).Coprime (P i).factorial
  ∀ i : ℕ, 4 ≤ i → ¬ ((i+1)%3 = 1 ∧ (∑ j ∈ Finset.range (i+1), P j)%3 = 0) →
    (S i).Nonempty → ¬ ∃ Q : Finset ℕ,
      (∀ q ∈ Q, P i < q ∧ q.Prime) ∧
      ∀ k ∈ S i, ∃ q ∈ Q, q^2 ≤ V i k ∧ q ∣ V i k

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a083677.main := by
  intro h1 h2 n hn h3 hx
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  change ∃ k < (i+1)*Nat.nth Nat.Prime i, Nat.Prime (f (i+1) k)
  by_cases hsmall : i < 4
  · exact finite_bound i hsmall h3
  let P := Nat.nth Nat.Prime
  let C (w : ℕ) : ℕ → ℕ × ℕ := Nat.rec (2,0) fun j v =>
    let p := P (j+1); let t := 10^digitLen p; let d := 10^w
    (v.1*d*t+p, (v.2*d+1)*t)
  let V (i k : ℕ) := (C (digitLen k) i).1 + (C (digitLen k) i).2*k
  let S (i : ℕ) := (Finset.range ((i+1)*P i)).filter fun k =>
    let v := C (digitLen k) i
    v.1.Coprime v.2 ∧ P i < V i k ∧ (V i k).Coprime (P i).factorial
  have hP (j : ℕ) : P j = Nat.nth Nat.Prime j := rfl
  have hv (j k : ℕ) : V j k = f (j+1) k := affine_bridge P hP j k
  have he : ¬ ((i+1)%3 = 1 ∧ (∑ j ∈ Finset.range (i+1), P j)%3 = 0) := by
    exact hx
  have hi : 4 ≤ i := by omega
  have hS : (S i).Nonempty := h1 i hi he
  have hNC := h2 i hi he hS
  by_contra hnone
  apply hNC
  let q (k : ℕ) := (V i k).minFac
  let Q := (S i).image q
  have facts (k : ℕ) (hk : k ∈ S i) :
      P i < q k ∧ (q k).Prime ∧ (q k)^2 ≤ V i k ∧ q k ∣ V i k := by
    have hmem := Finset.mem_filter.mp hk
    have hb : k < (i+1)*P i := Finset.mem_range.mp hmem.1
    have hp0 : (P i).Prime := by
      rw [hP]; exact Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i
    have hv1 : 1 < V i k := hp0.one_lt.trans hmem.2.2.1
    have hnp : ¬ (V i k).Prime := fun hp => hnone ⟨k, hb, hv i k ▸ hp⟩
    exact ⟨(Nat.coprime_factorial_iff hv1.ne').1 hmem.2.2.2,
      Nat.minFac_prime hv1.ne', Nat.minFac_sq_le_self (by omega) hnp, Nat.minFac_dvd _⟩
  refine ⟨Q, ?_, ?_⟩
  · intro r hr
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hr
    exact ⟨(facts k hk).1, (facts k hk).2.1⟩
  · intro k hk
    exact ⟨q k, Finset.mem_image_of_mem q hk, (facts k hk).2.2⟩

end OMA.R_oeis_a083677_R1
