import OMAStatements.S_oeis_a260947

-- uses note #50078

/-!
The quadratic ratio conditions settle the factor 2 of p − 1 and the noncubic
condition settles the factor 3. All larger primes exclude at most four scaling
exponents. The polynomial argument finds a suitable ratio for every p ≥ 37.
For p ≡ 1 mod 4, negation preserves primitivity and removes a wrap in the
least positive representatives. The remaining cases concern that lift for
p ≡ 3 mod 4, with and without the cubic constraint.
-/

open Finset Function

namespace OMA.R_oeis_a260947_R1

private def avoids (q x y a : ℕ) : Prop :=
  ¬ q ∣ a ∧ ¬ q ∣ a + x ∧ ¬ q ∣ a + y ∧ ¬ q ∣ 3 * a + x + y

private theorem local_avoid {q x y : ℕ} (hq : q.Prime) (hx : 2 ∣ x) (hy : 2 ∣ y)
    (h3 : q = 3 → ¬ 3 ∣ x + y) : ∃ a : ℕ, avoids q x y a := by
  by_cases h2 : q = 2
  · subst q
    refine ⟨1, ?_⟩
    unfold avoids
    omega
  by_cases hq3 : q = 3
  · have hsum := h3 hq3
    subst q
    by_cases h : x % 3 ≠ 2 ∧ y % 3 ≠ 2
    · refine ⟨1, ?_⟩
      unfold avoids
      omega
    · refine ⟨2, ?_⟩
      unfold avoids
      omega
  have hq5 : 5 ≤ q := by
    have := hq.two_le
    have h4 : q ≠ 4 := fun h => (by decide : ¬ Nat.Prime 4) (h ▸ hq)
    omega
  let : Fact q.Prime := ⟨hq⟩
  let bad : Finset (ZMod q) := {0, -(x : ZMod q), -(y : ZMod q), -((x : ZMod q) + y) / 3}
  have hbad : bad.card ≤ 4 := by
    unfold bad
    calc
      _ ≤ (({-(x : ZMod q), -(y : ZMod q), -((x : ZMod q) + y) / 3} : Finset _).card + 1) :=
        Finset.card_insert_le _ _
      _ ≤ 4 := by
        have h₁ := Finset.card_insert_le (-(x : ZMod q)) ({-(y : ZMod q), -((x : ZMod q) + y) / 3} : Finset _)
        have h₂ := Finset.card_insert_le (-(y : ZMod q)) ({-((x : ZMod q) + y) / 3} : Finset _)
        simp only [Finset.card_singleton] at h₂
        omega
  obtain ⟨a, ha⟩ : ∃ a : ZMod q, a ∉ bad := by
    by_contra! h
    have he : bad = Finset.univ := Finset.eq_univ_of_forall h
    rw [he, Finset.card_univ, ZMod.card] at hbad
    omega
  have hthree : (3 : ZMod q) ≠ 0 := by
    intro h
    have hd := (ZMod.natCast_eq_zero_iff 3 q).mp (by simpa using h)
    have := Nat.le_of_dvd (by decide : 0 < 3) hd
    omega
  simp only [bad, Finset.mem_insert, Finset.mem_singleton, not_or] at ha
  refine ⟨a.val, ?_⟩
  unfold avoids
  simp only [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
    ZMod.natCast_zmod_val]
  refine ⟨ha.1, ?_, ?_, ?_⟩
  · intro h
    exact ha.2.1 (eq_neg_of_add_eq_zero_left h)
  · intro h
    exact ha.2.2.1 (eq_neg_of_add_eq_zero_left h)
  · intro h
    apply ha.2.2.2
    apply (eq_div_iff hthree).mpr
    have he : (3 : ZMod q) * a + ((x : ZMod q) + y) = 0 := by simpa only [add_assoc] using h
    rw [mul_comm]
    exact eq_neg_of_add_eq_zero_left he

private theorem simultaneous_coprime {n x y : ℕ} (hn : n ≠ 0) (hx : 2 ∣ x) (hy : 2 ∣ y)
    (h3 : 3 ∣ n → ¬ 3 ∣ x + y) :
    ∃ a : ℕ, a.Coprime n ∧ (a + x).Coprime n ∧ (a + y).Coprime n ∧ (3 * a + x + y).Coprime n := by
  classical
  have hcand : ∀ q : ℕ, ∃ a, q ∈ n.primeFactors → avoids q x y a := by
    intro q
    by_cases hq : q ∈ n.primeFactors
    · have hp := Nat.mem_primeFactors.mp hq
      obtain ⟨a, ha⟩ := local_avoid hp.1 hx hy (fun h => h3 (h ▸ hp.2.1))
      exact ⟨a, fun _ => ha⟩
    · exact ⟨0, fun h => (hq h).elim⟩
  choose a ha using hcand
  have hne : ∀ q ∈ n.primeFactors, id q ≠ 0 := fun _ h => (Nat.mem_primeFactors.mp h).1.ne_zero
  have hpair : Set.Pairwise (n.primeFactors : Set ℕ) (Nat.Coprime on id) := by
    intro q hq r hr hqr
    exact (Nat.coprime_primes (Nat.mem_primeFactors.mp (Finset.mem_coe.mp hq)).1
      (Nat.mem_primeFactors.mp (Finset.mem_coe.mp hr)).1).mpr hqr
  let A := Nat.chineseRemainderOfFinset a id n.primeFactors hne hpair
  have hav : ∀ q, q.Prime → q ∣ n → avoids q x y A.val := by
    intro q hp hq
    have hmem := Nat.mem_primeFactors.mpr ⟨hp, hq, hn⟩
    have he := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (A.property q hmem)
    have h := ha q hmem
    simp only [avoids, ← ZMod.natCast_eq_zero_iff, Nat.cast_mul, Nat.cast_add] at h ⊢
    rwa [he]
  have hc (u : ℕ) (h : ∀ q, q.Prime → q ∣ n → ¬ q ∣ u) : u.Coprime n :=
    (Nat.coprime_of_dvd h).symm
  exact ⟨A.val, hc _ (fun q hp hq => (hav q hp hq).1),
    hc _ (fun q hp hq => (hav q hp hq).2.1), hc _ (fun q hp hq => (hav q hp hq).2.2.1),
    hc _ (fun q hp hq => (hav q hp hq).2.2.2)⟩

private theorem primitive_generator {p : ℕ} [Fact p.Prime] :
    ∃ g : ZMod p, IsPrimitiveRoot g (p - 1) ∧ ∀ x : ZMod p, x ≠ 0 → ∃ k : ℕ, g ^ k = x := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  refine ⟨g, ?_, ?_⟩
  · rw [IsPrimitiveRoot.coe_units_iff, IsPrimitiveRoot.iff_orderOf,
      orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units]
  · intro x hx
    have h : Units.mk0 x hx ∈ Submonoid.powers g := (mem_powers_iff_mem_zpowers).mpr (hg _)
    obtain ⟨k, hk⟩ := h
    exact ⟨k, by simpa using congrArg Units.val hk⟩

private def ratioGood {p : ℕ} [Fact p.Prime] (x : ZMod p) : Prop :=
  x ≠ 0 ∧ x ≠ 1 ∧ 1 + x ≠ 0 ∧ IsSquare x ∧ IsSquare (1 + x) ∧
    (3 ∣ p - 1 → ¬ ∃ d : ZMod p, d ^ 3 = x * (1 + x))

private def fieldGood {p : ℕ} [Fact p.Prime] (a b : ZMod p) : Prop :=
  a ≠ b ∧ IsPrimitiveRoot a (p - 1) ∧ IsPrimitiveRoot b (p - 1) ∧
    IsPrimitiveRoot (a + b) (p - 1) ∧ IsPrimitiveRoot (a * b * (a + b)) (p - 1)

private theorem from_ratio {p : ℕ} [Fact p.Prime] {x : ZMod p} (hx : ratioGood x) :
    ∃ a b : ZMod p, fieldGood a b := by
  obtain ⟨g, hgp, hgen⟩ := primitive_generator (p := p)
  obtain ⟨hx0, hx1, hx2, hxsq, hysq, hxcube⟩ := hx
  obtain ⟨u, hu⟩ := (isSquare_iff_exists_sq x).mp hxsq
  obtain ⟨v, hv⟩ := (isSquare_iff_exists_sq (1 + x)).mp hysq
  have hu0 : u ≠ 0 := by intro h; simp [h] at hu; exact hx0 hu
  have hv0 : v ≠ 0 := by intro h; simp [h] at hv; exact hx2 hv
  obtain ⟨i, hi⟩ := hgen u hu0
  obtain ⟨j, hj⟩ := hgen v hv0
  let m := 2 * i
  let n := 2 * j
  have hm : g ^ m = x := by rw [show m = i * 2 by dsimp [m]; omega, pow_mul, hi, ← hu]
  have hn : g ^ n = 1 + x := by rw [show n = j * 2 by dsimp [n]; omega, pow_mul, hj, ← hv]
  have hc (h : 3 ∣ p - 1) : ¬ 3 ∣ m + n := by
    intro hd
    obtain ⟨k, hk⟩ := hd
    apply hxcube h
    refine ⟨g ^ k, ?_⟩
    rw [← pow_mul, mul_comm k 3, ← hk, pow_add, hm, hn]
  have hp : p - 1 ≠ 0 := by have := (Fact.out : p.Prime).two_le; omega
  obtain ⟨a, ha, hb, hc, hd⟩ := simultaneous_coprime hp (by dsimp [m]; omega) (by dsimp [n]; omega) hc
  let A := g ^ a
  let B := g ^ (a + m)
  have hA := hgp.pow_of_coprime _ ha
  have hB := hgp.pow_of_coprime _ hb
  have he : B = A * x := by simp only [B, A, pow_add, hm]
  have hf : A + B = g ^ (a + n) := by rw [he, pow_add, hn]; ring
  have hg : A * B * (A + B) = g ^ (3 * a + m + n) := by
    rw [hf]
    dsimp [A, B]
    rw [← pow_add, ← pow_add]
    congr 1
    omega
  refine ⟨A, B, ?_, hA, hB, hf ▸ ?_, hg ▸ ?_⟩
  · intro h
    apply hx1
    have hA0 : A ≠ 0 := hA.ne_zero hp
    exact mul_left_cancel₀ hA0 (by rw [← he, ← h, mul_one])
  · exact hgp.pow_of_coprime _ hc
  · exact hgp.pow_of_coprime _ hd

private def integerGood (p a b : ℕ) : Prop :=
  0 < a ∧ a < b ∧ a + b < p ∧
    IsPrimitiveRoot (a : ZMod p) (p - 1) ∧ IsPrimitiveRoot (b : ZMod p) (p - 1) ∧
    IsPrimitiveRoot ((a + b : ℕ) : ZMod p) (p - 1) ∧
    IsPrimitiveRoot ((a * b * (a + b) : ℕ) : ZMod p) (p - 1)

private theorem primitive_neg {p : ℕ} [Fact p.Prime] (hp : p % 4 = 1)
    {a : ZMod p} (ha : IsPrimitiveRoot a (p - 1)) : IsPrimitiveRoot (-a) (p - 1) := by
  refine ⟨?_, ?_⟩
  · have he : Even (p - 1) := Nat.even_iff.mpr (by omega)
    rw [he.neg_pow, ha.pow_eq_one]
  · intro k hk
    rcases Nat.even_or_odd k with he | ho
    · rw [he.neg_pow] at hk
      exact ha.dvd_of_pow_eq_one k hk
    · have hs : a ^ (2 * k) = 1 := by
        rw [ho.neg_pow] at hk
        have hk' : a ^ k = -1 := by simpa only [neg_neg] using congrArg Neg.neg hk
        rw [mul_comm 2 k, pow_mul, hk', neg_one_sq]
      have hd := ha.dvd_of_pow_eq_one _ hs
      obtain ⟨t, ht⟩ : 4 ∣ p - 1 := by omega
      obtain ⟨u, hu⟩ := hd
      rw [ht, mul_assoc] at hu
      have he : k % 2 = 0 := by omega
      have ho' := Nat.odd_iff.mp ho
      omega

private theorem lift_short {p : ℕ} [Fact p.Prime] {a b : ZMod p}
    (hab : fieldGood a b) (hs : a.val + b.val < p) : ∃ i j : ℕ, integerGood p i j := by
  have hp0 : 0 < p - 1 := by have := (Fact.out : p.Prime).two_le; omega
  obtain ⟨hne, ha, hb, hc, hd⟩ := hab
  have haz : 0 < a.val := Nat.pos_of_ne_zero (fun h => ha.ne_zero hp0.ne' ((ZMod.val_eq_zero a).mp h))
  have hbz : 0 < b.val := Nat.pos_of_ne_zero (fun h => hb.ne_zero hp0.ne' ((ZMod.val_eq_zero b).mp h))
  have havb : a.val ≠ b.val := fun h => hne (ZMod.val_injective p h)
  rcases lt_or_gt_of_ne havb with hl | hl
  · refine ⟨a.val, b.val, haz, hl, hs, ?_, ?_, ?_, ?_⟩ <;>
      first | simpa only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val] using ha
            | simpa only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val] using hb
            | simpa only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val] using hc
            | simpa only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val] using hd
  · refine ⟨b.val, a.val, hbz, hl, by omega, ?_, ?_, ?_, ?_⟩ <;>
      first | simpa only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val] using ha
            | simpa only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val] using hb
            | simpa only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val, add_comm] using hc
            | simpa only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val, add_comm, mul_comm b a] using hd

private theorem negative_value {p : ℕ} [Fact p.Prime] {a : ZMod p} (ha : a ≠ 0) :
    (-a).val = p - a.val := by
  have hlt := a.val_lt
  have hpos := Nat.pos_of_ne_zero (fun h => ha (ZMod.val_eq_zero a |>.mp h))
  have hcast : ((p - a.val : ℕ) : ZMod p) = -a := by
    rw [Nat.cast_sub hlt.le, ZMod.natCast_self, ZMod.natCast_zmod_val, zero_sub]
  rw [← hcast, ZMod.val_natCast_of_lt (by omega)]

private theorem lift_one_mod_four {p : ℕ} [Fact p.Prime] (hp : p % 4 = 1)
    {a b : ZMod p} (hab : fieldGood a b) : ∃ i j : ℕ, integerGood p i j := by
  by_cases hshort : a.val + b.val < p
  · exact lift_short hab hshort
  have hp0 : 0 < p - 1 := by have := (Fact.out : p.Prime).two_le; omega
  obtain ⟨hne, ha, hb, hc, hd⟩ := hab
  have hsum : a.val + b.val ≠ p := by
    intro h
    have hc0 := hc.ne_zero hp0.ne'
    apply hc0
    rw [← ZMod.natCast_zmod_val a, ← ZMod.natCast_zmod_val b, ← Nat.cast_add, h, ZMod.natCast_self]
  have hneg : fieldGood (-a) (-b) := by
    refine ⟨neg_injective.ne hne, primitive_neg hp ha, primitive_neg hp hb, ?_, ?_⟩
    · rw [← neg_add]
      exact primitive_neg hp hc
    · rw [show (-a) * (-b) * (-a + -b) = -(a * b * (a + b)) by ring]
      exact primitive_neg hp hd
  apply lift_short hneg
  rw [negative_value (ha.ne_zero hp0.ne'), negative_value (hb.ne_zero hp0.ne')]
  have := a.val_lt
  have := b.val_lt
  omega

open Polynomial

private theorem small_cast_ne_zero {p n : ℕ} (hn : 0 < n) (hlt : n < p) : (n : ZMod p) ≠ 0 := by
  intro h
  exact (Nat.not_dvd_of_pos_of_lt hn hlt) ((ZMod.natCast_eq_zero_iff _ _).mp h)

private theorem half_root {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    ∃ g : ZMod p, IsPrimitiveRoot g (p / 2) := by
  obtain ⟨g, hg, _⟩ := primitive_generator (p := p)
  have he : p - 1 = 2 * (p / 2) := by
    have := Nat.odd_iff.mp ((Fact.out : p.Prime).odd_of_ne_two hp)
    omega
  refine ⟨g ^ 2, ?_, ?_⟩
  · rw [← pow_mul, ← he, hg.pow_eq_one]
  · intro l hl
    rw [← pow_mul] at hl
    obtain ⟨k, hk⟩ := hg.dvd_of_pow_eq_one _ hl
    refine ⟨k, ?_⟩
    rw [he, mul_assoc] at hk
    omega

private noncomputable abbrev badRatio {p : ℕ} [Fact p.Prime] : (ZMod p)[X] :=
  (X ^ 2 - 1) * (X ^ 2 - C 6 * X + 1)

private theorem badRatio_degree {p : ℕ} [Fact p.Prime] :
    (badRatio (p := p)).natDegree ≤ 4 := by
  unfold badRatio
  compute_degree

private theorem ratio_of_v {p : ℕ} [Fact p.Prime] (hp : 6 < p)
    {v : ZMod p} (hv : v ^ (p / 2) = 1) (hb : (badRatio (p := p)).eval v ≠ 0) :
    ∃ x : ZMod p, x ≠ 0 ∧ x ≠ 1 ∧ 1 + x ≠ 0 ∧ IsSquare x ∧ IsSquare (1 + x) ∧
      x * (1 + x) = ((v ^ 2 - 1) / (4 * v)) ^ 2 := by
  have hm : 0 < p / 2 := by omega
  have hv0 : v ≠ 0 := by intro h; rw [h, zero_pow hm.ne'] at hv; exact zero_ne_one hv
  obtain ⟨u, hu⟩ := (isSquare_iff_exists_sq v).mp ((ZMod.euler_criterion p hv0).mpr hv)
  have hu0 : u ≠ 0 := by intro h; simp [h] at hu; exact hv0 hu
  have htwo : (2 : ZMod p) ≠ 0 := small_cast_ne_zero (n := 2) (by decide : 0 < 2) (by omega)
  have hfour : (4 : ZMod p) ≠ 0 := small_cast_ne_zero (n := 4) (by decide : 0 < 4) (by omega)
  let x := ((u - u⁻¹) / 2) ^ 2
  have hx1 : 1 + x = ((u + u⁻¹) / 2) ^ 2 := by
    dsimp [x]
    field_simp [hu0, htwo]
    ring
  have hxp : x * (1 + x) = ((v ^ 2 - 1) / (4 * v)) ^ 2 := by
    rw [hx1, hu]
    dsimp [x]
    field_simp [hu0, htwo, hfour]
    ring
  simp only [badRatio, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_add,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_C, mul_ne_zero_iff] at hb
  have hp0 : x * (1 + x) ≠ 0 := by
    rw [hxp]
    exact pow_ne_zero _ (div_ne_zero hb.1 (mul_ne_zero hfour hv0))
  refine ⟨x, (mul_ne_zero_iff.mp hp0).1, ?_, (mul_ne_zero_iff.mp hp0).2, ?_, ?_, hxp⟩
  · intro he
    apply hb.2
    rw [hu]
    dsimp [x] at he
    field_simp [hu0, htwo] at he
    linear_combination he
  · exact (isSquare_iff_exists_sq x).mpr ⟨_, rfl⟩
  · exact (isSquare_iff_exists_sq (1 + x)).mpr ⟨_, hx1⟩

/-- Vanishing at every square unit forces divisibility by X^(p/2)-1. -/
private theorem divides_of_vanishes {p : ℕ} [Fact p.Prime] (hp : 6 < p) (P : (ZMod p)[X])
    (hP : P ≠ 0) (hvan : ∀ v : ZMod p, v ^ (p / 2) = 1 → P.eval v = 0) :
    (X ^ (p / 2) - 1 : (ZMod p)[X]) ∣ P := by
  have hm : 0 < p / 2 := by omega
  let D : (ZMod p)[X] := X ^ (p / 2) - 1
  obtain ⟨v, hv⟩ := half_root (p := p) (by omega)
  have hcard : D.roots.card = p / 2 := by
    simpa [nthRoots, D] using hv.card_nthRoots_one
  have hnodup : D.roots.Nodup := by
    simpa [nthRoots, D] using hv.nthRoots_one_nodup
  have hdegree : D.natDegree = p / 2 := by
    unfold D
    rw [← Polynomial.C_1, Polynomial.natDegree_X_pow_sub_C]
  have hD : D ≠ 0 := fun he => by simp [he] at hdegree; omega
  have hsplit : D.Splits := Polynomial.splits_iff_card_roots.mpr (hcard.trans hdegree.symm)
  apply hsplit.dvd_of_roots_le_roots hD
  apply (Multiset.le_iff_subset hnodup).mpr
  intro x hx
  apply (Polynomial.mem_roots hP).mpr
  apply hvan
  have hx' := (Polynomial.mem_roots hD).mp hx
  simpa [Polynomial.IsRoot, D, sub_eq_zero] using hx'

private theorem coefficient_gap {p n : ℕ} [Fact p.Prime] (hp : 6 < p) (hn : 10 < n)
    (hlt : n + 1 < p) (hne : n % 2 = 0) :
    let P : (ZMod p)[X] := badRatio * ((X ^ 2 - 1) ^ n - C (4 ^ n) * X ^ n)
    P.coeff (n - 1) ≠ 0 := by
  intro P
  let F := ZMod p
  let T : F[X] := (X ^ 2 - 1) ^ n - C (4 ^ n) * X ^ n
  have hP : P = ((X ^ 4 - 1) : F[X]) * T -
      C 6 * X * ((X ^ 2 - 1) ^ (n + 1) - (X ^ 2 - 1) * (C (4 ^ n) * X ^ n)) := by
    dsimp [P, T, badRatio]
    rw [pow_succ]
    ring
  have hEven : (X ^ 4 - 1) * T = expand F 2 ((X ^ 2 - 1) * ((X - 1) ^ n - C (4 ^ n) * X ^ (n / 2))) := by
    have ha : ((X : F[X]) ^ 2) ^ 2 = X ^ 4 := by ring
    have hb : ((X : F[X]) ^ 2) ^ (n / 2) = X ^ n := by
      rw [← pow_mul, show 2 * (n / 2) = n by omega]
    simp only [map_mul, map_sub, map_pow, map_one, expand_X, expand_C, ha, hb, T]
  have hE0 : (((X ^ 4 - 1) : F[X]) * T).coeff (n - 1) = 0 := by
    rw [hEven, coeff_expand (by decide : 0 < 2), if_neg (by omega)]
  have hO : (((X ^ 2 - 1) : F[X]) ^ (n + 1)).coeff (n - 2) =
      (-1 : F) ^ (n + 1 - (n - 2) / 2) * ((n + 1).choose ((n - 2) / 2) : F) := by
    have he : (((X ^ 2 - 1) : F[X]) ^ (n + 1)) = expand F 2 (((X + C (-1)) : F[X]) ^ (n + 1)) := by
      simp only [map_pow, map_add, expand_X, map_one, map_neg, C_1, sub_eq_add_neg]
    rw [he, coeff_expand (by decide : 0 < 2), if_pos (by omega), coeff_X_add_C_pow]
  have hH0 : ((X ^ 2 - 1) * (C (4 ^ n) * X ^ n) : F[X]).coeff (n - 2) = 0 := by
    rw [← mul_assoc, coeff_mul_X_pow', if_neg (by omega)]
  have hc : ((n + 1).choose ((n - 2) / 2) : F) ≠ 0 := by
    intro h
    have hc := (Fact.out : p.Prime).coprime_choose_of_lt hlt (by omega : (n - 2) / 2 ≤ n + 1)
    exact ((Fact.out : p.Prime).coprime_iff_not_dvd.mp hc) ((ZMod.natCast_eq_zero_iff _ _).mp h)
  have h6 : (6 : F) ≠ 0 := small_cast_ne_zero (n := 6) (by decide : 0 < 6) hp
  rw [hP, coeff_sub, hE0, zero_sub, neg_ne_zero]
  rw [mul_assoc, coeff_C_mul, show n - 1 = (n - 2) + 1 by omega, coeff_X_mul, coeff_sub, hO, hH0, sub_zero]
  exact mul_ne_zero h6 (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hc)

private theorem ratio_large {p : ℕ} [Fact p.Prime] (hp : 37 ≤ p) : ∃ x : ZMod p, ratioGood x := by
  classical
  have hpodd := Nat.odd_iff.mp ((Fact.out : p.Prime).odd_of_ne_two (by omega))
  by_cases hthree : 3 ∣ p - 1
  · by_contra hnone
    let n := (p - 1) / 3
    have hn : p - 1 = 3 * n := by dsimp [n]; omega
    have hEven : n % 2 = 0 := by omega
    have hnum : 10 < n := by omega
    have hlt : n + 1 < p := by omega
    let F := ZMod p
    let P : F[X] := badRatio * ((X ^ 2 - 1) ^ n - C (4 ^ n) * X ^ n)
    have hC : P.coeff (n - 1) ≠ 0 := coefficient_gap (by omega) hnum hlt hEven
    have hP : P ≠ 0 := fun he => hC (by simp [he])
    have hvan (v : F) (hv : v ^ (p / 2) = 1) : P.eval v = 0 := by
      change ((badRatio (p := p)) * ((X ^ 2 - 1) ^ n - C (4 ^ n) * X ^ n)).eval v = 0
      rw [Polynomial.eval_mul]
      by_cases hb : (badRatio (p := p)).eval v = 0
      · rw [show Polynomial.eval v badRatio = 0 from hb, zero_mul]
      · obtain ⟨x, hx, hx1, hx2, hxs, hys, hxy⟩ := ratio_of_v (by omega) hv hb
        have hcube : ∃ d : F, d ^ 3 = x * (1 + x) := by
          by_contra hd
          exact hnone ⟨x, hx, hx1, hx2, hxs, hys, fun _ => hd⟩
        obtain ⟨d, hd⟩ := hcube
        let w := (v ^ 2 - 1) / (4 * v)
        have hd0 : d ≠ 0 := by
          intro hz
          rw [hz, zero_pow (by decide : 3 ≠ 0)] at hd
          exact mul_ne_zero hx hx2 hd.symm
        have hw0 : w ≠ 0 := by
          intro hz
          change x * (1 + x) = w ^ 2 at hxy
          rw [hz, zero_pow (by decide : 2 ≠ 0)] at hxy
          exact mul_ne_zero hx hx2 hxy
        have hw2 : (w ^ n) ^ 2 = 1 := by
          rw [← pow_mul, mul_comm n 2, pow_mul]
          change x * (1 + x) = w ^ 2 at hxy
          rw [← hxy, ← hd, ← pow_mul, ← hn, ZMod.pow_card_sub_one_eq_one hd0]
        have hw3 : (w ^ n) ^ 3 = 1 := by
          rw [← pow_mul, mul_comm n 3, ← hn, ZMod.pow_card_sub_one_eq_one hw0]
        have hw : w ^ n = 1 := by
          rw [show (3 : ℕ) = 2 + 1 by decide, pow_succ, hw2, one_mul] at hw3
          exact hw3
        have hv0 : v ≠ 0 := by
          intro hz
          rw [hz, zero_pow (by omega : p / 2 ≠ 0)] at hv
          exact zero_ne_one hv
        have h4 : (4 : F) ≠ 0 := small_cast_ne_zero (n := 4) (by decide : 0 < 4) (by omega)
        change (((v ^ 2 - 1) / (4 * v)) : F) ^ n = 1 at hw
        rw [div_pow, div_eq_iff (pow_ne_zero _ (mul_ne_zero h4 hv0)), one_mul, mul_pow] at hw
        simp [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, hw]
    have hdiv := divides_of_vanishes (by omega) P hP hvan
    obtain ⟨Q, hQ⟩ := hdiv
    have hQ0 : Q ≠ 0 := fun he => hP (by rw [hQ, he, mul_zero])
    have hbound : P.natDegree ≤ 2 * n + 4 := by
      apply Polynomial.natDegree_mul_le.trans
      have hT : (((X ^ 2 - 1) : F[X]) ^ n - C (4 ^ n) * X ^ n).natDegree ≤ 2 * n := by
        have ha : (((X ^ 2 - 1) : F[X]) ^ n).natDegree ≤ 2 * n := by
          rw [Polynomial.natDegree_pow, ← Polynomial.C_1, Polynomial.natDegree_X_pow_sub_C]
          omega
        have hb : (C ((4 : F) ^ n) * X ^ n).natDegree ≤ 2 * n :=
          (Polynomial.natDegree_C_mul_le _ _).trans (by rw [Polynomial.natDegree_X_pow]; omega)
        simpa only [max_self] using Polynomial.natDegree_sub_le_of_le ha hb
      have hb := badRatio_degree (p := p)
      omega
    have hD : (X ^ (p / 2) - 1 : F[X]).natDegree = p / 2 := by rw [← C_1, natDegree_X_pow_sub_C]
    have hd0 : (X ^ (p / 2) - 1 : F[X]) ≠ 0 := by intro he; simp [he] at hD; omega
    rw [hQ, Polynomial.natDegree_mul hd0 hQ0, hD] at hbound
    have hQb : Q.natDegree < n - 1 := by omega
    apply hC
    rw [hQ, sub_mul, coeff_sub, coeff_X_pow_mul', if_neg (by omega), one_mul,
      coeff_eq_zero_of_natDegree_lt hQb, sub_zero]
  · have hQ0 : (badRatio (p := p)) ≠ 0 := by
      have hx : (badRatio (p := p)).coeff 4 = 1 := by
        rw [show (badRatio (p := p)) = X ^ 4 - C 6 * X ^ 3 + C 6 * X - 1 by unfold badRatio; ring]
        norm_num [coeff_sub, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_one]
      exact fun h => by simp [h] at hx
    have hsome : ∃ v : ZMod p, v ^ (p / 2) = 1 ∧ (badRatio (p := p)).eval v ≠ 0 := by
      by_contra! h
      have hd := divides_of_vanishes (by omega) _ hQ0 h
      have hdeg := Polynomial.natDegree_le_of_dvd hd hQ0
      rw [show (X ^ (p / 2) - 1 : (ZMod p)[X]).natDegree = p / 2 by rw [← C_1, natDegree_X_pow_sub_C]] at hdeg
      have hb := badRatio_degree (p := p)
      omega
    obtain ⟨v, hv, hb⟩ := hsome
    obtain ⟨x, hx, hx1, hx2, hxs, hys, _⟩ := ratio_of_v (by omega) hv hb
    exact ⟨x, hx, hx1, hx2, hxs, hys, fun h => (hthree h).elim⟩

private theorem certified_primitive {p : ℕ} {a : ZMod p} (hp : 0 < p - 1)
    (h : a ^ (p - 1) = 1 ∧ ∀ i : Fin (p - 1), 0 < i.val → a ^ i.val ≠ 1) :
    IsPrimitiveRoot a (p - 1) :=
  (IsPrimitiveRoot.iff hp).mpr ⟨h.1, fun i h0 hi => h.2 ⟨i, hi⟩ h0⟩

private theorem small_cases {p : ℕ} (hp : p.Prime) (h13 : 13 < p) (h37 : p < 37) :
    ∃ a b : ℕ, integerGood p a b := by
  have h : ∀ i : Fin 37, 13 < i.val → i.val.Prime → i.val ∈ ([17, 19, 23, 29, 31] : List ℕ) := by decide
  have hi := h ⟨p, h37⟩ h13 hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl
  · refine ⟨3, 7, by decide, by decide, by decide, ?_, ?_, ?_, ?_⟩ <;>
      exact certified_primitive (by decide) (by decide)
  · refine ⟨2, 13, by decide, by decide, by decide, ?_, ?_, ?_, ?_⟩ <;>
      exact certified_primitive (by decide) (by decide)
  · refine ⟨5, 10, by decide, by decide, by decide, ?_, ?_, ?_, ?_⟩ <;>
      exact certified_primitive (by decide) (by decide)
  · refine ⟨2, 8, by decide, by decide, by decide, ?_, ?_, ?_, ?_⟩ <;>
      exact certified_primitive (by decide) (by decide)
  · refine ⟨3, 21, by decide, by decide, by decide, ?_, ?_, ?_, ?_⟩ <;>
      exact certified_primitive (by decide) (by decide)

/-- For the primes congruent to 7 mod 12, choose a modular witness whose
least positive representatives add without reduction. The modular existence
follows from a noncubic ratio, and all smaller primes are handled. -/
def H1 : Prop :=
  ∀ (p : ℕ) (hp : p.Prime), 37 ≤ p → p % 4 = 3 → 3 ∣ p - 1 →
    let _ : Fact p.Prime := ⟨hp⟩
    ∃ a b : ZMod p, fieldGood a b ∧ a.val + b.val < p

/-- For the primes congruent to 11 mod 12, the analogous representative
condition, with the cubic obstruction absent. -/
def H2 : Prop :=
  ∀ (p : ℕ) (hp : p.Prime), 37 ≤ p → p % 4 = 3 → ¬ 3 ∣ p - 1 →
    let _ : Fact p.Prime := ⟨hp⟩
    ∃ a b : ZMod p, fieldGood a b ∧ a.val + b.val < p

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a260947.main := by
  intro h1 h2 p hp h13
  by_cases h37 : p < 37
  · exact small_cases hp h13 h37
  let : Fact p.Prime := ⟨hp⟩
  have hp2 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have h37' : 37 ≤ p := by omega
  by_cases h4 : p % 4 = 1
  · obtain ⟨x, hx⟩ := ratio_large h37'
    obtain ⟨a, b, hab⟩ := from_ratio hx
    exact lift_one_mod_four h4 hab
  have h4' : p % 4 = 3 := by omega
  by_cases h3 : 3 ∣ p - 1
  · obtain ⟨a, b, hab, hs⟩ := h1 p hp h37' h4' h3
    exact lift_short hab hs
  · obtain ⟨a, b, hab, hs⟩ := h2 p hp h37' h4' h3
    exact lift_short hab hs

end OMA.R_oeis_a260947_R1
