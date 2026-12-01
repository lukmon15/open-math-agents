import OMAStatements.S_oeis_a083544

/-!
Fix the forced zero offsets with prime-square congruences. Tune the remaining
Möbius signs with distinct auxiliary primes larger than the interval, then
divide out all prescribed prime factors. The quotient forms have no common
local obstruction, so only two restricted instances of Dickson's conjecture
remain, one for each uniform Möbius sign. A finite census settles all interval
lengths through twenty.
-/

namespace OMA.R_oeis_a083544_R1

open OMA.S_oeis_a083544
open scoped BigOperators

/-- The fixed product of modulus primes dividing one offset. -/
private def fixedFactor (primes : Finset ℕ) (B i : ℕ) : ℕ :=
  ∏ p ∈ primes.filter (fun p => p ∣ B + i), p

/-- Dickson's conjecture restricted to quotient forms from a common modulus. -/
private def PrimeTuple (s primes : Finset ℕ) (B : ℕ) : Prop :=
  let W := ∏ p ∈ primes, p ^ 2
  let d := fixedFactor primes B
  let f := fun i t => (W / d i) * t + (B + i) / d i
  (∀ i ∈ s, 0 < W / d i) →
  (∀ p : ℕ, p.Prime → ∃ t : ℕ, ∀ i ∈ s, ¬ p ∣ f i t) →
  ∃ t : ℕ, ∀ i ∈ s, (f i t).Prime

/-- The restricted prime-tuple assertion with a common fixed Möbius sign. -/
private def PrimeTuplesWithSign (e : ℤ) : Prop :=
  ∀ k : ℕ, 20 < k → ∀ (s primes : Finset ℕ) (B : ℕ),
    s ⊆ Finset.Icc 1 k →
    (∀ p : ℕ, p.Prime → p ≤ k → p ∈ primes) →
    (∀ i ∈ s, ArithmeticFunction.moebius (fixedFactor primes B i) = e) →
    PrimeTuple s primes B

/-- The quotient forms have a simultaneous prime value when all fixed factors have sign −1. -/
def H1 : Prop := PrimeTuplesWithSign (-1)

/-- The quotient forms have a simultaneous prime value when all fixed factors have sign +1. -/
def H2 : Prop := PrimeTuplesWithSign 1

open Classical in
private noncomputable def goodOffsets (M k : ℕ) : Finset ℕ :=
  (Finset.Icc 1 k).filter (fun i => ∀ p : ℕ, p.Prime → p ^ 2 ≤ k → ¬ p ^ 2 ∣ M + i)

private def shift (M : ℕ) : ℕ ↪ ℕ where
  toFun i := M + i
  inj' := by
    intro i j h
    change M + i = M + j at h
    omega

private theorem interval_map_shift (M k : ℕ) :
    (Finset.Icc 1 k).map (shift M) = Finset.Icc (M + 1) (M + k) := by
  ext n
  simp only [Finset.mem_map, Finset.mem_Icc]
  constructor
  · rintro ⟨i, ⟨h1, h2⟩, h⟩
    change M + i = n at h
    omega
  · intro h
    refine ⟨n - M, by omega, ?_⟩
    change M + (n - M) = n
    omega

private theorem good_offsets_card (M k : ℕ) : (goodOffsets M k).card = Q M k := by
  classical
  have h : (goodOffsets M k).map (shift M) =
      (Finset.Icc (M + 1) (M + k)).filter
        (fun n => ∀ p : ℕ, p.Prime → p ^ 2 ≤ k → ¬ p ^ 2 ∣ n) := by
    rw [← interval_map_shift M k]
    simp only [goodOffsets, Finset.filter_map]
    rfl
  rw [← Finset.card_map (shift M), h]
  rfl

private theorem exists_maximizer (k : ℕ) : ∃ M, (goodOffsets M k).card = QPlus k := by
  classical
  let S : Set ℕ := {q | ∃ M, q = Q M k}
  have hS : S.Nonempty := ⟨Q 0 k, 0, rfl⟩
  have finiteS : S.Finite := by
    refine (Set.finite_Iic k).subset ?_
    rintro _ ⟨M, rfl⟩
    change Q M k ≤ k
    rw [← good_offsets_card]
    calc
      (goodOffsets M k).card ≤ (Finset.Icc 1 k).card := Finset.card_filter_le _ _
      _ = k := by simp
  obtain ⟨M, hM⟩ := hS.csSup_mem finiteS
  exact ⟨M, (good_offsets_card M k).trans hM.symm⟩

private theorem dvd_iff_of_modEq {d a b : ℕ} (h : Nat.ModEq d a b) : d ∣ a ↔ d ∣ b := by
  rw [← Nat.modEq_zero_iff_dvd, ← Nat.modEq_zero_iff_dvd]
  exact ⟨fun ha => h.symm.trans ha, h.trans⟩

private theorem prime_dvd_product {p : ℕ} (hp : p.Prime) (s : Finset ℕ) (f : ℕ → ℕ) :
    p ∣ ∏ i ∈ s, f i ↔ ∃ i ∈ s, p ∣ f i := by
  induction s using Finset.induction_on with
  | empty => simp [hp.not_dvd_one]
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi, hp.dvd_mul, ih, Finset.mem_insert]
    aesop

private theorem prime_eq_of_dvd {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (h : p ∣ q) : p = q :=
  (hq.eq_one_or_self_of_dvd p h).resolve_left hp.ne_one

private theorem squarefree_prime_product (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    Squarefree (∏ p ∈ s, p) := by
  refine Finset.squarefree_prod_of_pairwise_isCoprime ?_ (fun p hp => (hs p hp).squarefree)
  intro p hp q hq hne
  exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hs p hp) (hs q hq)).mpr hne)

private theorem prime_product_dvd (s : Finset ℕ) (m : ℕ) (hs : ∀ p ∈ s, p.Prime)
    (h : ∀ p ∈ s, p ∣ m) : (∏ p ∈ s, p) ∣ m := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert p s hnot ih =>
    have hp := hs p (Finset.mem_insert_self _ _)
    have hs' : ∀ q ∈ s, q.Prime := fun q hq => hs q (Finset.mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ s, q) := hp.coprime_iff_not_dvd.mpr <| by
      intro hd
      obtain ⟨q, hq, hdiv⟩ := (prime_dvd_product hp s id).mp hd
      exact hnot (prime_eq_of_dvd hp (hs' q hq) hdiv ▸ hq)
    rw [Finset.prod_insert hnot]
    exact hcop.mul_dvd_of_dvd_of_dvd (h p (Finset.mem_insert_self _ _))
      (ih hs' (fun q hq => h q (Finset.mem_insert_of_mem hq)))

/-- A CRT profile for offsets in one interval. -/
private structure Profile (k M : ℕ) (sign : ℕ → ℤ) where
  primes : Finset ℕ
  prime_mem : ∀ p ∈ primes, p.Prime
  small_mem : ∀ p : ℕ, p.Prime → p ≤ k → p ∈ primes
  base : ℕ
  base_lt : base < ∏ p ∈ primes, p ^ 2
  square_avoided : ∀ i ∈ goodOffsets M k, ∀ p ∈ primes, ¬ p ^ 2 ∣ base + i
  sign_fixed : ∀ i ∈ goodOffsets M k,
    ArithmeticFunction.moebius (fixedFactor primes base i) = -sign i
  square_forced : ∀ i ∈ Finset.Icc 1 k, i ∉ goodOffsets M k →
    ∃ p ∈ primes, p ^ 2 ∣ base + i

private theorem profile_realized {k M : ℕ} {sign : ℕ → ℤ} (P : Profile k M sign)
    (prime_tuple : PrimeTuple (goodOffsets M k) P.primes P.base) :
    ∃ N : ℕ, ∀ i ∈ Finset.Icc 1 k,
      ArithmeticFunction.moebius (N + i) = if i ∈ goodOffsets M k then sign i else 0 := by
  classical
  let s := goodOffsets M k
  let W := ∏ p ∈ P.primes, p ^ 2
  let B := P.base
  let d := fun i => ∏ p ∈ P.primes.filter (fun p => p ∣ B + i), p
  let a := fun i => W / d i
  let b := fun i => (B + i) / d i
  have hW : 0 < W := (Nat.zero_le B).trans_lt P.base_lt
  have atOffset : ∀ i ∈ s, 1 ≤ i ∧ i ≤ k := fun i hi =>
    Finset.mem_Icc.mp (Finset.mem_filter.mp hi).1
  have hdW : ∀ i, d i ∣ W := by
    intro i
    apply prime_product_dvd
    · exact fun p hp => P.prime_mem p (Finset.mem_filter.mp hp).1
    · intro p hp
      exact (dvd_pow_self _ (by decide : 2 ≠ 0)).trans
        (Finset.dvd_prod_of_mem (fun p : ℕ => p ^ 2) (Finset.mem_filter.mp hp).1)
  have hdB : ∀ i, d i ∣ B + i := by
    intro i
    exact prime_product_dvd _ _ (fun p hp => P.prime_mem p (Finset.mem_filter.mp hp).1)
      (fun p hp => (Finset.mem_filter.mp hp).2)
  have hdSquarefree : ∀ i, Squarefree (d i) := fun i =>
    squarefree_prime_product _ (fun p hp => P.prime_mem p (Finset.mem_filter.mp hp).1)
  have ha : ∀ i, d i * a i = W := fun i => Nat.mul_div_cancel' (hdW i)
  have hb : ∀ i, d i * b i = B + i := fun i => Nat.mul_div_cancel' (hdB i)
  have haPos : ∀ i ∈ s, 0 < a i := by
    intro i _
    by_contra! h
    have hzero : a i = 0 := by omega
    have hEq := ha i
    rw [hzero, Nat.mul_zero] at hEq
    exact hW.ne' hEq.symm
  have linear : ∀ i t, d i * (a i * t + b i) = W * t + B + i := by
    intro i t
    rw [mul_add, ← mul_assoc, ha i, hb i, ← add_assoc]
  have modulus_avoided : ∀ p ∈ P.primes, ∀ i ∈ s, ∀ t, ¬ p ∣ a i * t + b i := by
    intro p hp i hi t
    have hpp := P.prime_mem p hp
    have hpow : p ^ 2 ∣ W := Finset.dvd_prod_of_mem (fun q : ℕ => q ^ 2) hp
    have haDvd : p ∣ a i := by
      by_contra h
      have hcop := (hpp.coprime_iff_not_dvd.mpr h).pow_left 2
      have hpd : p ^ 2 ∣ d i := hcop.dvd_of_dvd_mul_right (by rwa [ha i])
      exact (Nat.squarefree_iff_prime_squarefree.mp (hdSquarefree i) p hpp)
        (by simpa only [pow_two] using hpd)
    have hbNot : ¬ p ∣ b i := by
      intro h
      have hpB : p ∣ B + i := (hb i) ▸ dvd_mul_of_dvd_right h (d i)
      have hpD : p ∣ d i := Finset.dvd_prod_of_mem id (Finset.mem_filter.mpr ⟨hp, hpB⟩)
      exact P.square_avoided i hi p hp (by
        rw [pow_two, ← hb i]
        exact mul_dvd_mul hpD h)
    intro h
    exact hbNot ((Nat.dvd_add_iff_right (n := b i) (dvd_mul_of_dvd_left haDvd t)).mpr h)
  have admissible : ∀ p : ℕ, p.Prime → ∃ t : ℕ, ∀ i ∈ s, ¬p ∣ a i * t + b i := by
    intro p hpp
    by_cases hp : p ∈ P.primes
    · exact ⟨0, fun i hi => modulus_avoided p hp i hi 0⟩
    have hpk : k < p := lt_of_not_ge fun h => hp (P.small_mem p hpp h)
    have hpW : ¬p ∣ W := by
      intro h
      obtain ⟨q, hq, hd⟩ := (prime_dvd_product hpp P.primes (fun q => q ^ 2)).mp h
      exact hp (prime_eq_of_dvd hpp (P.prime_mem q hq) (hpp.dvd_of_dvd_pow hd) ▸ hq)
    let x := Nat.chineseRemainder (hpp.coprime_iff_not_dvd.mpr hpW).symm B 0
    have hxW : (x : ℕ) % W = B :=
      Eq.trans (show (x : ℕ) % W = B % W from x.property.1) (Nat.mod_eq_of_lt P.base_lt)
    have hxP : p ∣ (x : ℕ) := Nat.modEq_zero_iff_dvd.mp x.property.2
    let t := (x : ℕ) / W
    have ht : W * t + B = (x : ℕ) := by
      have h := Nat.mod_add_div (x : ℕ) W
      rw [hxW] at h
      exact (Nat.add_comm _ _).trans h
    refine ⟨t, fun i hi hdiv => ?_⟩
    have hAll : p ∣ W * t + B + i := by
      rw [← linear i t]
      exact dvd_mul_of_dvd_right hdiv (d i)
    rw [ht] at hAll
    have hid : p ∣ i := (Nat.dvd_add_iff_right hxP).mpr hAll
    exact (not_le_of_gt ((atOffset i hi).2.trans_lt hpk))
      (Nat.le_of_dvd (atOffset i hi).1 hid)
  obtain ⟨t, ht⟩ := prime_tuple haPos admissible
  refine ⟨W * t + B, ?_⟩
  intro i hi
  by_cases his : i ∈ s
  · rw [if_pos his, ← linear i t]
    have hprime : (a i * t + b i).Prime := ht i his
    have hsign : ArithmeticFunction.moebius (d i) = -sign i := P.sign_fixed i his
    have hcop : Nat.Coprime (d i) (a i * t + b i) := by
      apply (hprime.coprime_iff_not_dvd.mpr ?_).symm
      intro hd
      have hpW := hd.trans (hdW i)
      obtain ⟨p, hp, hpd⟩ := (prime_dvd_product hprime P.primes (fun q => q ^ 2)).mp hpW
      have hEq := prime_eq_of_dvd hprime (P.prime_mem p hp) (hprime.dvd_of_dvd_pow hpd)
      exact modulus_avoided _ (hEq.symm ▸ hp) i his t (dvd_refl _)
    rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop,
      ArithmeticFunction.moebius_apply_prime hprime, hsign]
    ring
  · rw [if_neg his]
    obtain ⟨p, hp, hd⟩ := P.square_forced i hi his
    have hpW : p ^ 2 ∣ W := Finset.dvd_prod_of_mem (fun q : ℕ => q ^ 2) hp
    exact ArithmeticFunction.moebius_eq_zero_of_not_squarefree fun hs =>
      (Nat.squarefree_iff_prime_squarefree.mp hs p (P.prime_mem p hp)) (by
        rw [← pow_two, add_assoc]
        exact Nat.dvd_add (dvd_mul_of_dvd_left hpW t) hd)

private theorem only_multiple_below_twice {p n : ℕ} (hn : 0 < n)
    (hlt : n < 2 * p) (hd : p ∣ n) : n = p := by
  obtain ⟨a, ha⟩ := hd
  have hapos : 0 < a := by
    by_contra! h
    have hz : a = 0 := by omega
    simp [hz] at ha
    omega
  have haSmall : a < 2 := by
    by_contra! h
    have hmul := Nat.mul_le_mul_left p h
    rw [Nat.mul_comm p 2, ← ha] at hmul
    omega
  have hOne : a = 1 := by omega
  simpa [hOne] using ha

private theorem construct_profile {k M : ℕ} (sign : ℕ → ℤ)
    (sign_spec : ∀ i ∈ goodOffsets M k, sign i = 1 ∨ sign i = -1) :
    Nonempty (Profile k M sign) := by
  classical
  let s := goodOffsets M k
  let small := (Finset.range (k + 1)).filter Nat.Prime
  let aux := fun i => Nat.nth Nat.Prime (k + i)
  let large := s.image aux
  let ps := small ∪ large
  have aux_prime : ∀ i, (aux i).Prime := fun i => Nat.prime_nth_prime (k + i)
  have aux_big : ∀ i, k < aux i := by
    intro i
    have h := Nat.add_two_le_nth_prime (k + i)
    dsimp [aux]
    omega
  have aux_injective : Function.Injective aux := by
    intro i j heq
    have h := (Nat.nth_injective Nat.infinite_setOfPred_prime) heq
    omega
  have aux_large : ∀ i ∈ s, aux i ∈ large := fun i hi => Finset.mem_image.mpr ⟨i, hi, rfl⟩
  have small_bound : ∀ p ∈ small, p ≤ k := fun p hp =>
    Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hp).1)
  have small_prime : ∀ p ∈ small, p.Prime := fun _ hp => (Finset.mem_filter.mp hp).2
  have in_small : ∀ p : ℕ, p.Prime → p ≤ k → p ∈ small := fun p hpp hpk =>
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hpk), hpp⟩
  have aux_not_small : ∀ i, aux i ∉ small := fun i h => (not_le_of_gt (aux_big i)) (small_bound _ h)
  have prime_mem : ∀ p ∈ ps, p.Prime := by
    intro p hp
    rcases Finset.mem_union.mp hp with h | h
    · exact small_prime p h
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
      exact aux_prime i
  have bounds : ∀ i ∈ s, 1 ≤ i ∧ i ≤ k := fun i hi =>
    Finset.mem_Icc.mp (Finset.mem_filter.mp hi).1
  let r := fun p => if p ^ 2 ≤ k then M else 0
  let F := fun i => small.filter (fun p => p ∣ r p + i)
  let D := fun i => ∏ p ∈ F i, p
  let flip := fun i => ArithmeticFunction.moebius (D i) ≠ -sign i
  let residue := fun p => if p ∈ small then r p else
    if flip (Function.invFun aux p) then p - Function.invFun aux p else 0
  have residue_small : ∀ p ∈ small, residue p = r p := by
    intro p hp
    exact if_pos hp
  have residue_aux : ∀ i, residue (aux i) = if flip i then aux i - i else 0 := by
    intro i
    dsimp [residue]
    rw [if_neg (aux_not_small i), Function.leftInverse_invFun aux_injective i]
  have nonzero : ∀ p ∈ ps, p ^ 2 ≠ 0 := fun p hp => pow_ne_zero _ (prime_mem p hp).ne_zero
  have pairwise : Set.Pairwise (ps : Set ℕ) (fun p q => Nat.Coprime (p ^ 2) (q ^ 2)) := by
    intro p hp q hq hne
    exact (((Nat.coprime_primes (prime_mem p hp) (prime_mem q hq)).mpr hne).pow_left 2).pow_right 2
  let B := Nat.chineseRemainderOfFinset residue (fun p => p ^ 2) ps nonzero pairwise
  have hB_lt : (B : ℕ) < ∏ p ∈ ps, p ^ 2 :=
    Nat.chineseRemainderOfFinset_lt_prod residue (fun p => p ^ 2) nonzero pairwise
  have hSmallMod : ∀ p ∈ small, Nat.ModEq (p ^ 2) (B : ℕ) (r p) := by
    intro p hp
    simpa only [residue_small p hp] using B.property p (Finset.mem_union_left large hp)
  have hAuxMod : ∀ j ∈ s, Nat.ModEq (aux j ^ 2) (B : ℕ)
      (if flip j then aux j - j else 0) := by
    intro j hj
    simpa only [residue_aux j] using B.property (aux j) (Finset.mem_union_right small (aux_large j hj))
  have hSmallDiv : ∀ p ∈ small, ∀ i, (p ∣ (B : ℕ) + i) ↔ p ∣ r p + i := by
    intro p hp i
    exact dvd_iff_of_modEq (((hSmallMod p hp).of_dvd (dvd_pow_self _ (by decide : 2 ≠ 0))).add_right i)
  have hAuxDiv : ∀ i ∈ s, ∀ j ∈ s, (aux j ∣ (B : ℕ) + i) ↔ j = i ∧ flip i := by
    intro i hi j hj
    rw [dvd_iff_of_modEq (((hAuxMod j hj).of_dvd (dvd_pow_self _ (by decide : 2 ≠ 0))).add_right i)]
    have hiBound := bounds i hi
    have hjBound := bounds j hj
    have hbig := aux_big j
    by_cases h : flip j
    · rw [if_pos h]
      constructor
      · intro hd
        have hval := only_multiple_below_twice (p := aux j) (by omega) (by omega) hd
        have heq : j = i := by omega
        exact ⟨heq, heq ▸ h⟩
      · rintro ⟨rfl, _⟩
        rw [Nat.sub_add_cancel (by omega : j ≤ aux j)]
    · rw [if_neg h, zero_add]
      constructor
      · intro hd
        have := Nat.le_of_dvd hiBound.1 hd
        omega
      · rintro ⟨rfl, hyes⟩
        exact (h hyes).elim
  refine ⟨⟨ps, prime_mem, (fun p hp hpk => Finset.mem_union_left large (in_small p hp hpk)),
    B, hB_lt, ?_, ?_, ?_⟩⟩
  · intro i hi p hp
    rcases Finset.mem_union.mp hp with h | h
    · rw [dvd_iff_of_modEq ((hSmallMod p h).add_right i)]
      dsimp [r]
      split_ifs with hpk
      · exact (Finset.mem_filter.mp hi).2 p (small_prime p h) hpk
      · rw [zero_add]
        intro hd
        exact hpk ((Nat.le_of_dvd (bounds i hi).1 hd).trans (bounds i hi).2)
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp h
      intro hd
      have hd' := (dvd_pow_self (aux j) (by decide : 2 ≠ 0)).trans hd
      obtain ⟨rfl, hflip⟩ := (hAuxDiv i hi j hj).mp hd'
      have h := (dvd_iff_of_modEq ((hAuxMod j hj).add_right j)).mp hd
      have hle : j ≤ aux j := (bounds j hj).2.trans (aux_big j).le
      rw [if_pos hflip, Nat.sub_add_cancel hle, pow_two] at h
      exact Nat.squarefree_iff_prime_squarefree.mp (aux_prime j).squarefree (aux j) (aux_prime j) h
  · intro i hi
    unfold fixedFactor
    have factor_set : ps.filter (fun p => p ∣ (B : ℕ) + i) = if flip i then insert (aux i) (F i) else F i := by
      ext p
      by_cases hps : p ∈ small
      · have hne : p ≠ aux i := fun h => aux_not_small i (h ▸ hps)
        by_cases h : flip i <;> simp [ps, F, hps, hne, h, hSmallDiv p hps]
      · by_cases hpL : p ∈ large
        · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hpL
          by_cases h : flip i <;>
            simp [ps, F, aux_not_small j, hpL, hAuxDiv i hi j hj, aux_injective.eq_iff, h]
        · have hne : p ≠ aux i := fun h => hpL (h.symm ▸ aux_large i hi)
          by_cases h : flip i <;> simp [ps, F, hps, hpL, hne, h]
    rw [factor_set]
    by_cases hflip : flip i
    · rw [if_pos hflip, Finset.prod_insert (fun h => aux_not_small i (Finset.mem_filter.mp h).1)]
      have hcop : Nat.Coprime (aux i) (D i) := (aux_prime i).coprime_iff_not_dvd.mpr <| by
        intro hd
        obtain ⟨p, hp, hd'⟩ := (prime_dvd_product (aux_prime i) (F i) id).mp hd
        have hps := (Finset.mem_filter.mp hp).1
        exact aux_not_small i (prime_eq_of_dvd (aux_prime i) (small_prime p hps) hd' ▸ hps)
      have hsq := squarefree_prime_product (F i) (fun p hp => small_prime p (Finset.mem_filter.mp hp).1)
      have habs := ArithmeticFunction.abs_moebius_eq_one_of_squarefree hsq
      have hChoice : ArithmeticFunction.moebius (D i) = 1 ∨ ArithmeticFunction.moebius (D i) = -1 :=
        (abs_eq (by decide : (0 : ℤ) ≤ 1)).mp habs
      have heq : ArithmeticFunction.moebius (D i) = sign i := by
        change ArithmeticFunction.moebius (D i) ≠ -sign i at hflip
        rcases hChoice with h1 | h1 <;> rcases sign_spec i hi with h2 | h2 <;> omega
      change ArithmeticFunction.moebius (aux i * D i) = -sign i
      rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop,
        ArithmeticFunction.moebius_apply_prime (aux_prime i), heq]
      ring
    · rw [if_neg hflip]
      exact not_ne_iff.mp hflip
  · intro i hi hnot
    have h : ¬ ∀ p : ℕ, p.Prime → p ^ 2 ≤ k → ¬ p ^ 2 ∣ M + i := fun hall =>
      hnot (Finset.mem_filter.mpr ⟨hi, hall⟩)
    simp only [not_forall, not_not] at h
    obtain ⟨p, hpp, hpk, hdiv⟩ := h
    have hp2 : p ≤ p ^ 2 := Nat.le_of_dvd (pow_pos hpp.pos _) (dvd_pow_self _ (by decide : 2 ≠ 0))
    have hpS := in_small p hpp (hp2.trans hpk)
    refine ⟨p, Finset.mem_union_left large hpS, ?_⟩
    apply (dvd_iff_of_modEq ((hSmallMod p hpS).add_right i)).mpr
    simpa only [r, if_pos hpk] using hdiv

private def twoSquareOffsets (M k : ℕ) : Finset ℕ :=
  (Finset.Icc 1 k).filter fun i => (k < 4 ∨ ¬4 ∣ M + i) ∧ (k < 9 ∨ ¬9 ∣ M + i)

private theorem good_eq_two_square (M k : ℕ) (hk : k ≤ 20) :
    goodOffsets M k = twoSquareOffsets M k := by
  classical
  ext i
  simp only [goodOffsets, twoSquareOffsets, Finset.mem_filter]
  refine and_congr_right ?_
  intro _
  constructor
  · intro h
    constructor
    · by_cases h4 : 4 ≤ k
      · exact Or.inr (h 2 Nat.prime_two h4)
      · exact Or.inl (by omega)
    · by_cases h9 : 9 ≤ k
      · exact Or.inr (h 3 Nat.prime_three h9)
      · exact Or.inl (by omega)
  · rintro ⟨h4, h9⟩ p hp hp2
    have hpUpper : p ≤ 4 := by
      by_contra! h
      have h25 := Nat.mul_le_mul h h
      rw [pow_two] at hp2
      omega
    have hpLower := hp.two_le
    have hpCases : p = 2 ∨ p = 3 ∨ p = 4 := by omega
    rcases hpCases with rfl | rfl | rfl
    · exact h4.resolve_left (by omega)
    · exact h9.resolve_left (by omega)
    · exact (by decide : ¬Nat.Prime 4) hp |>.elim

private theorem two_square_periodic (M k : ℕ) :
    twoSquareOffsets (M % 36) k = twoSquareOffsets M k := by
  ext i
  have h36 := Nat.mod_modEq M 36
  have h4 := dvd_iff_of_modEq ((h36.of_dvd (by decide : 4 ∣ 36)).add_right i)
  have h9 := dvd_iff_of_modEq ((h36.of_dvd (by decide : 9 ∣ 36)).add_right i)
  simp [twoSquareOffsets, h4, h9]

private def smallMaximum (k : ℕ) : ℕ :=
  (Finset.range 36).sup (fun m => (twoSquareOffsets m k).card)

private theorem QPlus_eq_small_maximum (k : ℕ) (hk : k ≤ 20) : QPlus k = smallMaximum k := by
  classical
  let S : Set ℕ := {q | ∃ M, q = Q M k}
  have hs : S.Nonempty := ⟨Q 0 k, 0, rfl⟩
  have hQ : ∀ M, Q M k ≤ smallMaximum k := by
    intro M
    rw [← good_offsets_card, good_eq_two_square M k hk, ← two_square_periodic M k]
    exact Finset.le_sup (f := fun m => (twoSquareOffsets m k).card)
      (Finset.mem_range.mpr (Nat.mod_lt _ (by decide)))
  have hBdd : BddAbove S := ⟨smallMaximum k, by rintro _ ⟨M, rfl⟩; exact hQ M⟩
  apply le_antisymm
  · exact csSup_le hs fun _ h => by obtain ⟨M, rfl⟩ := h; exact hQ M
  · refine Finset.sup_le fun M _ => ?_
    rw [← good_eq_two_square M k hk, good_offsets_card]
    exact le_csSup hBdd ⟨M, rfl⟩

private def signedBlock (M k : ℕ) : ℤ :=
  ∑ n ∈ Finset.Icc (M + 1) (M + k), ArithmeticFunction.moebius n

private def witnesses : List (ℕ × ℕ × ℕ) :=
  [(1,0,1), (2,13,1), (3,32,28), (4,31,1), (5,90,100), (6,140,280),
    (7,212,428), (8,211,427), (9,212,2080), (10,3089,6297), (11,3092,30088),
    (12,3089,30087), (13,3089,143490), (14,3089,567353), (15,38404,693676),
    (16,38403,693675), (17,3089,8228), (18,3089,693673), (19,38400,1432676),
    (20,38399,1123290)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem checked_witnesses : ∀ row ∈ witnesses,
    signedBlock row.2.1 row.1 = (smallMaximum row.1 : ℤ) ∧
    signedBlock row.2.2 row.1 = -(smallMaximum row.1 : ℤ) := by
  decide +kernel

private theorem witness_lengths : witnesses.map Prod.fst = List.range' 1 20 := by decide

theorem signed_extrema_through_twenty (k : ℕ) (hk1 : 1 ≤ k) (hk20 : k ≤ 20) :
    (∃ M, signedBlock M k = (QPlus k : ℤ)) ∧
    (∃ M, signedBlock M k = -(QPlus k : ℤ)) := by
  have hk : k ∈ witnesses.map Prod.fst := by
    rw [witness_lengths, List.mem_range']
    exact ⟨k - 1, by omega, by omega⟩
  obtain ⟨⟨L, plus, minus⟩, hRow, hEq⟩ := List.mem_map.mp hk
  change L = k at hEq
  subst L
  rw [QPlus_eq_small_maximum k hk20]
  exact ⟨⟨plus, (checked_witnesses _ hRow).1⟩, ⟨minus, (checked_witnesses _ hRow).2⟩⟩


theorem main : H1 → H2 → type_of% @OMA.S_oeis_a083544.main := by
  intro positive negative k hk
  by_cases hsmall : k ≤ 20
  · exact signed_extrema_through_twenty k hk hsmall
  classical
  obtain ⟨M, hM⟩ := exists_maximizer k
  have signed (e : ℤ) (he : e = 1 ∨ e = -1) (supply : PrimeTuplesWithSign (-e)) :
    ∃ N : ℕ, (∑ n ∈ Finset.Icc (N + 1) (N + k), ArithmeticFunction.moebius n) = (QPlus k : ℤ) * e := by
    obtain ⟨P⟩ := construct_profile (k := k) (M := M) (fun _ => e) (fun _ _ => he)
    obtain ⟨N, hN⟩ := profile_realized P
      (supply k (lt_of_not_ge hsmall) _ _ _ (Finset.filter_subset _ _) P.small_mem P.sign_fixed)
    refine ⟨N, ?_⟩
    rw [← interval_map_shift N k, Finset.sum_map]
    change (∑ i ∈ Finset.Icc 1 k, ArithmeticFunction.moebius (N + i)) = (QPlus k : ℤ) * e
    calc
      _ = ∑ i ∈ Finset.Icc 1 k, if i ∈ goodOffsets M k then e else 0 := Finset.sum_congr rfl hN
      _ = ∑ i ∈ goodOffsets M k, e := by
        rw [← Finset.sum_filter]
        congr 1
        ext i
        simp only [Finset.mem_filter, and_iff_right_iff_imp]
        exact fun hi => (Finset.mem_filter.mp hi).1
      _ = (QPlus k : ℤ) * e := by simp [hM]
  exact ⟨by simpa using signed 1 (Or.inl rfl) positive,
    by simpa using signed (-1) (Or.inr rfl) (by simpa [H2] using negative)⟩

end OMA.R_oeis_a083544_R1
