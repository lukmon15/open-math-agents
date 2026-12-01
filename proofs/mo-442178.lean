import OMAStatements.S_mo_442178

namespace Proof_S_mo_442178

open Finset
open scoped BigOperators

private def bit (b : Bool) : ℤ := if b then 1 else 0
private def gap (a b : Bool) : ℤ := if a = b then 0 else 1

private lemma gap_eq (a b : Bool) : gap a b = bit a + bit b - 2 * (bit a * bit b) := by
  cases a <;> cases b <;> decide

private lemma gap_zero_left (b : Bool) : gap false b = bit b := by
  cases b <;> decide

private lemma gap_one_left (b : Bool) : gap true b = 1 - bit b := by
  cases b <;> decide

private lemma dist_sum {I : Type*} [Fintype I] (u v : I → Bool) :
    (hammingDist u v : ℤ) = ∑ c, gap (u c) (v c) := by
  unfold hammingDist
  calc
    _ = ∑ c ∈ univ.filter (fun c => u c ≠ v c), (1 : ℤ) := by simp
    _ = _ := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro c _
      by_cases h : u c = v c <;> simp [gap, h]

private def ones {X : Type*} [Fintype X] (p : X → Bool) : ℤ := ∑ x, bit (p x)

private def columnSum {X Y : Type*} [Fintype X] [Fintype Y]
    (p : X → Bool) (q : Y → Bool) : ℤ := ∑ x, ∑ y, gap (p x) (q y)

private lemma columnSum_eq {X Y : Type*} [Fintype X] [Fintype Y]
    (p : X → Bool) (q : Y → Bool) :
    columnSum p q =
      (Fintype.card Y : ℤ) * ones p + (Fintype.card X : ℤ) * ones q - 2 * (ones p * ones q) := by
  unfold columnSum ones
  simp only [gap_eq, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]

private def distanceSum {X Y I : Type*} [Fintype X] [Fintype Y] [Fintype I]
    (p : X → I → Bool) (q : Y → I → Bool) : ℤ := ∑ x, ∑ y, (hammingDist (p x) (q y) : ℤ)

private lemma distanceSum_columns {X Y I : Type*} [Fintype X] [Fintype Y] [Fintype I]
    (p : X → I → Bool) (q : Y → I → Bool) :
    distanceSum p q = ∑ c, columnSum (fun x => p x c) (fun y => q y c) := by
  unfold distanceSum columnSum
  simp_rw [dist_sum]
  calc
    _ = ∑ x, ∑ c, ∑ y, gap (p x c) (q y c) :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

private lemma distanceSum_le {X Y I : Type*} [Fintype X] [Fintype Y] [Fintype I]
    (p : X → I → Bool) (q : Y → I → Bool) (k : ℤ)
    (h : ∀ x y, (hammingDist (p x) (q y) : ℤ) ≤ k) :
    distanceSum p q ≤ (Fintype.card X : ℤ) * ((Fintype.card Y : ℤ) * k) := by
  calc
    _ ≤ ∑ _x : X, ∑ _y : Y, k :=
      Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => h x y
    _ = _ := by simp

private lemma distanceSum_ge {X I : Type*} [Fintype X] [Fintype I]
    (p : X → I → Bool) (k : ℤ)
    (h : ∀ x y, x ≠ y → k ≤ (hammingDist (p x) (p y) : ℤ)) :
    (Fintype.card X : ℤ) * (((Fintype.card X : ℤ) - 1) * k) ≤ distanceSum p p := by
  classical
  unfold distanceSum
  calc
    _ = ∑ _x : X, ((Fintype.card X : ℤ) - 1) * k := by simp
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro x hx
      calc
        _ = ∑ _y ∈ (univ : Finset X).erase x, k := by
          have hc : ((univ.erase x).card : ℤ) + 1 = ((univ : Finset X).card : ℤ) := by
            exact_mod_cast Finset.card_erase_add_one hx
          rw [Finset.card_univ] at hc
          simp only [Finset.sum_const, nsmul_eq_mul]
          rw [show ((univ.erase x).card : ℤ) = (Fintype.card X : ℤ) - 1 by
            omega]
        _ ≤ ∑ y ∈ (univ : Finset X).erase x, (hammingDist (p x) (p y) : ℤ) :=
          Finset.sum_le_sum fun y hy => h x y (Finset.ne_of_mem_erase hy).symm
        _ = _ := by
          rw [← Finset.sum_erase_add _ _ hx, hammingDist_self, Nat.cast_zero, add_zero]

private lemma consecutive_product (z : ℤ) : 0 ≤ z * (z - 1) := by
  by_cases hz : z ≤ 0
  · exact mul_nonneg_of_nonpos_of_nonpos hz (by omega)
  · exact mul_nonneg (by omega) (by omega)

-- The parts differ in size by one. Each coordinate contributes at least as much
-- across the parts as it does to the sum of the two within-part counts.
private lemma cut_inequality {t : ℕ} (p : Fin (2 * t) → Bool) (q : Fin (2 * t + 1) → Bool) :
    columnSum p p + columnSum q q ≤ 2 * columnSum p q := by
  simp only [columnSum_eq, Fintype.card_fin, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
    Nat.cast_one]
  nlinarith only [consecutive_product (ones p - ones q + 1)]

private lemma threshold_lower {n t k : ℕ} (ht : 0 < t)
    (p : Fin (2 * t) → Fin n → Bool) (q : Fin (2 * t + 1) → Fin n → Bool)
    (hp : ∀ i j, i ≠ j → k < hammingDist (p i) (p j))
    (hq : ∀ i j, i ≠ j → k < hammingDist (q i) (q j))
    (hc : ∀ i j, hammingDist (p i) (q j) ≤ k) : 2 * t ≤ k := by
  have hcut : distanceSum p p + distanceSum q q ≤ 2 * distanceSum p q := by
    simp only [distanceSum_columns, ← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_le_sum fun c _ => cut_inequality (p · c) (q · c)
  have hl := distanceSum_ge p ((k : ℤ) + 1) (fun i j hij => by exact_mod_cast hp i j hij)
  have hr := distanceSum_ge q ((k : ℤ) + 1) (fun i j hij => by exact_mod_cast hq i j hij)
  have hc' := distanceSum_le p q (k : ℤ) (fun i j => by exact_mod_cast hc i j)
  simp only [Fintype.card_fin, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at hl hr hc'
  by_contra! hk
  have hpos : 0 < (t : ℤ) * (2 * (t : ℤ) - (k : ℤ)) :=
    mul_pos (by exact_mod_cast ht) (by omega)
  nlinarith only [hcut, hl, hr, hc', hpos]

private lemma rightColumn_eq {t : ℕ} (q : Fin (2 * t + 1) → Bool) :
    columnSum q q = 2 * ((2 * (t : ℤ) + 1) * ones q - (ones q)^2) := by
  rw [columnSum_eq, Fintype.card_fin]
  push_cast
  ring

private lemma rightColumn_bound {t : ℕ} (q : Fin (2 * t + 1) → Bool) :
    columnSum q q ≤ 2 * (t : ℤ) * ((t : ℤ) + 1) := by
  nlinarith only [rightColumn_eq q, consecutive_product (ones q - (t : ℤ))]

private lemma rightColumn_balanced {t : ℕ} (q : Fin (2 * t + 1) → Bool)
    (h : columnSum q q = 2 * (t : ℤ) * ((t : ℤ) + 1)) :
    ones q = (t : ℤ) ∨ ones q = (t : ℤ) + 1 := by
  have hz : (ones q - (t : ℤ)) * (ones q - (t : ℤ) - 1) = 0 := by
    nlinarith only [h, rightColumn_eq q]
  rcases mul_eq_zero.mp hz with h' | h' <;> omega

private lemma threshold_upper {n t k : ℕ} (ht : 0 < t) (hn : n ≤ 4 * t + 1)
    (q : Fin (2 * t + 1) → Fin n → Bool)
    (hq : ∀ i j, i ≠ j → k < hammingDist (q i) (q j)) : k ≤ 2 * t := by
  have ht' : (0 : ℤ) < t := by exact_mod_cast ht
  have hc : 0 < 2 * (t : ℤ) * ((t : ℤ) + 1) := by positivity
  have hupper : distanceSum q q ≤ (n : ℤ) * (2 * (t : ℤ) * ((t : ℤ) + 1)) := by
    rw [distanceSum_columns]
    calc
      _ ≤ ∑ _c : Fin n, 2 * (t : ℤ) * ((t : ℤ) + 1) :=
        Finset.sum_le_sum fun c _ => rightColumn_bound (q · c)
      _ = _ := by simp
  have hdim : (n : ℤ) ≤ 4 * (t : ℤ) + 1 := by exact_mod_cast hn
  have hh := mul_le_mul_of_nonneg_right hdim hc.le
  by_contra! hk
  have hl := distanceSum_ge q (2 * (t : ℤ) + 2) (fun i j hij => by
    have := hq i j hij
    omega)
  simp only [Fintype.card_fin, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at hl
  nlinarith only [hupper, hh, hl, hc]

private def parityBit {n : ℕ} (u : Fin n → Bool) : Bool := decide (ones u % 2 = 1)

private lemma bit_parityBit {n : ℕ} (u : Fin n → Bool) : bit (parityBit u) = ones u % 2 := by
  by_cases h : ones u % 2 = 1 <;> simp [bit, parityBit, h] <;> omega

private def appendParity {n : ℕ} (u : Fin n → Bool) : Fin (n + 1) → Bool :=
  Fin.cons (parityBit u) u

private lemma appendParity_dist {n : ℕ} (u v : Fin n → Bool) :
    (hammingDist (appendParity u) (appendParity v) : ℤ) =
      (hammingDist u v : ℤ) + gap (parityBit u) (parityBit v) := by
  simp only [dist_sum, appendParity, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
  ring

private lemma appendParity_bounds {n : ℕ} (u v : Fin n → Bool) :
    (hammingDist u v : ℤ) ≤ (hammingDist (appendParity u) (appendParity v) : ℤ) ∧
    (hammingDist (appendParity u) (appendParity v) : ℤ) ≤ (hammingDist u v : ℤ) + 1 ∧
    (hammingDist (appendParity u) (appendParity v) : ℤ) % 2 = 0 := by
  rw [appendParity_dist]
  have hgap : 0 ≤ gap (parityBit u) (parityBit v) ∧ gap (parityBit u) (parityBit v) ≤ 1 := by
    by_cases h : parityBit u = parityBit v <;> simp [gap, h]
  refine ⟨by omega, by omega, ?_⟩
  have hform : (hammingDist u v : ℤ) = ones u + ones v - 2 * (∑ c, bit (u c) * bit (v c)) := by
    simp only [dist_sum, ones, gap_eq, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]
  rw [hform, gap_eq, bit_parityBit, bit_parityBit]
  omega

private lemma terms_eq_of_sum_eq {I : Type*} [Fintype I] {f g : I → ℤ}
    (hle : ∀ i, f i ≤ g i) (heq : ∑ i, f i = ∑ i, g i) (i : I) : f i = g i := by
  by_contra hne
  have hlt := Finset.sum_lt_sum (fun i _ => hle i)
    ⟨i, Finset.mem_univ i, lt_of_le_of_ne (hle i) hne⟩
  exact (ne_of_lt hlt) heq

-- The parity coordinate makes the within-part distances even. The bound on
-- their sum is then attained, forcing every column to be as balanced as possible.
private lemma balanced_columns {n t : ℕ} (ht : 0 < t) (hn : n ≤ 4 * t + 2)
    (q : Fin (2 * t + 1) → Fin n → Bool)
    (hq : ∀ i j, i ≠ j → (2 * (t : ℤ) + 2) ≤ (hammingDist (q i) (q j) : ℤ)) :
    (n : ℤ) = 4 * (t : ℤ) + 2 ∧
    ∀ c, ones (q · c) = (t : ℤ) ∨ ones (q · c) = (t : ℤ) + 1 := by
  let C : ℤ := 2 * (t : ℤ) * ((t : ℤ) + 1)
  have ht' : (0 : ℤ) < t := by exact_mod_cast ht
  have hC : 0 < C := by dsimp [C]; positivity
  have hdim : (n : ℤ) ≤ 4 * (t : ℤ) + 2 := by exact_mod_cast hn
  have hl : (4 * (t : ℤ) + 2) * C ≤ distanceSum q q := by
    have h := distanceSum_ge q (2 * (t : ℤ) + 2) hq
    simp only [Fintype.card_fin, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at h
    dsimp [C]
    nlinarith only [h]
  have hu : distanceSum q q ≤ ∑ _c : Fin n, C := by
    rw [distanceSum_columns]
    exact Finset.sum_le_sum fun c _ => rightColumn_bound (q · c)
  have hconst : (∑ _c : Fin n, C) = (n : ℤ) * C := by simp
  have hh := mul_le_mul_of_nonneg_right hdim hC.le
  have hd : (n : ℤ) = 4 * (t : ℤ) + 2 := by
    apply le_antisymm hdim
    by_contra! h
    have hlt := mul_lt_mul_of_pos_right h hC
    linarith
  refine ⟨hd, fun c => rightColumn_balanced (q · c) ?_⟩
  have he : (∑ c, columnSum (q · c) (q · c)) = ∑ _c : Fin n, C := by
    rw [← distanceSum_columns, hconst]
    linarith
  exact terms_eq_of_sum_eq (fun c => rightColumn_bound (q · c)) he c

private lemma distance_to_column {Y : Type*} [Fintype Y] (q : Y → Bool) (b : Bool) :
    ∑ y, gap b (q y) = if b then (Fintype.card Y : ℤ) - ones q else ones q := by
  cases b <;> simp [gap_zero_left, gap_one_left, ones, Finset.sum_sub_distrib]

private lemma column_minimizer {t : ℕ} (q : Fin (2 * t + 1) → Bool) (b : Bool)
    (h : ones q = (t : ℤ) ∨ ones q = (t : ℤ) + 1) :
    (t : ℤ) ≤ ∑ y, gap b (q y) ∧
      ((∑ y, gap b (q y)) = (t : ℤ) → b = decide ((t : ℤ) < ones q)) := by
  rw [distance_to_column, Fintype.card_fin]
  push_cast
  rcases h with h | h
  · cases b <;> simp [h]
    omega
  · have hlt : (t : ℤ) < (t : ℤ) + 1 := by omega
    cases b <;> simp [h, hlt]
    omega

-- A word within the threshold of the whole larger part must take the majority
-- bit in every column. In particular, there is at most one such word.
private lemma eq_majority {n t : ℕ} (hn : (n : ℤ) = 4 * (t : ℤ) + 2)
    (q : Fin (2 * t + 1) → Fin n → Bool)
    (hq : ∀ c, ones (q · c) = (t : ℤ) ∨ ones (q · c) = (t : ℤ) + 1)
    (u : Fin n → Bool) (hu : ∀ j, (hammingDist u (q j) : ℤ) ≤ 2 * (t : ℤ)) :
    u = fun c => decide ((t : ℤ) < ones (q · c)) := by
  have hmin (c : Fin n) := column_minimizer (q · c) (u c) (hq c)
  have hub : ∑ c, ∑ j, gap (u c) (q j c) ≤ ∑ _c : Fin n, (t : ℤ) := by
    calc
      _ = ∑ j, (hammingDist u (q j) : ℤ) := by
        simp only [dist_sum]
        exact Finset.sum_comm
      _ ≤ ∑ _j : Fin (2 * t + 1), 2 * (t : ℤ) := Finset.sum_le_sum fun j _ => hu j
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        rw [hn]
        ring
  have he := le_antisymm hub (Finset.sum_le_sum fun c _ => (hmin c).1)
  funext c
  exact (hmin c).2 (terms_eq_of_sum_eq (fun i => (hmin i).1) he.symm c).symm

private lemma no_codes {n t k : ℕ} (ht : 0 < t) (hn : n ≤ 4 * t + 1)
    (p : Fin (2 * t) → Fin n → Bool) (q : Fin (2 * t + 1) → Fin n → Bool)
    (hp : ∀ i j, i ≠ j → k < hammingDist (p i) (p j))
    (hq : ∀ i j, i ≠ j → k < hammingDist (q i) (q j))
    (hc : ∀ i j, hammingDist (p i) (q j) ≤ k) : False := by
  have hk := le_antisymm (threshold_upper ht hn q hq) (threshold_lower ht p q hp hq hc)
  subst k
  let q' : Fin (2 * t + 1) → Fin (n + 1) → Bool := fun j => appendParity (q j)
  have hq' (i j : Fin (2 * t + 1)) (hij : i ≠ j) :
      2 * (t : ℤ) + 2 ≤ (hammingDist (q' i) (q' j) : ℤ) := by
    have hd : 2 * (t : ℤ) < (hammingDist (q i) (q j) : ℤ) := by exact_mod_cast hq i j hij
    have he := appendParity_bounds (q i) (q j)
    change _ ≤ (hammingDist (appendParity (q i)) (appendParity (q j)) : ℤ)
    omega
  obtain ⟨hdim, hbal⟩ := balanced_columns ht (by omega : n + 1 ≤ 4 * t + 2) q' hq'
  have hnear (i : Fin (2 * t)) (j : Fin (2 * t + 1)) :
      (hammingDist (appendParity (p i)) (q' j) : ℤ) ≤ 2 * (t : ℤ) := by
    have hd : (hammingDist (p i) (q j) : ℤ) ≤ 2 * (t : ℤ) := by exact_mod_cast hc i j
    have he := appendParity_bounds (p i) (q j)
    change (hammingDist (appendParity (p i)) (appendParity (q j)) : ℤ) ≤ _
    omega
  let a : Fin (2 * t) := ⟨0, by omega⟩
  let b : Fin (2 * t) := ⟨1, by omega⟩
  have hab : a ≠ b := by
    intro h
    have hv := congrArg Fin.val h
    simp [a, b] at hv
  have he : appendParity (p a) = appendParity (p b) :=
    (eq_majority hdim q' hbal _ (hnear a)).trans (eq_majority hdim q' hbal _ (hnear b)).symm
  have he' : p a = p b := by
    funext c
    simpa [appendParity] using congrFun he c.succ
  have h := hp a b hab
  simp [he'] at h

private def bipartite (t : ℕ) : SimpleGraph (Fin (2 * t + (2 * t + 1))) :=
  (completeBipartiteGraph (Fin (2 * t)) (Fin (2 * t + 1))).comap finSumFinEquiv.symm

private lemma no_bipartite_representation (t : ℕ) (ht : 0 < t) :
    ¬ OMA.S_mo_442178.HammingNumLE (bipartite t) (2 * t + (2 * t + 1)) := by
  rintro ⟨n, k, _, _, hn, f, _, hf⟩
  let e : Fin (2 * t) ⊕ Fin (2 * t + 1) ≃ Fin (2 * t + (2 * t + 1)) := finSumFinEquiv
  have he (v w : Fin (2 * t) ⊕ Fin (2 * t + 1)) (h : v ≠ w) :
      (completeBipartiteGraph (Fin (2 * t)) (Fin (2 * t + 1))).Adj v w ↔
        hammingDist (f (e v)) (f (e w)) ≤ k := by
    simpa [bipartite, e] using hf (e v) (e w) (e.injective.ne h)
  refine no_codes (k := k) ht (by omega : n ≤ 4 * t + 1)
    (fun i => f (e (.inl i))) (fun j => f (e (.inr j))) ?_ ?_ ?_
  · intro i j hij
    apply lt_of_not_ge
    have h := he (.inl i) (.inl j) (fun h => hij (Sum.inl.inj h))
    simpa [completeBipartiteGraph] using h
  · intro i j hij
    apply lt_of_not_ge
    have h := he (.inr i) (.inr j) (fun h => hij (Sum.inr.inj h))
    simpa [completeBipartiteGraph] using h
  · intro i j
    exact (he (.inl i) (.inr j) (by simp)).mp (by simp [completeBipartiteGraph])

end Proof_S_mo_442178

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_442178.main) := by
  rintro ⟨n₀, h⟩
  let t := n₀ + 1
  exact Proof_S_mo_442178.no_bipartite_representation t (by omega)
    (h (2 * t + (2 * t + 1)) (by omega) (Proof_S_mo_442178.bipartite t))
