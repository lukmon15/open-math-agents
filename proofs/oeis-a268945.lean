import OMAStatements.S_oeis_a268945

/-!
OEIS A268945 (R. H. Hardin, Feb 16 2016): Number of length-4 0..n arrays with no repeated value unequal to the previous repeated value plus one mod n+1.
Conjectures from Colin Barker, Jan 17 2019: G.f.: x*(10 + 13*x + 5*x^2 - 5*x^3 + x^4) / (1 - x)^5. a(n) = 5*a(n-1) - 10*a(n-2) + 10*a(n-3) - 5*a(n-4) + a(n-5) for n>5.

Proof. The repeated values are the values of the adjacent equal pairs, in order (`reps`), and the
condition is that consecutive repeated values p, c satisfy c = p + 1 in Fin (n + 1). Reading the
array from the left with state (last value v, last repeated value r), G(m, v, r) counts the valid
continuations by m entries and G(m + 1, v, r) = [R r v] G(m, v, v) + sum over a != v of G(m, a, r)
(`Vd_cons`, `G_succ`). The relation only depends on the class of c - p (0, 1, -1 or other), and
every class but the last has one member, so for n >= 2 G(m, v, r) = g_m(class of v - r) and
G(m, v, none) = h_m (`compress`) with polynomial recursions in n, and a(n) = (n + 1) h_3(n)
(`a_poly`); a(1) is computed directly. The g.f. and the recurrence follow by comparing
coefficients.
-/

namespace OMA.S_oeis_a268945

open PowerSeries Finset


/-- The relation between consecutive repeated values. -/
def R {n : ℕ} (p c : Fin (n + 1)) : Prop := c = p + 1

instance {n : ℕ} : DecidableRel (@R n) := fun p c => by unfold R; infer_instance

lemma reps_cons {m N : ℕ} (v : Fin N) (t : Fin (m + 1) → Fin N) :
    reps (Fin.cons v t : Fin (m + 2) → Fin N) = (if v = t 0 then [v] else []) ++ reps t := by
  unfold reps
  rw [List.finRange_succ, List.filterMap_cons, List.filterMap_map]
  have hf : ((fun i : Fin (m + 1) => if (Fin.cons v t : Fin (m + 2) → Fin N) i.castSucc =
      (Fin.cons v t : Fin (m + 2) → Fin N) i.succ then some ((Fin.cons v t : Fin (m + 2) → Fin N)
        i.castSucc) else none) ∘ Fin.succ) =
      fun i : Fin m => if t i.castSucc = t i.succ then some (t i.castSucc) else none := by
    funext i
    simp only [Function.comp_apply, ← Fin.succ_castSucc, Fin.cons_succ]
  rw [hf]
  simp only [Fin.castSucc_zero, Fin.cons_zero, Fin.succ_zero_eq_one, Fin.cons_one]
  by_cases h : v = t 0 <;> simp [h]

/-- The arrays continuing from last value v with last repeated value r (none: no repeat yet). -/
def Vd {m n : ℕ} (r : Option (Fin (n + 1))) (v : Fin (n + 1)) (t : Fin m → Fin (n + 1)) : Prop :=
  (r.toList ++ reps (Fin.cons v t : Fin (m + 1) → Fin (n + 1))).IsChain R

instance {m n : ℕ} (r : Option (Fin (n + 1))) (v : Fin (n + 1)) :
    DecidablePred (@Vd m n r v) := fun t => by unfold Vd; infer_instance

lemma chain_opt {n : ℕ} (r : Option (Fin (n + 1))) (v : Fin (n + 1)) (l : List (Fin (n + 1))) :
    (r.toList ++ v :: l).IsChain R ↔ (∀ p ∈ r, R p v) ∧ (v :: l).IsChain R := by
  rcases r with _ | p
  · simp
  · simp

lemma Vd_zero {n : ℕ} (r : Option (Fin (n + 1))) (v : Fin (n + 1)) (t : Fin 0 → Fin (n + 1)) :
    Vd r v t := by
  rcases r with _ | p <;> simp [Vd, reps]

lemma Vd_cons {m n : ℕ} (r : Option (Fin (n + 1))) (v a : Fin (n + 1)) (s : Fin m → Fin (n + 1)) :
    Vd r v (Fin.cons a s : Fin (m + 1) → Fin (n + 1)) ↔
      if v = a then (∀ p ∈ r, R p v) ∧ Vd (some v) a s else Vd r a s := by
  unfold Vd
  rw [reps_cons, Fin.cons_zero]
  split_ifs with h
  · simp [chain_opt]
  · rw [List.nil_append]

/-- G m v r: the valid continuations by m entries. -/
def G {n : ℕ} (m : ℕ) (v : Fin (n + 1)) (r : Option (Fin (n + 1))) : ℕ :=
  ((univ : Finset (Fin m → Fin (n + 1))).filter (Vd r v)).card

lemma G_zero {n : ℕ} (v : Fin (n + 1)) (r : Option (Fin (n + 1))) : G 0 v r = 1 := by
  unfold G
  rw [card_eq_one]
  refine ⟨Fin.elim0, ?_⟩
  ext t
  simp only [mem_filter, mem_univ, true_and, mem_singleton]
  constructor
  · intro _
    funext i
    exact i.elim0
  · intro _
    exact Vd_zero r v t

lemma split_sum {q : ℕ} (v : Fin q) (P : ℕ) (Q : Fin q → ℕ) :
    ∑ b : Fin q, (if b = v then P else Q b) = P + ∑ b : Fin q, (if b = v then 0 else Q b) := by
  rw [← Finset.add_sum_erase univ _ (mem_univ v),
    ← Finset.add_sum_erase univ (fun b => if b = v then 0 else Q b) (mem_univ v)]
  simp only [if_true, zero_add]
  congr 1
  refine sum_congr rfl (fun b hb => ?_)
  rw [if_neg (ne_of_mem_erase hb), if_neg (ne_of_mem_erase hb)]

lemma G_succ {n : ℕ} (m : ℕ) (v : Fin (n + 1)) (r : Option (Fin (n + 1))) :
    G (m + 1) v r = (if ∀ p ∈ r, R p v then G m v (some v) else 0) +
      ∑ a : Fin (n + 1), if a = v then 0 else G m a r := by
  rw [← split_sum]
  unfold G
  rw [card_eq_sum_card_fiberwise (f := fun t => t 0) (t := univ) (by simp)]
  refine sum_congr rfl (fun a _ => ?_)
  rw [filter_filter]
  by_cases ha : a = v
  · subst ha
    rw [if_pos rfl]
    split_ifs with hr
    · refine card_bij' (fun t _ => Fin.tail t) (fun s _ => Fin.cons a s) ?_ ?_ ?_ ?_
      · intro t ht
        simp only [mem_filter, mem_univ, true_and] at ht ⊢
        obtain ⟨hV, h0⟩ := ht
        have e : t = Fin.cons a (Fin.tail t) := by aesop
        rw [e, Vd_cons, if_pos rfl] at hV
        exact hV.2
      · simp_all [mem_filter, mem_univ, true_and, Vd_cons]
      · aesop
      · simp
    · rw [card_eq_zero, filter_eq_empty_iff]
      rintro t - ⟨hV, h0⟩
      have e : t = Fin.cons a (Fin.tail t) := by aesop
      rw [e, Vd_cons, if_pos rfl] at hV
      exact hr hV.1
  · rw [if_neg ha]
    refine card_bij' (fun t _ => Fin.tail t) (fun s _ => Fin.cons a s) ?_ ?_ ?_ ?_
    · intro t ht
      simp only [mem_filter, mem_univ, true_and] at ht ⊢
      obtain ⟨hV, h0⟩ := ht
      have e : t = Fin.cons a (Fin.tail t) := by aesop
      rw [e, Vd_cons, if_neg (Ne.symm ha)] at hV
      exact hV
    · intro s hs
      simp only [mem_filter, mem_univ, true_and] at hs ⊢
      refine ⟨?_, rfl⟩
      rw [Vd_cons, if_neg (Ne.symm ha)]
      exact hs
    · aesop
    · simp

lemma a_eq (n : ℕ) : a n = ∑ v : Fin (n + 1), G 3 v none := by
  unfold a G
  rw [card_eq_sum_card_fiberwise (f := fun t => t 0) (t := univ) (by simp)]
  refine sum_congr rfl (fun v _ => ?_)
  rw [filter_filter]
  refine card_bij' (fun t _ => Fin.tail t) (fun s _ => Fin.cons v s) ?_ ?_ ?_ ?_
  · aesop
  · aesop
  · aesop
  · simp

/-- The class of a difference: 0, 1, -1 or other. -/
def κ {n : ℕ} (δ : Fin (n + 1)) : Fin 4 := if δ = 0 then 0 else if δ = 1 then 1 else if δ = -1 then 2 else 3

/-- Which classes of c - p satisfy the relation. -/
def ok : Fin 4 → Bool := ![false, true, false, false]

/-- For n >= 2 the classes 0, 1 and -1 of Fin (n + 1) are distinct. -/
lemma distinct3 {n : ℕ} (hn : 2 ≤ n) :
    (0 : Fin (n + 1)) ≠ 1 ∧ (1 : Fin (n + 1)) ≠ -1 ∧ (0 : Fin (n + 1)) ≠ -1 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · aesop
  · grind [Fin.val_one', Fin.coe_neg_one]
  · aesop

lemma R_iff {n : ℕ} (hn : 2 ≤ n) (p c : Fin (n + 1)) : R p c ↔ ok (κ (c - p)) = true := by
  obtain ⟨h01, h1m, h0m⟩ := distinct3 hn
  have hc1 : c = p + 1 ↔ c - p = 1 := (sub_eq_iff_eq_add').symm
  unfold R κ ok
  rw [hc1]
  generalize c - p = δ
  by_cases e0 : δ = 0
  · aesop
  · aesop

lemma card_cls {n : ℕ} (hn : 2 ≤ n) (F : Fin 4 → ℤ) (r : Fin (n + 1)) :
    ∑ a : Fin (n + 1), F (κ (a - r)) = F 0 + F 1 + F 2 + ((n : ℤ) - 2) * F 3 := by
  obtain ⟨h01, h1m, h0m⟩ := distinct3 hn
  rw [show ∑ a : Fin (n + 1), F (κ (a - r)) = ∑ d : Fin (n + 1), F (κ d) from
    Fintype.sum_equiv (Equiv.subRight r) _ _ (fun _ => rfl)]
  set S : Finset (Fin (n + 1)) := {0, 1, -1} with hS
  rw [← Finset.sum_add_sum_compl S]
  have hS3 : ∀ d ∈ Sᶜ, F (κ d) = F 3 := by
    intro d hd
    simp only [hS, mem_compl, mem_insert, mem_singleton, not_or] at hd
    simp [κ, hd.1, hd.2.1, hd.2.2]
  rw [sum_congr rfl hS3, sum_const, card_compl, hS]
  rw [card_insert_of_notMem (by simp [h01, h0m]), card_insert_of_notMem (by simp [h1m]),
    card_singleton]
  rw [sum_insert (by simp [h01, h0m]), sum_insert (by simp [h1m]), sum_singleton]
  simp only [κ, if_pos rfl, if_neg (Ne.symm h01), if_neg (Ne.symm h0m), if_neg (Ne.symm h1m),
    Fintype.card_fin, nsmul_eq_mul]
  push_cast
  rw [Nat.cast_sub (by omega)]
  push_cast
  ring

/-- The class recursion (n is a parameter). -/
def g (n : ℕ) : ℕ → Fin 4 → ℤ
  | 0, _ => 1
  | m + 1, c => (if ok c then g n m 0 else 0) +
      (g n m 0 + g n m 1 + g n m 2 + ((n : ℤ) - 2) * g n m 3) - g n m c

/-- The count before the first repeat. -/
def h (n : ℕ) : ℕ → ℤ
  | 0 => 1
  | m + 1 => g n m 0 + (n : ℤ) * h n m

lemma compress {n : ℕ} (hn : 2 ≤ n) (m : ℕ) :
    (∀ v r : Fin (n + 1), (G m v (some r) : ℤ) = g n m (κ (v - r))) ∧
      ∀ v : Fin (n + 1), (G m v none : ℤ) = h n m := by
  induction m with
  | zero => exact ⟨fun v r => by simp [G_zero, g], fun v => by simp [G_zero, h]⟩
  | succ m ih =>
    obtain ⟨ih1, ih2⟩ := ih
    have hsum : ∀ (r : Option (Fin (n + 1))) (v : Fin (n + 1)),
        (∑ a : Fin (n + 1), if a = v then (0 : ℤ) else (G m a r : ℤ)) =
          (∑ a : Fin (n + 1), (G m a r : ℤ)) - G m v r := by
      intro r v
      rw [← Finset.add_sum_erase univ _ (mem_univ v),
        ← Finset.add_sum_erase univ (fun a => (G m a r : ℤ)) (mem_univ v)]
      rw [if_pos rfl, zero_add, add_sub_cancel_left]
      refine sum_congr rfl (fun b hb => ?_)
      rw [if_neg (ne_of_mem_erase hb)]
    refine ⟨fun v r => ?_, fun v => ?_⟩
    · rw [G_succ]
      push_cast
      rw [hsum]
      simp only [Option.mem_def, Option.some.injEq, forall_eq', R_iff hn]
      rw [show (∑ a : Fin (n + 1), (G m a (some r) : ℤ)) = ∑ a : Fin (n + 1), g n m (κ (a - r)) from
        sum_congr rfl (fun a _ => ih1 a r), card_cls hn, ih1 v r, ih1 v v, sub_self]
      simp only [g]
      have hk0 : κ (0 : Fin (n + 1)) = 0 := by simp [κ]
      rw [hk0]
      split_ifs <;> ring
    · rw [G_succ]
      push_cast
      rw [hsum]
      simp only [Option.mem_def, reduceCtorEq, false_imp_iff, imp_true_iff, if_true]
      rw [show (∑ a : Fin (n + 1), (G m a none : ℤ)) = ∑ a : Fin (n + 1), h n m from
        sum_congr rfl (fun a _ => ih2 a), ih2 v, ih1 v v, sub_self]
      have hk0 : κ (0 : Fin (n + 1)) = 0 := by simp [κ]
      rw [hk0]
      simp only [h, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      ring

lemma g0_0 (n : ℕ) : g n 0 0 = 1 := rfl
lemma g0_1 (n : ℕ) : g n 0 1 = 1 := rfl
lemma g0_2 (n : ℕ) : g n 0 2 = 1 := rfl
lemma g0_3 (n : ℕ) : g n 0 3 = 1 := rfl
lemma g1_0 (n : ℕ) : g n 1 0 = (n : ℤ) := by
  rw [g, if_neg (show ¬ (ok 0 = true) by decide), g0_0, g0_1, g0_2, g0_3]
  ring
lemma g1_1 (n : ℕ) : g n 1 1 = 1 + (n : ℤ) := by
  rw [g, if_pos (show ok 1 = true from rfl), g0_0, g0_1, g0_2, g0_3]
  ring
lemma g1_2 (n : ℕ) : g n 1 2 = (n : ℤ) := by
  rw [g, if_neg (show ¬ (ok 2 = true) by decide), g0_0, g0_1, g0_2, g0_3]
  ring
lemma g1_3 (n : ℕ) : g n 1 3 = (n : ℤ) := by
  rw [g, if_neg (show ¬ (ok 3 = true) by decide), g0_0, g0_1, g0_2, g0_3]
  ring
lemma g2_0 (n : ℕ) : g n 2 0 = 1 + (n : ℤ) ^ 2 := by grind [g, g1_0, g1_1, g1_2, g1_3]
lemma g2_1 (n : ℕ) : g n 2 1 = (n : ℤ) + (n : ℤ) ^ 2 := by grind [g, g1_0, g1_1, g1_2, g1_3]
lemma g2_2 (n : ℕ) : g n 2 2 = 1 + (n : ℤ) ^ 2 := by
  rw [g, if_neg (show ¬ (ok 2 = true) by decide), g1_0, g1_1, g1_2, g1_3]
  ring
lemma g2_3 (n : ℕ) : g n 2 3 = 1 + (n : ℤ) ^ 2 := by grind [g, g1_0, g1_1, g1_2, g1_3]
lemma g3_0 (n : ℕ) : g n 3 0 = -1 + 2 * (n : ℤ) + (n : ℤ) ^ 3 := by
  rw [g, if_neg (show ¬ (ok 0 = true) by decide), g2_0, g2_1, g2_2, g2_3]
  ring
lemma g3_1 (n : ℕ) : g n 3 1 = 1 + (n : ℤ) + (n : ℤ) ^ 2 + (n : ℤ) ^ 3 := by
  rw [g, if_pos (show ok 1 = true from rfl), g2_0, g2_1, g2_2, g2_3]
  ring
lemma g3_2 (n : ℕ) : g n 3 2 = -1 + 2 * (n : ℤ) + (n : ℤ) ^ 3 := by
  rw [g, if_neg (show ¬ (ok 2 = true) by decide), g2_0, g2_1, g2_2, g2_3]
  ring
lemma g3_3 (n : ℕ) : g n 3 3 = -1 + 2 * (n : ℤ) + (n : ℤ) ^ 3 := by
  rw [g, if_neg (show ¬ (ok 3 = true) by decide), g2_0, g2_1, g2_2, g2_3]
  ring

lemma h0 (n : ℕ) : h n 0 = 1 := rfl
lemma h1 (n : ℕ) : h n 1 = 1 + (n : ℤ) := by simp [h, g0_0]
lemma h2 (n : ℕ) : h n 2 = 2 * (n : ℤ) + (n : ℤ) ^ 2 := by grind [h, g1_0, h1]
lemma h3 (n : ℕ) : h n 3 = 1 + 3 * (n : ℤ) ^ 2 + (n : ℤ) ^ 3 := by grind [h, g2_0, h2]

lemma a_one : a 1 = 10 := by tauto

/-- a(n) as a polynomial in n, for n >= 2. -/
lemma a_poly (n : ℕ) (hn : 2 ≤ n) : (a n : ℚ) = 1 + (n : ℚ) + 3 * (n : ℚ) ^ 2 + 4 * (n : ℚ) ^ 3 + (n : ℚ) ^ 4 := by
  have h1 : (a n : ℤ) = (n + 1) * h n 3 := by
    rw [a_eq]
    push_cast
    rw [sum_congr rfl (fun v _ => (compress hn 3).2 v), sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    simp
  rw [h3] at h1
  have h2 : (a n : ℤ) = 1 + (n : ℤ) + 3 * (n : ℤ) ^ 2 + 4 * (n : ℤ) ^ 3 + (n : ℤ) ^ 4 := by rw [h1]; ring
  exact_mod_cast h2

/-- The polynomial also gives a(1). -/
lemma a_poly1 (n : ℕ) (hn : 1 ≤ n) : (a n : ℚ) = 1 + (n : ℚ) + 3 * (n : ℚ) ^ 2 + 4 * (n : ℚ) ^ 3 + (n : ℚ) ^ 4 := by
  rcases Nat.lt_or_ge n 2 with h | h
  · obtain rfl : n = 1 := by omega
    rw [show ((a 1 : ℕ) : ℚ) = 10 by exact_mod_cast a_one]
    norm_num
  · exact a_poly n h

/-- Barker's g.f. -/
theorem gf :
    PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) * (1 - X) ^ 5 =
      X * (10 + 13 * X + 5 * X ^ 2 - 5 * X ^ 3 + X ^ 4) := by
  have v1 : (a 1 : ℚ) = 10 := by tauto
  have v2 : (a 2 : ℚ) = 63 := by tauto
  have v3 : (a 3 : ℚ) = 220 := by rw [a_poly 3 (by norm_num)]; norm_num
  have v4 : (a 4 : ℚ) = 565 := by rw [a_poly 4 (by norm_num)]; norm_num
  have v5 : (a 5 : ℚ) = 1206 := by rw [a_poly 5 (by norm_num)]; norm_num
  have v6 : (a 6 : ℚ) = 2275 := by rw [a_poly 6 (by norm_num)]; norm_num
  set A := PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) with hA
  have e1 : A * (1 - X) ^ 5 = A - C (5 : ℚ) * (A * X ^ 1) + C (10 : ℚ) * (A * X ^ 2) - C (10 : ℚ) * (A * X ^ 3) + C (5 : ℚ) * (A * X ^ 4) - A * X ^ 5 := by
    simp only [map_ofNat]
    ring
  have e2 : (X * (10 + 13 * X + 5 * X ^ 2 - 5 * X ^ 3 + X ^ 4) : ℚ⟦X⟧) = X ^ 1 * C (10 : ℚ) + X ^ 2 * C (13 : ℚ) + X ^ 3 * C (5 : ℚ) - X ^ 4 * C (5 : ℚ) + X ^ 5 := by grind [map_ofNat]
  rw [e1, e2]
  ext n
  simp only [map_sub, map_add, coeff_mul_C, coeff_mul_X_pow', coeff_X_pow, hA, coeff_mk,
    coeff_C_mul]
  rcases n with _ | _ | _ | _ | _ | _ | _ | m
  · simp
  · grind
  · grind
  · grind
  · grind
  · grind
  · grind
  · simp only [show ¬ (m + 7 = 0) by omega,
      show 1 ≤ m + 7 by omega,
      show m + 7 - 1 = m + 6 by omega,
      show ¬ (m + 6 = 0) by omega,
      show 2 ≤ m + 7 by omega,
      show m + 7 - 2 = m + 5 by omega,
      show ¬ (m + 5 = 0) by omega,
      show 3 ≤ m + 7 by omega,
      show m + 7 - 3 = m + 4 by omega,
      show ¬ (m + 4 = 0) by omega,
      show 4 ≤ m + 7 by omega,
      show m + 7 - 4 = m + 3 by omega,
      show ¬ (m + 3 = 0) by omega,
      show 5 ≤ m + 7 by omega,
      show m + 7 - 5 = m + 2 by omega,
      show ¬ (m + 2 = 0) by omega,
      show ¬ (m + 7 = 1) by omega,
      show ¬ (m + 7 = 2) by omega,
      show ¬ (m + 7 = 3) by omega,
      show ¬ (m + 7 = 4) by omega,
      show ¬ (m + 7 = 5) by omega, if_true, if_false]
    rw [a_poly (m + 7) (by omega), a_poly (m + 6) (by omega), a_poly (m + 5) (by omega), a_poly (m + 4) (by omega), a_poly (m + 3) (by omega), a_poly (m + 2) (by omega)]
    push_cast
    ring

/-- Barker's recurrence. -/
theorem recur : ∀ n : ℕ, 5 < n → (a n : ℤ) = 5 * a (n - 1) - 10 * a (n - 2) + 10 * a (n - 3) - 5 * a (n - 4) + a (n - 5) := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
  rw [show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega]
  have h : (a (m + 6) : ℚ) = 5 * a (m + 5) - 10 * a (m + 4) + 10 * a (m + 3) - 5 * a (m + 2) + a (m + 1) := by
    rw [a_poly1 (m + 6) (by omega), a_poly1 (m + 5) (by omega), a_poly1 (m + 4) (by omega), a_poly1 (m + 3) (by omega), a_poly1 (m + 2) (by omega), a_poly1 (m + 1) (by omega)]
    grind
  exact_mod_cast h

/-- Barker's conjectures. -/
theorem conjecture :
    PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) * (1 - X) ^ 5 =
      X * (10 + 13 * X + 5 * X ^ 2 - 5 * X ^ 3 + X ^ 4) ∧
    ∀ n : ℕ, 5 < n → (a n : ℤ) = 5 * a (n - 1) - 10 * a (n - 2) + 10 * a (n - 3) - 5 * a (n - 4) + a (n - 5) :=
  ⟨gf, recur⟩

end OMA.S_oeis_a268945

theorem OMA.solution : type_of% @OMA.S_oeis_a268945.main :=
  OMA.S_oeis_a268945.conjecture
