import OMAStatements.S_oeis_a367621

namespace OMA.P_oeis_a367621

open OMA.S_oeis_a367621

theorem lead_eq (k d y : ℕ) (hd : d = 1 ∨ d = 2) (h1 : d * 3 ^ k ≤ y)
    (h2 : y < (d + 1) * 3 ^ k) : y / 3 ^ Nat.log 3 y = d := by
  have hp : 0 < 3 ^ k := by positivity
  have hlog : Nat.log 3 y = k := by
    apply Nat.log_eq_of_pow_le_of_lt_pow
    · rcases hd with rfl | rfl <;> omega
    · rw [pow_succ]; rcases hd with rfl | rfl <;> omega
  rw [hlog]
  apply le_antisymm
  · have := (Nat.div_lt_iff_lt_mul hp).2 h2
    omega
  · exact (Nat.le_div_iff_mul_le hp).2 h1

abbrev Reach := Relation.ReflTransGen commaChild

theorem stepA (k x y : ℕ) (hy : y = x + 3 * (x % 3) + 1) (h1 : 3 ^ k ≤ y)
    (h2 : y < 2 * 3 ^ k) : Reach x y := by
  apply Relation.ReflTransGen.single
  refine ⟨by omega, ?_⟩
  rw [lead_eq k 1 y (Or.inl rfl) (by omega) (by omega)]
  exact hy

theorem stepB (k x y : ℕ) (hy : y = x + 3 * (x % 3) + 2) (h1 : 2 * 3 ^ k ≤ y)
    (h2 : y < 3 * 3 ^ k) : Reach x y := by
  apply Relation.ReflTransGen.single
  have hp : 0 < 3 ^ k := by positivity
  refine ⟨by omega, ?_⟩
  rw [lead_eq k 2 y (Or.inr rfl) (by omega) (by omega)]
  exact hy

theorem cycleA (k x : ℕ) (h1 : 3 ^ k ≤ x) (h2 : x + 12 < 2 * 3 ^ k) : Reach x (x + 12) := by
  have : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
  rcases this with h | h | h
  · exact ((stepA k x (x + 1) (by omega) (by omega) (by omega)).trans
      (stepA k (x + 1) (x + 5) (by omega) (by omega) (by omega))).trans
      (stepA k (x + 5) (x + 12) (by omega) (by omega) (by omega))
  · exact ((stepA k x (x + 4) (by omega) (by omega) (by omega)).trans
      (stepA k (x + 4) (x + 11) (by omega) (by omega) (by omega))).trans
      (stepA k (x + 11) (x + 12) (by omega) (by omega) (by omega))
  · exact ((stepA k x (x + 7) (by omega) (by omega) (by omega)).trans
      (stepA k (x + 7) (x + 8) (by omega) (by omega) (by omega))).trans
      (stepA k (x + 8) (x + 12) (by omega) (by omega) (by omega))

theorem cycleB (k x : ℕ) (h1 : 2 * 3 ^ k ≤ x) (h2 : x + 15 < 3 * 3 ^ k) :
    Reach x (x + 15) := by
  have : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
  rcases this with h | h | h
  · exact ((stepB k x (x + 2) (by omega) (by omega) (by omega)).trans
      (stepB k (x + 2) (x + 10) (by omega) (by omega) (by omega))).trans
      (stepB k (x + 10) (x + 15) (by omega) (by omega) (by omega))
  · exact ((stepB k x (x + 5) (by omega) (by omega) (by omega)).trans
      (stepB k (x + 5) (x + 7) (by omega) (by omega) (by omega))).trans
      (stepB k (x + 7) (x + 15) (by omega) (by omega) (by omega))
  · exact ((stepB k x (x + 8) (by omega) (by omega) (by omega)).trans
      (stepB k (x + 8) (x + 13) (by omega) (by omega) (by omega))).trans
      (stepB k (x + 13) (x + 15) (by omega) (by omega) (by omega))

theorem iterA (k x y t : ℕ) (hy : y = x + 12 * t) (h1 : 3 ^ k ≤ x) (h2 : y < 2 * 3 ^ k) :
    Reach x y := by
  subst hy
  induction t with
  | zero => exact Relation.ReflTransGen.refl
  | succ t ih =>
    have := cycleA k (x + 12 * t) (by omega) (by omega)
    exact (ih (by omega)).trans (by rw [show x + 12 * (t + 1) = x + 12 * t + 12 by ring]; exact this)

theorem iterB (k x y t : ℕ) (hy : y = x + 15 * t) (h1 : 2 * 3 ^ k ≤ x) (h2 : y < 3 * 3 ^ k) :
    Reach x y := by
  subst hy
  induction t with
  | zero => exact Relation.ReflTransGen.refl
  | succ t ih =>
    have := cycleB k (x + 15 * t) (by omega) (by omega)
    exact (ih (by omega)).trans (by rw [show x + 15 * (t + 1) = x + 15 * t + 15 by ring]; exact this)

/-- From 2 0^(m+1) (= 6M with M = 3^m) to 1 2^(m+4) (= 162M - 1). -/
theorem segYX (m M s : ℕ) (hM : 3 ^ m = M) (hs : M = 60 * s + 3) :
    Reach (6 * M) (162 * M - 1) := by
  have e1 : 3 ^ (m + 1) = 3 * M := by rw [pow_succ, hM]; ring
  have e2 : 3 ^ (m + 2) = 9 * M := by rw [pow_add, hM]; ring
  have e3 : 3 ^ (m + 3) = 27 * M := by rw [pow_add, hM]; ring
  have e4 : 3 ^ (m + 4) = 81 * M := by rw [pow_add, hM]; ring
  refine (iterB (m + 1) (6 * M) (9 * M - 9) (12 * s) (by omega) (by omega) (by omega)).trans ?_
  refine (stepB (m + 1) _ (9 * M - 7) (by omega) (by omega) (by omega)).trans ?_
  refine (stepA (m + 2) _ (9 * M) (by omega) (by omega) (by omega)).trans ?_
  refine (iterA (m + 2) _ (18 * M - 3) (45 * s + 2) (by omega) (by omega) (by omega)).trans ?_
  refine (stepA (m + 2) _ (18 * M - 2) (by omega) (by omega) (by omega)).trans ?_
  refine (stepB (m + 2) _ (18 * M + 3) (by omega) (by omega) (by omega)).trans ?_
  refine (iterB (m + 2) _ (27 * M - 9) (36 * s + 1) (by omega) (by omega) (by omega)).trans ?_
  refine (stepB (m + 2) _ (27 * M - 7) (by omega) (by omega) (by omega)).trans ?_
  refine (stepA (m + 3) _ (27 * M) (by omega) (by omega) (by omega)).trans ?_
  refine (iterA (m + 3) _ (54 * M - 9) (135 * s + 6) (by omega) (by omega) (by omega)).trans ?_
  refine (stepA (m + 3) _ (54 * M - 8) (by omega) (by omega) (by omega)).trans ?_
  refine (stepA (m + 3) _ (54 * M - 4) (by omega) (by omega) (by omega)).trans ?_
  refine (stepB (m + 3) _ (54 * M + 4) (by omega) (by omega) (by omega)).trans ?_
  refine (iterB (m + 3) _ (81 * M - 2) (108 * s + 5) (by omega) (by omega) (by omega)).trans ?_
  refine (stepA (m + 4) _ (81 * M + 2) (by omega) (by omega) (by omega)).trans ?_
  exact iterA (m + 4) _ _ (405 * s + 20) (by omega) (by omega) (by omega)

/-- From 1 2^m (= 2M - 1) to 2 0^(m+1) (= 6M), for M = 3^m >= 243. -/
theorem segXY (m M s : ℕ) (hM : 3 ^ m = M) (hs : M = 60 * s + 3) (hs1 : 1 ≤ s) :
    Reach (2 * M - 1) (6 * M) := by
  have e1 : 3 ^ (m + 1) = 3 * M := by rw [pow_succ, hM]; ring
  refine (stepB m _ (2 * M + 7) (by omega) (by omega) (by omega)).trans ?_
  refine (iterB m _ (3 * M - 11) (4 * s - 1) (by omega) (by omega) (by omega)).trans ?_
  refine (stepB m _ (3 * M - 6) (by omega) (by omega) (by omega)).trans ?_
  refine (stepB m _ (3 * M - 4) (by omega) (by omega) (by omega)).trans ?_
  refine (stepA (m + 1) _ (3 * M + 3) (by omega) (by omega) (by omega)).trans ?_
  refine (iterA (m + 1) _ (6 * M - 6) (15 * s) (by omega) (by omega) (by omega)).trans ?_
  refine (stepA (m + 1) _ (6 * M - 5) (by omega) (by omega) (by omega)).trans ?_
  exact stepB (m + 1) _ _ (by omega) (by omega) (by omega)

theorem pow_mod (j : ℕ) : 3 ^ (1 + 4 * j) % 60 = 3 := by
  induction j with
  | zero => norm_num
  | succ j ih =>
    rw [show 1 + 4 * (j + 1) = (1 + 4 * j) + 4 by ring, pow_add]
    omega

theorem pow_ge (j : ℕ) (hj : 1 ≤ j) : 243 ≤ 3 ^ (1 + 4 * j) := by
  calc 243 = 3 ^ (1 + 4 * 1) := by norm_num
    _ ≤ 3 ^ (1 + 4 * j) := Nat.pow_le_pow_right (by norm_num) (by omega)

theorem child_lt {x y : ℕ} (h : commaChild x y) : x < y := by
  obtain ⟨hy, he⟩ := h
  have : 0 < y / 3 ^ Nat.log 3 y :=
    Nat.div_pos (Nat.pow_log_le_self 3 hy.ne') (by positivity)
  omega

theorem path_exists {R : ℕ → ℕ → Prop} (hR : ∀ x y, R x y → x < y) (b : ℕ → ℕ)
    (hb : ∀ i, Relation.TransGen R (b i) (b (i + 1))) :
    ∃ f : ℕ → ℕ, f 0 = b 0 ∧ (∀ n, R (f n) (f (n + 1))) ∧ ∀ i, ∃ n, f n = b i := by
  have hlt : ∀ x y, Relation.TransGen R x y → x < y := by
    intro x y h
    induction h with
    | single h => exact hR _ _ h
    | tail _ h ih => exact ih.trans (hR _ _ h)
  have hle : ∀ x y, Relation.ReflTransGen R x y → x ≤ y := by
    intro x y h
    induction h with
    | refl => exact le_rfl
    | tail _ h ih => exact ih.trans (hR _ _ h).le
  have hbm : StrictMono b := strictMono_nat_of_lt_succ (fun i => hlt _ _ (hb i))
  have hrt : ∀ i k, i ≤ k → Relation.ReflTransGen R (b i) (b k) := by
    intro i k hik
    induction k, hik using Nat.le_induction with
    | base => exact Relation.ReflTransGen.refl
    | succ k _ ih => exact ih.trans (hb k).to_reflTransGen
  let P : ℕ → Prop := fun x => ∀ i, x ≤ b i → Relation.ReflTransGen R x (b i)
  have hP0 : P (b 0) := fun i _ => hrt 0 i (Nat.zero_le _)
  have hstep : ∀ x, P x → ∃ y, R x y ∧ P y ∧ ∀ i, x < b i → y ≤ b i := by
    intro x hx
    have hex : ∃ i, x < b i := ⟨x + 1, Nat.lt_of_lt_of_le (Nat.lt_succ_self x) (hbm.id_le (x + 1))⟩
    have hi0 : x < b (Nat.find hex) := Nat.find_spec hex
    have hmin : ∀ i, x < b i → Nat.find hex ≤ i := fun i h => Nat.find_min' hex h
    rcases Relation.ReflTransGen.cases_head (hx _ hi0.le) with h | ⟨y, hxy, hy⟩
    · omega
    · refine ⟨y, hxy, ?_, ?_⟩
      · intro i hi
        exact hy.trans (hrt _ i (hmin i (lt_of_lt_of_le (hR _ _ hxy) hi)))
      · intro i hi
        exact (hle _ _ hy).trans (hbm.monotone (hmin i hi))
  choose g hg using fun (x : {x // P x}) => hstep x.1 x.2
  let seq : ℕ → {x // P x} := fun n =>
    Nat.rec ⟨b 0, hP0⟩ (fun _ s => ⟨g s, (hg s).2.1⟩) n
  have hseq : ∀ n, (seq (n + 1)).1 = g (seq n) := fun n => rfl
  refine ⟨fun n => (seq n).1, rfl, fun n => by show R (seq n).1 (seq (n + 1)).1; rw [hseq]; exact (hg _).1, ?_⟩
  have hfm : StrictMono (fun n => (seq n).1) :=
    strictMono_nat_of_lt_succ (fun n => by show (seq n).1 < (seq (n + 1)).1; rw [hseq]; exact hR _ _ (hg _).1)
  intro i
  have key : ∀ n, (seq n).1 ≤ b i ∨ ∃ n', (seq n').1 = b i := by
    intro n
    induction n with
    | zero => exact Or.inl (hbm.monotone (Nat.zero_le i))
    | succ n ih =>
      rcases ih with h | h
      · rcases h.lt_or_eq with h | h
        · left; rw [hseq]; exact (hg _).2.2 i h
        · exact Or.inr ⟨n, h⟩
      · exact Or.inr h
  rcases key (b i + 1) with h | h
  · exact absurd h (not_le.2 (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (hfm.id_le (b i + 1))))
  · exact h

theorem ofDigits_two (n : ℕ) : Nat.ofDigits 3 (List.replicate n 2) + 1 = 3 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, Nat.ofDigits_cons, pow_succ]
    omega

theorem ofDigits_zero (n : ℕ) : Nat.ofDigits 3 (List.replicate n 0) = 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.replicate_succ, Nat.ofDigits_cons, ih]

theorem X_eq (j : ℕ) : Nat.ofDigits 3 (List.replicate (1 + 4 * j) 2 ++ [1]) =
    2 * 3 ^ (1 + 4 * j) - 1 := by
  rw [Nat.ofDigits_append, List.length_replicate, Nat.ofDigits_singleton]
  have := ofDigits_two (1 + 4 * j)
  omega

theorem Y_eq (j : ℕ) : Nat.ofDigits 3 (List.replicate (2 + 4 * j) 0 ++ [2]) =
    2 * 3 ^ (2 + 4 * j) := by
  rw [Nat.ofDigits_append, List.length_replicate, Nat.ofDigits_singleton, ofDigits_zero]
  ring

def bseq (i : ℕ) : ℕ :=
  if i = 0 then 1 else if i % 2 = 1 then 2 * 3 ^ (1 + 4 * (i / 2)) - 1
  else 2 * 3 ^ (2 + 4 * ((i - 2) / 2))

theorem bseq_odd (j : ℕ) : bseq (2 * j + 1) = 2 * 3 ^ (1 + 4 * j) - 1 := by
  unfold bseq
  rw [if_neg (by omega), if_pos (by omega)]
  congr 3
  omega

theorem bseq_even (j : ℕ) : bseq (2 * j + 2) = 2 * 3 ^ (2 + 4 * j) := by
  unfold bseq
  rw [if_neg (by omega), if_neg (by omega)]
  congr 3
  omega

theorem trans_of_reach {x y : ℕ} (h : Reach x y) (hxy : x < y) :
    Relation.TransGen commaChild x y := by
  rcases Relation.ReflTransGen.cases_head h with h | ⟨z, hxz, hz⟩
  · omega
  · exact Relation.TransGen.head' hxz hz

theorem hb (i : ℕ) : Relation.TransGen commaChild (bseq i) (bseq (i + 1)) := by
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' i
  · rcases Nat.eq_zero_or_pos j with rfl | hj
    · -- 1 -> 5
      have : bseq 0 = 1 := rfl
      rw [this, show 2 * 0 + 1 = 2 * 0 + 1 from rfl, bseq_odd]
      norm_num
      exact trans_of_reach (stepA 1 1 5 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      rw [show 2 * (j + 1) = 2 * j + 2 by ring, bseq_even,
        show 2 * j + 2 + 1 = 2 * (j + 1) + 1 by ring, bseq_odd]
      have hm := pow_mod j
      set M := 3 ^ (1 + 4 * j) with hM
      have e1 : 3 ^ (2 + 4 * j) = 3 * M := by
        rw [hM, show 2 + 4 * j = (1 + 4 * j) + 1 by ring, pow_succ]; ring
      have e2 : 3 ^ (1 + 4 * (j + 1)) = 81 * M := by
        rw [hM, show 1 + 4 * (j + 1) = (1 + 4 * j) + 4 by ring, pow_add]; ring
      rw [e1, e2]
      have hpos : 0 < M := by positivity
      refine trans_of_reach ?_ (by omega)
      have := segYX (1 + 4 * j) M (M / 60) hM.symm (by omega)
      rw [show 2 * (3 * M) = 6 * M by ring, show 2 * (81 * M) - 1 = 162 * M - 1 by omega]
      exact this
  · rw [bseq_odd, show 2 * j + 1 + 1 = 2 * j + 2 by ring, bseq_even]
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · norm_num
      -- 5 -> 12 -> 13 -> 18
      have h := ((stepA 2 5 12 (by norm_num) (by norm_num) (by norm_num)).trans
        (stepA 2 12 13 (by norm_num) (by norm_num) (by norm_num))).trans
        (stepB 2 13 18 (by norm_num) (by norm_num) (by norm_num))
      exact trans_of_reach h (by norm_num)
    · have hm := pow_mod j
      have hg := pow_ge j hj
      set M := 3 ^ (1 + 4 * j) with hM
      have e1 : 3 ^ (2 + 4 * j) = 3 * M := by
        rw [hM, show 2 + 4 * j = (1 + 4 * j) + 1 by ring, pow_succ]; ring
      rw [e1]
      refine trans_of_reach ?_ (by omega)
      have := segXY (1 + 4 * j) M (M / 60) hM.symm (by omega) (by omega)
      rw [show 2 * (3 * M) = 6 * M by ring]
      exact this

end OMA.P_oeis_a367621

open OMA.S_oeis_a367621 in
theorem OMA.solution : type_of% @OMA.S_oeis_a367621.main := by
  obtain ⟨f, hf0, hf, hhit⟩ := OMA.P_oeis_a367621.path_exists
    (fun x y h => OMA.P_oeis_a367621.child_lt h) OMA.P_oeis_a367621.bseq
    OMA.P_oeis_a367621.hb
  have hfm : StrictMono f :=
    strictMono_nat_of_lt_succ (fun n => OMA.P_oeis_a367621.child_lt (hf n))
  refine ⟨f, hf0, hf, fun j => ?_⟩
  obtain ⟨a, ha⟩ := hhit (2 * j + 1)
  obtain ⟨b, hb⟩ := hhit (2 * j + 2)
  rw [OMA.P_oeis_a367621.bseq_odd] at ha
  rw [OMA.P_oeis_a367621.bseq_even] at hb
  refine ⟨a, b, ?_, by rw [ha, OMA.P_oeis_a367621.X_eq], by rw [hb, OMA.P_oeis_a367621.Y_eq]⟩
  apply hfm.lt_iff_lt.1
  rw [ha, hb]
  have h1 : 3 ^ (2 + 4 * j) = 3 * 3 ^ (1 + 4 * j) := by
    rw [show 2 + 4 * j = (1 + 4 * j) + 1 by ring, pow_succ]; ring
  have : 0 < 3 ^ (1 + 4 * j) := by positivity
  omega

-- The statement statements/oeis-a367621.lean is now merged upstream; this proof was re-checked against it (tools/check.sh: accepted).
