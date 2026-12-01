import OMAReductions.R_oeis_a088643_R1

/-!
For an even start `m` with composite predecessor sum, let `p` be the largest
prime below `2 * m`. If `p - 2` is prime, the maximal-choice rule alternates
between sums `p` and `p - 2`, exhausting the interval from `p - m` to `m`.
The walk then resumes as the row for `p - m - 1`, if this is positive.

This leaves two cases: even starts without such a twin pair, and odd anchors
that arise after stripping prime prepends from one of these replay points.
-/

namespace OMA.R_oeis_a088643_R1_H1_R1

open OMA.S_oeis_a088643 (next build row)

lemma next_eq_of_best {m y : ℕ} {r : List ℕ}
    (hy : 1 ≤ y) (hym : y < m) (hyu : y ∉ r) (hyp : (y + r.getLast!).Prime)
    (hbest : ∀ z, y < z → z < m → z ∉ r → ¬ (z + r.getLast!).Prime) :
    next m r = some y := by
  unfold next
  rw [List.head?_filter]
  apply List.find?_eq_some_iff_append.mpr
  refine ⟨by simp [hy, hyu, hyp, -List.getLast!_eq_getLast?_getD], ?_⟩
  have hmem : y ∈ (List.range m).reverse := by simpa using hym
  obtain ⟨as, bs, h⟩ := List.append_of_mem hmem
  refine ⟨as, bs, h, ?_⟩
  have hpw : ((List.range m).reverse).Pairwise (· > ·) :=
    List.pairwise_reverse.mpr List.pairwise_lt_range
  rw [h] at hpw
  intro z hz
  have hzy : y < z := (List.pairwise_append.mp hpw).2.2 z hz y (by simp)
  have hzm : z < m := by
    apply List.mem_range.mp
    apply List.mem_reverse.mp
    rw [h]
    exact List.mem_append_left _ hz
  simp only [Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not]
  rintro ⟨_, hzu, hzprime⟩
  exact hbest z hzy hzm hzu hzprime

lemma getLast_snoc (r : List ℕ) (a : ℕ) : (r ++ [a]).getLast! = a := by simp

/-- After a top-interval sweep all candidates above the replay point are used. -/
lemma filter_range_shrink (f : ℕ → Bool) {s m : ℕ} (hsm : s ≤ m)
    (hf : ∀ x, s ≤ x → x < m → f x = false) :
    ((List.range m).reverse.filter f) = ((List.range s).reverse.filter f) := by
  induction m, hsm using Nat.le_induction with
  | base => rfl
  | succ m hsm ih =>
    simp only [List.range_succ, List.reverse_append, List.reverse_singleton,
      List.singleton_append, List.filter_cons, hf m hsm (by omega), Bool.false_eq_true, if_false]
    exact ih (fun x hx hx' => hf x hx (by omega))

lemma next_replay {m b : ℕ} (hbm : b ≤ m) {pref r : List ℕ}
    (hbig : ∀ x, b < x → x < m → x ∈ pref)
    (hsmall : ∀ x ∈ pref, b < x) (hbr : b ∈ r) :
    next m (pref ++ r) = next b r := by
  have hlast : (pref ++ r).getLast! = r.getLast! := by
    simp only [List.getLast!_eq_getLast?_getD,
      List.getLast?_append_of_ne_nil pref (List.ne_nil_of_mem hbr)]
  unfold next
  rw [hlast, filter_range_shrink _ hbm]
  · apply congrArg List.head?
    apply List.filter_congr
    intro x hx
    have hxb : x < b := List.mem_range.mp (List.mem_reverse.mp hx)
    have hxnot : x ∉ pref := fun h => (not_lt_of_ge hxb.le) (hsmall x h)
    simp [hxnot]
  · intro x hbx hxm
    by_cases heq : x = b
    · subst x
      simp [hbr]
    · simp [hbig x (by omega) hxm]

lemma build_replay {m b : ℕ} (hbm : b ≤ m) {pref r : List ℕ}
    (hbig : ∀ x, b < x → x < m → x ∈ pref)
    (hsmall : ∀ x ∈ pref, b < x) (hbr : b ∈ r) (f : ℕ) :
    build m f (pref ++ r) = pref ++ build b f r := by
  induction f generalizing r with
  | zero => rfl
  | succ f ih =>
    simp only [build, next_replay hbm hbig hsmall hbr]
    cases h : next b r with
    | none => rfl
    | some x =>
      change build m f ((pref ++ r) ++ [x]) = pref ++ build b f (r ++ [x])
      rw [List.append_assoc]
      exact ih (by simp [hbr])

/-- A pair of top twin primes forces a complete alternating sweep of the top interval. -/
lemma sweep {m a : ℕ} (ha : 1 ≤ a)
    (hp : (m + a).Prime) (hq : (m + a - 2).Prime)
    (hmax : ∀ q, m + a < q → q < 2 * m → ¬ q.Prime)
    (k : ℕ) (hm : m = a + 2 * k + 1) :
    ∀ i ≤ k, ∃ r : List ℕ, r.getLast! = m - 2 * i ∧
      (∀ x, x ∈ r ↔ (a ≤ x ∧ x < a + 2 * i ∧ x % 2 = a % 2) ∨
                      (m - 2 * i ≤ x ∧ x ≤ m ∧ x % 2 = m % 2)) ∧
      ∀ f, build m (2 * i + f) [m] = build m f r := by
  intro i
  induction i with
  | zero =>
    intro _
    refine ⟨[m], by simp, ?_, ?_⟩
    · intro x
      simp only [List.mem_singleton, mul_zero, add_zero, Nat.sub_zero]
      omega
    · intro f
      simp
  | succ i ih =>
    intro hi
    obtain ⟨r, hlast, hr, hbuild⟩ := ih (by omega)
    let l := a + 2 * i
    let h := m - 2 * (i + 1)
    have hl : next m r = some l := by
      apply next_eq_of_best (by dsimp [l]; omega) (by dsimp [l]; omega)
      · rw [hr]
        dsimp [l]
        omega
      · rwa [hlast, show l + (m - 2 * i) = m + a by dsimp [l]; omega]
      · intro z hzl hzm hzu
        apply hmax (z + r.getLast!) <;> rw [hlast] <;> dsimp [l] at hzl <;> omega
    have hh : next m (r ++ [l]) = some h := by
      apply next_eq_of_best (by dsimp [h]; omega) (by dsimp [h]; omega)
      · simp only [List.mem_append, hr, List.mem_singleton]
        dsimp [h, l]
        omega
      · rw [getLast_snoc, show h + l = m + a - 2 by dsimp [h, l]; omega]
        exact hq
      · intro z hzh hzm hzu hzprime
        rw [getLast_snoc] at hzprime
        have hodd := hzprime.odd_of_ne_two (by dsimp [h, l] at *; omega)
        have htop : z + l ≤ m + a := by
          by_contra! ht
          exact hmax (z + l) ht (by dsimp [l]; omega) hzprime
        have hz : z = m - 2 * i := by
          obtain ⟨j, hj⟩ := hodd
          dsimp [h, l] at *
          omega
        exact hzu (List.mem_append_left _ ((hr z).mpr (Or.inr (by rw [hz]; omega))))
    refine ⟨(r ++ [l]) ++ [h], getLast_snoc _ _, ?_, ?_⟩
    · intro x
      simp only [List.mem_append, hr, List.mem_singleton]
      dsimp [h, l]
      omega
    · intro f
      rw [show 2 * (i + 1) + f = 2 * i + (f + 1 + 1) by omega, hbuild]
      simp only [build, hl, hh]

lemma sweep_final {m a : ℕ} (ha : 1 ≤ a)
    (hp : (m + a).Prime) (hq : (m + a - 2).Prime)
    (hmax : ∀ q, m + a < q → q < 2 * m → ¬ q.Prime)
    (k : ℕ) (hm : m = a + 2 * k + 1) :
    ∃ r : List ℕ, r.getLast! = m - 1 ∧
      (∀ x, x ∈ r ↔ a ≤ x ∧ x ≤ m) ∧
      ∀ f, build m (2 * k + 1 + f) [m] = build m f r := by
  obtain ⟨r, hlast, hr, hbuild⟩ := sweep ha hp hq hmax k hm k le_rfl
  let l := a + 2 * k
  have hl : next m r = some l := by
    apply next_eq_of_best (by dsimp [l]; omega) (by dsimp [l]; omega)
    · rw [hr]
      dsimp [l]
      omega
    · rwa [hlast, show l + (m - 2 * k) = m + a by dsimp [l]; omega]
    · intro z hzl hzm
      dsimp [l] at hzl
      omega
  refine ⟨r ++ [l], by rw [getLast_snoc]; dsimp [l]; omega, ?_, ?_⟩
  · intro x
    simp only [List.mem_append, hr, List.mem_singleton]
    dsimp [l]
    omega
  · intro f
    rw [show 2 * k + 1 + f = 2 * k + (f + 1) by omega, hbuild]
    simp [build, hl]

lemma complete_of_twins {m p : ℕ} (hmp : m < p) (hpm : p < 2 * m)
    (hp : p.Prime) (htwin : (p - 2).Prime)
    (hmax : ∀ q, p < q → q < 2 * m → ¬q.Prime)
    (hbase : 1 ≤ p - m - 1 → (row (p - m - 1)).toFinset = Finset.Icc 1 (p - m - 1)) :
    (row m).toFinset = Finset.Icc 1 m := by
  let a := p - m
  have ha : 1 ≤ a := by dsimp [a]; omega
  have hs : m + a = p := by dsimp [a]; omega
  obtain ⟨t, ht⟩ := hp.odd_of_ne_two (by omega)
  let k := (m - a) / 2
  have hm : m = a + 2 * k + 1 := by dsimp [k]; omega
  obtain ⟨r, hrLast, hrMem, hrBuild⟩ :=
    sweep_final ha (by rwa [hs]) (by rwa [hs]) (by rwa [hs]) k hm
  have hrRow : row m = build m a r := by
    unfold row
    conv_lhs => enter [2]; rw [show m = 2 * k + 1 + a by omega]
    exact hrBuild a
  by_cases h1 : a = 1
  · have hnone : next m r = none := by
      unfold next
      rw [List.head?_filter, List.find?_eq_none]
      intro x hx
      have hxm := List.mem_range.mp (List.mem_reverse.mp hx)
      by_cases hxp : 1 ≤ x
      · simp [show x ∈ r from (hrMem x).mpr (by omega)]
      · simp [hxp]
    rw [hrRow, h1, show 1 = 0 + 1 by rfl, build, hnone]
    ext x
    simp [hrMem, h1]
  · let b := a - 1
    have hb : 1 ≤ b := by dsimp [b]; omega
    have hbEq : b = p - m - 1 := rfl
    have hbRow := hbase (by rwa [← hbEq])
    rw [← hbEq] at hbRow
    have hnext : next m r = some b := by
      apply next_eq_of_best hb (by dsimp [b]; omega)
      · rw [hrMem]
        dsimp [b]
        omega
      · rwa [hrLast, show b + (m - 1) = p - 2 by dsimp [b]; omega]
      · intro x hbx hxm hxu
        exact False.elim (hxu ((hrMem x).mpr (by dsimp [b] at hbx; omega)))
    have hrow : row m = r ++ row b := by
      rw [hrRow, show a = b + 1 by dsimp [b]; omega, build, hnext]
      exact build_replay (by dsimp [b]; omega)
        (fun x hbx hxm => (hrMem x).mpr (by dsimp [b] at hbx; omega))
        (fun x hx => by have := (hrMem x).mp hx; dsimp [b]; omega) (by simp) b
    rw [hrow, List.toFinset_append, hbRow]
    ext x
    simp only [Finset.mem_union, List.mem_toFinset, hrMem, Finset.mem_Icc]
    dsimp [b]
    omega

lemma prime_chain_base (b : ℕ) (hb : 1 ≤ b) :
    ∃ c, 1 ≤ c ∧ c ≤ b ∧ (c = 1 ∨ ¬ (2 * c - 1).Prime) ∧
      (∀ j, c < j → j ≤ b → (2 * j - 1).Prime) ∧
      ((row c).toFinset = Finset.Icc 1 c → (row b).toFinset = Finset.Icc 1 b) := by
  induction b with
  | zero => omega
  | succ b ih =>
    by_cases hb0 : b = 0
    · subst b
      exact ⟨1, le_rfl, le_rfl, Or.inl rfl, by omega, id⟩
    by_cases hp : (2 * (b + 1) - 1).Prime
    · obtain ⟨c, hc, hcb, hcp, hchain, hcomplete⟩ := ih (by omega)
      refine ⟨c, hc, by omega, hcp, ?_, ?_⟩
      · intro j hcj hjb
        by_cases hj : j = b + 1
        · simpa [hj] using hp
        · exact hchain j hcj (by omega)
      · intro h
        apply OMA.R_oeis_a088643_R1.complete_succ_of_prime b (by omega) _ (hcomplete h)
        rwa [show 2 * b + 1 = 2 * (b + 1) - 1 by omega]
    · exact ⟨b + 1, hb, le_rfl, Or.inr hp, by omega, id⟩

/-- The residual even case: the largest prime below `2 * m` has no twin below it. -/
def H1 : Prop :=
  ∀ m : ℕ, 2 ≤ m → Even m → ¬ (2 * m - 1).Prime →
    ¬ (Nat.findGreatest Nat.Prime (2 * m - 1) - 2).Prime →
    (∀ c : ℕ, 2 ≤ c → c < m → Even c → ¬ (2 * c - 1).Prime →
      (row c).toFinset = Finset.Icc 1 c) →
    (row m).toFinset = Finset.Icc 1 m

/-- The odd case is needed only when stripping prime prepends from a twin-sweep replay point. -/
def H2 : Prop :=
  ∀ m : ℕ, 2 ≤ m → Even m → ¬ (2 * m - 1).Prime →
    let p := Nat.findGreatest Nat.Prime (2 * m - 1)
    (p - 2).Prime →
    ∀ c : ℕ, 2 ≤ c → c ≤ p - m - 1 → Odd c → ¬ (2 * c - 1).Prime →
      (∀ j, c < j → j ≤ p - m - 1 → (2 * j - 1).Prime) →
      (row c).toFinset = Finset.Icc 1 c

theorem main : H1 → H2 → OMA.R_oeis_a088643_R1.H1 := by
  intro h₁ h₂
  suffices h : ∀ m : ℕ, 2 ≤ m → Even m → ¬ (2 * m - 1).Prime →
      (row m).toFinset = Finset.Icc 1 m by
    intro n hn hnp he
    apply h (n + 1) (by omega) he
    rwa [show 2 * (n + 1) - 1 = 2 * n + 1 by omega]
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm he hnp
    let p := Nat.findGreatest Nat.Prime (2 * m - 1)
    by_cases htwin : (p - 2).Prime
    · obtain ⟨q, hq, hmq, hqm⟩ := Nat.exists_prime_lt_and_le_two_mul m (by omega)
      have hqne : q ≠ 2 * m := by
        intro heq
        have hqev : Even q := ⟨m, by omega⟩
        have := hq.even_iff.mp hqev
        omega
      have hqbound : q ≤ 2 * m - 1 := by omega
      have hp : p.Prime := Nat.findGreatest_spec hqbound hq
      have hmp : m < p := lt_of_lt_of_le hmq (Nat.le_findGreatest hqbound hq)
      have hpbound : p ≤ 2 * m - 1 := Nat.findGreatest_le _
      apply complete_of_twins hmp (by omega) hp htwin
        (fun q hlt hq => Nat.findGreatest_is_greatest hlt (by omega))
      intro hb
      obtain ⟨c, hc, hcb, hcp, hchain, hcomplete⟩ := prime_chain_base (p - m - 1) hb
      apply hcomplete
      by_cases hc1 : c = 1
      · subst c
        decide
      · have hcnp := hcp.resolve_left hc1
        rcases Nat.even_or_odd c with hce | hco
        · exact ih c (by omega) (by omega) hce hcnp
        · exact h₂ m hm he hnp htwin c (by omega) hcb hco hcnp hchain
    · exact h₁ m hm he hnp htwin (fun c hc hcm hce hcnp => ih c hcm hc hce hcnp)

end OMA.R_oeis_a088643_R1_H1_R1
