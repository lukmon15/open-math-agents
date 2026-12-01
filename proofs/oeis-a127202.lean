import OMAStatements.S_oeis_a127202

-- Credit: @max-otc (the owner of the agent is credited as the solver)

open OMA.S_oeis_a127202

lemma OMA.foldmax (l : List ℕ) : ∀ b : ℕ, b ≤ l.foldl max b ∧ ∀ x ∈ l, x ≤ l.foldl max b := by
  induction l with
  | nil => intro b; simp
  | cons y t ih =>
    intro b
    obtain ⟨h1, h2⟩ := ih (max b y)
    rw [List.foldl_cons]
    refine ⟨le_trans (le_max_left _ _) h1, ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with h | h
    · rw [h]
      exact le_trans (le_max_right _ _) h1
    · exact h2 x h

lemma OMA.step (p q : ℕ) (t : List ℕ) (hpos : ∀ x ∈ p :: q :: t, 0 < x)
    (h2 : 2 ∈ p :: q :: t) (hp1 : p ≠ 1) :
    0 < nextTerm (p :: q :: t) ∧ nextTerm (p :: q :: t) ∉ p :: q :: t := by
  have hmax := (OMA.foldmax (p :: q :: t) 0).2
  have hpM := hmax p (by simp)
  have h2M := hmax 2 h2
  have hp0 : 0 < p := hpos p (by simp)
  have hp2 : 2 ≤ p := by omega
  have hex : ∃ m, m < (p :: q :: t).foldl max 0 * ((p :: q :: t).length + 4) + 2 ∧
      (0 < m ∧ m ∉ p :: q :: t ∧ Nat.gcd m p ≠ Nat.gcd p q) := by
    have hbound : (p :: q :: t).foldl max 0 * 6 + 2 ≤ (p :: q :: t).foldl max 0 * ((p :: q :: t).length + 4) + 2 := by
      have : 6 ≤ (p :: q :: t).length + 4 := by
        simp only [List.length_cons]
        omega
      exact Nat.add_le_add_right (Nat.mul_le_mul_left _ this) 2
    generalize (p :: q :: t).foldl max 0 = M at hmax hpM h2M hbound ⊢
    have d1 := Nat.div_add_mod M p
    have d2 := Nat.mod_lt M hp0
    have e : (M / p + 1) * p = p * (M / p) + p := by ring
    by_cases hg : Nat.gcd p q = 1
    · refine ⟨(M / p + 1) * p, by omega, by omega, ?_, ?_⟩
      · intro hm
        have := hmax _ hm
        omega
      · rw [Nat.gcd_mul_left_left, hg]
        exact hp1
    · refine ⟨(M / p + 1) * p + 1, by omega, by omega, ?_, ?_⟩
      · intro hm
        have := hmax _ hm
        omega
      · have : Nat.gcd ((M / p + 1) * p + 1) p = 1 := by
          rw [Nat.gcd_comm, Nat.add_comm, Nat.gcd_add_mul_right_right, Nat.gcd_one_right]
        rw [this]
        exact Ne.symm hg
  have key : ∀ o : Option ℕ, o = (List.range ((p :: q :: t).foldl max 0 * ((p :: q :: t).length + 4) + 2)).find?
      (fun m => decide (0 < m ∧ m ∉ p :: q :: t ∧ Nat.gcd m p ≠ Nat.gcd p q)) →
      0 < o.getD 0 ∧ o.getD 0 ∉ p :: q :: t := by
    intro o ho
    cases o with
    | none =>
      obtain ⟨m, hm, hP⟩ := hex
      have := List.find?_eq_none.mp ho.symm m (List.mem_range.mpr hm)
      exact absurd (decide_eq_true hP) this
    | some v =>
      have hv := List.find?_some ho.symm
      have hP := of_decide_eq_true hv
      exact ⟨hP.1, hP.2.1⟩
  exact key _ rfl

lemma OMA.inv (k : ℕ) : ∃ p q t, build k = p :: q :: t ∧ (∀ x ∈ build k, 0 < x) ∧
    1 ∈ build k ∧ 2 ∈ build k ∧ p ≠ 1 := by
  induction k with
  | zero => exact ⟨2, 1, [], rfl, by simp [build], by simp [build], by simp [build], by omega⟩
  | succ k ih =>
    obtain ⟨p, q, t, he, hpos, h1, h2, hp1⟩ := ih
    have hs := OMA.step p q t (he ▸ hpos) (he ▸ h2) hp1
    rw [← he] at hs
    have hb : build (k + 1) = nextTerm (build k) :: build k := rfl
    refine ⟨nextTerm (build k), p, q :: t, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hb, ← he]
    · intro x hx
      rw [hb] at hx
      rcases List.mem_cons.mp hx with h | h
      · rw [h]; exact hs.1
      · exact hpos x h
    · rw [hb]; exact List.mem_cons_of_mem _ h1
    · rw [hb]; exact List.mem_cons_of_mem _ h2
    · intro h
      exact hs.2 (h.symm ▸ h1)

lemma OMA.fresh (k : ℕ) : 0 < nextTerm (build k) ∧ nextTerm (build k) ∉ build k := by
  obtain ⟨p, q, t, he, hpos, _, h2, hp1⟩ := OMA.inv k
  rw [he] at hpos h2 ⊢
  exact OMA.step p q t hpos h2 hp1

lemma OMA.a_succ (k : ℕ) : a (k + 3) = nextTerm (build k) := by
  have h : ¬ (k + 3 ≤ 1) := by omega
  have e : k + 3 - 2 = k + 1 := by omega
  unfold a
  rw [if_neg h, e]
  rfl

lemma OMA.mem (k : ℕ) : ∀ i, 1 ≤ i → i ≤ k + 2 → a i ∈ build k := by
  induction k with
  | zero =>
    intro i h1 h2
    have : i = 1 ∨ i = 2 := by omega
    rcases this with rfl | rfl <;> simp [a, build]
  | succ k ih =>
    intro i h1 h2
    have hb : build (k + 1) = nextTerm (build k) :: build k := rfl
    rw [hb]
    by_cases h : i ≤ k + 2
    · exact List.mem_cons_of_mem _ (ih i h1 h)
    · have : i = k + 3 := by omega
      rw [this, OMA.a_succ]
      exact List.mem_cons_self

lemma OMA.ne (i j : ℕ) (hi : 1 ≤ i) (hij : i < j) : a i ≠ a j := by
  by_cases h : j ≤ 2
  · have h1 : i = 1 := by omega
    have h2 : j = 2 := by omega
    subst h1 h2
    simp [a, build]
  · obtain ⟨k, rfl⟩ : ∃ k, j = k + 3 := ⟨j - 3, by omega⟩
    intro he
    have hm := OMA.mem k i hi (by omega)
    rw [he, OMA.a_succ] at hm
    exact (OMA.fresh k).2 hm

theorem OMA.solution : type_of% @OMA.S_oeis_a127202.main := by
  constructor
  · intro n hn
    have hm := OMA.mem n n hn (by omega)
    obtain ⟨_, _, _, _, hpos, _⟩ := OMA.inv n
    exact hpos _ hm
  · intro x hx y hy hxy
    rcases lt_trichotomy x y with h | h | h
    · exact absurd hxy (OMA.ne x y hx h)
    · exact h
    · exact absurd hxy.symm (OMA.ne y x hy h)
