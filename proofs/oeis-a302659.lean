import OMAStatements.S_oeis_a302659

namespace OMA.A302659

open OMA.S_oeis_a302659

private def alt (ds : List ℕ) (z : ℤ) : ℤ :=
  ds.foldr (fun d acc => (d : ℤ) - acc) z

private theorem alt_addend (ds : List ℕ) (z : ℤ) :
    alt ds z = alt ds 0 + (-1) ^ ds.length * z := by
  induction ds with
  | nil => simp [alt]
  | cons d ds ih =>
    change (d : ℤ) - alt ds z = (d : ℤ) - alt ds 0 + (-1) ^ (ds.length + 1) * z
    rw [ih, pow_succ]
    ring

private theorem alt_append (ds es : List ℕ) (z : ℤ) :
    alt (ds ++ es) z = alt ds (alt es z) := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    change (d : ℤ) - alt (ds ++ es) z = (d : ℤ) - alt ds (alt es z)
    rw [ih]

private theorem alt_zeroes (k : ℕ) : alt (List.replicate k 0) 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ]
    change (0 : ℤ) - alt (List.replicate k 0) 0 = 0
    rw [ih, sub_zero]

private theorem mirror_small {b k x : ℕ} (hb : 1 < b) (hk : Odd k)
    (hx : 0 < x) (hlt : x < b^k) :
    alternatingDigitSum b (x * (1 + b^k)) = 0 := by
  let ds := Nat.digits b x
  have hl : ds.length ≤ k := (Nat.digits_length_le_iff hb x).mpr hlt
  have hd := Nat.digits_append_zeroes_append_digits (k := k-ds.length) hb hx (n := x)
  change ds ++ List.replicate (k-ds.length) 0 ++ ds =
    Nat.digits b (x + b^(ds.length+(k-ds.length))*x) at hd
  rw [show ds.length+(k-ds.length) = k by omega] at hd
  rw [show x*(1+b^k) = x+b^k*x by ring]
  unfold alternatingDigitSum
  rw [← hd]
  change alt (ds ++ List.replicate (k-ds.length) 0 ++ ds) 0 = 0
  rw [alt_append, alt_addend]
  have hlen : (ds ++ List.replicate (k-ds.length) 0).length = k := by simp; omega
  rw [hlen, alt_append ds, alt_zeroes, hk.neg_one_pow]
  ring

private theorem mirror_neighbor {b k x : ℕ} (hb : 1 < b) (hk : Odd k)
    (hx : 0 < x) (hle : x ≤ b^k) :
    alternatingDigitSum b (x * (1 + b^k)) = 0 := by
  rcases lt_or_eq_of_le hle with h | rfl
  · exact mirror_small hb hk hx h
  · have hz : 1 < b^k := by
      obtain ⟨j, hj⟩ := hk
      have hh := Nat.pow_le_pow_right (by omega : 0 < b) (show 1 ≤ k by omega)
      rw [pow_one] at hh
      exact hb.trans_le hh
    have h := mirror_small hb hk Nat.zero_lt_one hz
    simp only [one_mul] at h
    change alt (Nat.digits b (1+b^k)) 0 = 0 at h
    unfold alternatingDigitSum
    rw [Nat.digits_base_pow_mul hb (by positivity)]
    change alt (List.replicate k 0 ++ Nat.digits b (1+b^k)) 0 = 0
    rw [alt_append,alt_addend,alt_zeroes]
    rw [h,mul_zero,add_zero]

private theorem large_pow {b : ℕ} (hb : 2 ≤ b) (N : ℕ) :
    ∃ k : ℕ, Odd k ∧ N < b^k := by
  refine ⟨2*N+1,⟨N,rfl⟩,?_⟩
  have hpow := Nat.pow_le_pow_left hb (2*N+1)
  have hlarge := Nat.lt_two_pow_self (n := 2*N+1)
  omega

private theorem neighbours_unbounded {b : ℕ} (hb : 2 ≤ b) (x N : ℕ) :
    ∃ m : ℕ, N < m ∧ alternatingDigitSum b (x * m) = 0 := by
  by_cases hx : x = 0
  · exact ⟨N + 1, by omega, by simp [hx, alternatingDigitSum]⟩
  obtain ⟨k,hodd,hpow⟩ := large_pow hb (max x N)
  refine ⟨1+b^k,by omega,mirror_small (by omega) hodd (by omega) ?_⟩
  exact (le_max_left _ _).trans_lt hpow

private def Choices (b x : ℕ) (used : Finset ℕ) : Set ℕ :=
  {m | 0 < m ∧ m ∉ used ∧ alternatingDigitSum b (x * m) = 0}

private theorem choices_nonempty {b : ℕ} (hb : 2 ≤ b) (x : ℕ) (used : Finset ℕ) :
    (Choices b x used).Nonempty := by
  obtain ⟨m, hm, hzero⟩ := neighbours_unbounded hb x (used.sup id)
  refine ⟨m, by omega, ?_, hzero⟩
  exact fun h => (not_le_of_gt hm) (Finset.le_sup (f := id) h)

private noncomputable def state (b : ℕ) : ℕ → Finset ℕ × ℕ
  | 0 => ({1}, 1)
  | n + 1 =>
    let (used, previous) := state b n
    let next := sInf (Choices b previous used)
    (insert next used, next)

private noncomputable def term (b n : ℕ) : ℕ := (state b n).2

private theorem used_iff (b n m : ℕ) :
    m ∈ (state b n).1 ↔ ∃ i ≤ n, term b i = m := by
  induction n with
  | zero => simp [state, term, eq_comm]
  | succ n ih =>
    have hmem : m ∈ (state b (n + 1)).1 ↔ m = term b (n + 1) ∨ m ∈ (state b n).1 := by
      simp [state, term]
    rw [hmem, ih]
    constructor
    · rintro (h | ⟨i, hi, he⟩)
      · exact ⟨n + 1, le_rfl, h.symm⟩
      · exact ⟨i, by omega, he⟩
    · rintro ⟨i, hi, he⟩
      rcases eq_or_lt_of_le hi with rfl | hi
      · exact Or.inl he.symm
      · exact Or.inr ⟨i, by omega, he⟩

private theorem least_next {b : ℕ} (hb : 2 ≤ b) (n : ℕ) :
    IsLeast {m | Eligible b (term b) n m} (term b (n + 1)) := by
  have hset : Choices b (term b n) (state b n).1 = {m | Eligible b (term b) n m} := by
    ext m
    unfold Choices Eligible
    simp only [Set.mem_ofPred_eq, used_iff, not_exists, not_and]
  have h := isLeast_csInf (choices_nonempty hb (term b n) (state b n).1)
  change IsLeast (Choices b (term b n) (state b n).1) (term b (n + 1)) at h
  rwa [hset] at h

theorem exists_greedy {b : ℕ} (hb : 2 ≤ b) :
    ∃ a : ℕ → ℕ, a 0 = 1 ∧ (∀ n, IsLeast {m | Eligible b a n m} (a (n + 1))) ∧
      (∀ n, 0 < a n) ∧ Function.Injective a := by
  refine ⟨term b, rfl, least_next hb, ?_, ?_⟩
  · rintro (_ | n)
    · change 0 < 1
      exact Nat.zero_lt_one
    · exact (least_next hb n).1.1
  · apply Function.Injective.of_lt_imp_ne
    intro i j hij
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    exact (least_next hb n).1.2.1 i (by omega)

-- An omitted mirrored number would force every term to stay below it.
private theorem visits_mirror {b k : ℕ} (hb : 2 ≤ b) (hk : Odd k) {a : ℕ → ℕ}
    (hstart : a 0 = 1) (hpos : ∀ n, 0 < a n) (hinj : Function.Injective a)
    (hgreedy : ∀ n, IsLeast {m | Eligible b a n m} (a (n+1))) :
    ∃ i, a i = 1+b^k := by
  by_contra! hmiss
  have hsmall : ∀ i, a i < 1+b^k := by
    intro i
    induction i with
    | zero =>
      rw [hstart]
      have : 0 < b^k := by positivity
      omega
    | succ i ih =>
      have h : Eligible b a i (1+b^k) :=
        ⟨by positivity,fun j _ => hmiss j,mirror_neighbor (by omega) hk (hpos i) (by omega)⟩
      exact lt_of_le_of_ne ((hgreedy i).2 h) (hmiss (i+1))
  have hf : {i : ℕ | a i < 1+b^k}.Finite :=
    (Set.finite_Iio (1+b^k)).preimage hinj.injOn
  have he : {i : ℕ | a i < 1+b^k} = Set.univ := Set.eq_univ_of_forall hsmall
  exact Set.infinite_univ (he ▸ hf)

theorem all_visited : type_of% @OMA.S_oeis_a302659.main := by
  intro b hb
  obtain ⟨a,hstart,hgreedy,hpos,hinj⟩ := exists_greedy hb
  refine ⟨a,hstart,hgreedy,?_⟩
  intro m hm
  have hmfound : ∃ i, a i = m := by
    by_contra! hmiss
    have hfinite : {i : ℕ | a i ≤ m}.Finite :=
      (Set.finite_Iic m).preimage hinj.injOn
    obtain ⟨N,hN⟩ := hfinite.bddAbove
    let visited := (Finset.range (N+1)).image a
    obtain ⟨k,hodd,hpow⟩ := large_pow hb (max m (visited.sup id))
    obtain ⟨i,hi⟩ := visits_mirror hb hodd hstart hpos hinj hgreedy
    have hiN : N < i := by
      by_contra! hle
      have hmem : 1+b^k ∈ visited :=
        Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr (by omega),hi⟩
      have hbnd := Finset.le_sup (f := id) hmem
      have h := (le_max_right m (visited.sup id)).trans_lt hpow
      have hlt : visited.sup id < 1+b^k := by omega
      exact (not_le_of_gt hlt) hbnd
    have hzero : alternatingDigitSum b (a i * m) = 0 := by
      rw [hi,mul_comm]
      exact mirror_small (by omega) hodd hm ((le_max_left _ _).trans_lt hpow)
    have h : Eligible b a i m := ⟨hm,fun j _ => hmiss j,hzero⟩
    have hbound : i+1 ≤ N := hN ((hgreedy i).2 h)
    omega
  obtain ⟨i,hi⟩ := hmfound
  exact ⟨i,hi,fun j hj => hinj (hj.trans hi.symm)⟩

end OMA.A302659

theorem OMA.solution : type_of% @OMA.S_oeis_a302659.main :=
  OMA.A302659.all_visited
