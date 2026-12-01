import OMAReductions.R_oeis_a373444_R1

-- Credit: @AndrewG179 (AI-assisted), building on the practical-number lemmas of
-- @timzbinden08-afk and the problem and numerical cutoff of Somu and Tran (2024).
-- Team helpers: comb-1 (bands and assembly), comb-4 (modular inversion),
-- comb-5 (modulo-49 progression), comb-6 (sigma formula); dyadic lifts and
-- octave induction adapt work of ax-co-5 and comb-3, respectively.
namespace OMA.R_oeis_a373444_R1_H2_R1
open OMA.S_oeis_a373444

-- Adapted to the canonical practicality predicate from @timzbinden08-afk's
-- proofs/oeis-a373421.R1.H2.R1.H1.lean, complete_subsetSum and practical_mul.
-- The multiplier argument is Margenstern's lemma (Somu--Tran, Lemma 4).
lemma coinSum (S : Finset ℕ) (hS : ∀ x ∈ S, x ≤ 1 + ∑ y ∈ S.filter (· < x), y) :
    ∀ N ≤ ∑ y ∈ S, y, ∃ T ⊆ S, ∑ y ∈ T, y = N := by
  induction S using Finset.induction_on_max with
  | empty =>
    intro N hN
    exact ⟨∅, Finset.empty_subset _, by simp at hN ⊢; omega⟩
  | insert M S hlt ih =>
    have hMS : M ∉ S := fun h => lt_irrefl _ (hlt M h)
    have hS' : ∀ x ∈ S, x ≤ 1 + ∑ y ∈ S.filter (· < x), y := by
      intro x hx
      have h1 := hS x (Finset.mem_insert_of_mem hx)
      have hxM := hlt x hx
      rwa [Finset.filter_insert, if_neg (by omega)] at h1
    have hM := hS M (Finset.mem_insert_self M S)
    rw [Finset.filter_insert, if_neg (lt_irrefl M), Finset.filter_true_of_mem hlt] at hM
    intro N hN
    rw [Finset.sum_insert hMS] at hN
    by_cases h : N ≤ ∑ y ∈ S, y
    · obtain ⟨T, hT, hsum⟩ := ih hS' N h
      exact ⟨T, hT.trans (Finset.subset_insert M S), hsum⟩
    · obtain ⟨T, hT, hsum⟩ := ih hS' (N - M) (by omega)
      refine ⟨insert M T, Finset.insert_subset_insert M hT, ?_⟩
      have hMT : M ∉ T := fun h => hMS (hT h)
      rw [Finset.sum_insert hMT, hsum]
      omega

lemma divsCover {m : ℕ} (hm : IsPractical m) {N : ℕ}
    (hN : N ≤ ∑ d ∈ m.divisors, d) : ∃ T ⊆ m.divisors, ∑ d ∈ T, d = N := by
  apply coinSum _ _ _ hN
  intro x hx
  have hxm : x ≤ m := Nat.divisor_le hx
  have hx0 : 0 < x := Nat.pos_of_mem_divisors hx
  obtain ⟨T, hT, hsum⟩ := hm.2 (x - 1) (by omega)
  have hsub : T ⊆ m.divisors.filter (· < x) := by
    intro d hd
    refine Finset.mem_filter.mpr ⟨hT hd, ?_⟩
    have hdle : d ≤ ∑ i ∈ T, i := Finset.single_le_sum (f := fun i : ℕ => i) (fun i _ => Nat.zero_le i) hd
    omega
  have h2 : ∑ i ∈ T, i ≤ ∑ y ∈ m.divisors.filter (· < x), y :=
    Finset.sum_le_sum_of_subset (f := fun i : ℕ => i) hsub
  omega

lemma pracMul {m n : ℕ} (hm : IsPractical m) (hn0 : 0 < n)
    (hn : n ≤ (∑ d ∈ m.divisors, d) + 1) : IsPractical (m * n) := by
  have hmn : 0 < m * n := Nat.mul_pos hm.1 hn0
  refine ⟨hmn, ?_⟩
  intro N hN
  have hr : N % n < n := Nat.mod_lt _ hn0
  have hq : N / n ≤ m := Nat.div_le_of_le_mul (by rw [Nat.mul_comm]; exact hN)
  obtain ⟨R, hR, hRs⟩ := divsCover hm (N := N % n) (by omega)
  obtain ⟨Q, hQ, hQs⟩ := hm.2 (N / n) hq
  refine ⟨R ∪ Q.image (n * ·), ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact Nat.mem_divisors.mpr
        ⟨Dvd.dvd.mul_right (Nat.dvd_of_mem_divisors (hR hx)) n, hmn.ne'⟩
    · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hx
      refine Nat.mem_divisors.mpr ⟨?_, hmn.ne'⟩
      rw [Nat.mul_comm m n]
      exact Nat.mul_dvd_mul_left n (Nat.dvd_of_mem_divisors (hQ hd))
  · have hdisj : Disjoint R (Q.image (n * ·)) := by
      rw [Finset.disjoint_left]
      intro x hxR hxQ
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hxQ
      have hd0 : 0 < d := Nat.pos_of_mem_divisors (hQ hd)
      have h1 : n * d ≤ N % n := by
        rw [← hRs]; exact Finset.single_le_sum (f := fun i : ℕ => i) (fun i _ => Nat.zero_le i) hxR
      have h2 : n ≤ n * d := Nat.le_mul_of_pos_right n hd0
      omega
    rw [Finset.sum_union hdisj,
      Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hn0 h),
      ← Finset.mul_sum, hRs, hQs]
    have := Nat.div_add_mod N n
    omega

lemma twoPrac (a : ℕ) : IsPractical (2 ^ a) := by
  induction a with
  | zero =>
    rw [pow_zero]
    refine ⟨by decide, ?_⟩
    intro m hm
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm with rfl | rfl
    · exact ⟨∅, Finset.empty_subset _, by simp⟩
    · exact ⟨{1}, by simp, by simp⟩
  | succ a ih =>
    rw [pow_succ]
    apply pracMul ih (by decide)
    have h : 1 ≤ ∑ d ∈ (2 ^ a).divisors, d := Finset.single_le_sum
      (f := fun d : ℕ => d) (fun d _ => Nat.zero_le d) (Nat.one_mem_divisors.mpr ih.1.ne')
    omega

lemma pracScale (a b : ℕ) (ha : 1 ≤ a) : IsPractical (2^a * 3^b) := by
  induction b with
  | zero => simpa using twoPrac a
  | succ b ih =>
    rw [pow_succ, ← Nat.mul_assoc]
    apply pracMul ih (by decide)
    have h0 : 2 ≤ 2^a := by
      calc 2 = 2^1 := by decide
           _ ≤ 2^a := Nat.pow_le_pow_right (by decide) ha
    have h2 : 2 ≤ 2^a * 3^b := h0.trans (Nat.le_mul_of_pos_right _ (by positivity))
    have hsum : 2^a * 3^b ≤ ∑ d ∈ (2^a * 3^b).divisors, d := Finset.single_le_sum
      (f := fun d : ℕ => d) (fun d _ => Nat.zero_le d) (Nat.mem_divisors.mpr ⟨dvd_rfl, ih.1.ne'⟩)
    omega

lemma sigmaNine (a b : ℕ) (hb : b ≤ 1) :
    (∑ d ∈ (9*2^a*5^b).divisors, d) = (2^(a+1)-1)*13*(if b=0 then 1 else 6) := by
  have c92 : Nat.Coprime 9 (2^a) := Nat.Coprime.pow_right a (by decide)
  have c5 : Nat.Coprime (9*2^a) (5^b) := Nat.Coprime.pow_right b
    (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left a (by decide)))
  have h2 : (∑ d ∈ (2^a).divisors, d) = 2^(a+1)-1 := by
    rw [Nat.sum_divisors_prime_pow Nat.prime_two]
    simpa using (geom_sum_mul_of_one_le (R := ℕ) (by decide : 1 ≤ 2) (a+1))
  have h9 : (∑ d ∈ (9:ℕ).divisors, d) = 13 := by decide
  have h5 : (∑ d ∈ (5^b).divisors, d) = (if b=0 then 1 else 6) := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb with rfl | rfl <;> decide
  rw [Nat.Coprime.sum_divisors_mul c5, Nat.Coprime.sum_divisors_mul c92, h9,h2,h5]
  ac_rfl

lemma pracNine (a b : ℕ) (ha : 2 ≤ a) (hb : b ≤ 1) :
    let n := 9*2^a*5^b
    0 < n ∧ ∀ m : ℕ, m ≤ n → ∃ s ⊆ n.divisors, ∑ d ∈ s, d = m := by
  have h : IsPractical (9*2^a) := by
    simpa only [show (3:ℕ)^2 = 9 by decide, mul_comm (2^a) 9] using
      (pracScale a 2 (by omega))
  have hnum : 5^b ≤ 5 := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb with rfl | rfl <;> decide
  have hpow : 0 < (2:ℕ)^a := by positivity
  have hval : 9*2^a ≤ ∑ d ∈ (9*2^a).divisors, d := Finset.single_le_sum
    (f := fun d : ℕ => d) (fun d _ => Nat.zero_le d) (Nat.mem_divisors.mpr ⟨dvd_rfl, h.1.ne'⟩)
  have hh := pracMul (n := 5^b) h (by positivity) (by omega)
  exact hh


private lemma linearize (x y : ℕ) (hs : 0 < x+y) :
    (10*(x+y)-1)*x = x*(10*x-1) + 10*x*y := by
  cases x with
  | zero => simp
  | succ x =>
    have e₁ : 1 ≤ 10 * (x+1+y) := by omega
    have e₂ : 1 ≤ 10 * (x+1) := by omega
    have f₁ := Nat.sub_add_cancel e₁
    have f₂ := Nat.sub_add_cancel e₂
    change (10*(x+1+y)-1)*(x+1) = (x+1)*(10*(x+1)-1) + 10*(x+1)*y
    nlinarith only [congrArg (fun z : ℕ => z*(x+1)) f₁,
                     congrArg (fun z : ℕ => z*(x+1)) f₂]

lemma modRoot (a b N : ℕ) : ∃ t < 2^a*5^b, N ≡ t*(10*t-1) [MOD 2^a*5^b] := by
  let m := 2^a*5^b
  have hm : 0 < m := by dsimp [m]; positivity
  let F (x : Fin m) : Fin m := ⟨(x.val*(10*x.val-1)) % m, Nat.mod_lt _ hm⟩
  have hinj : Function.Injective F := by
    intro x y h
    have hxy : x.val*(10*x.val-1) ≡ y.val*(10*y.val-1) [MOD m] := congrArg Fin.val h
    by_cases hs : x.val + y.val = 0
    · apply Fin.ext; omega
    let c := 10*(x.val+y.val)-1
    have h₂ : Nat.Coprime 2 c := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 (by dsimp [c]; omega)
    have h₅ : Nat.Coprime 5 c := (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 5)).2 (by dsimp [c]; omega)
    have hc : Nat.Coprime m c := (h₂.pow_left a).mul_left (h₅.pow_left b)
    have he : c*x.val ≡ c*y.val [MOD m] := by
      have h₁ := linearize x.val y.val (by omega)
      have h₂' := linearize y.val x.val (by omega)
      change (10*(x.val+y.val)-1)*x.val ≡ (10*(x.val+y.val)-1)*y.val [MOD m]
      rw [h₁, Nat.add_comm x.val y.val, h₂']
      convert hxy.add_right (10*x.val*y.val) using 1 <;> ring_nf
    have hz := Nat.ModEq.cancel_left_of_coprime hc he
    apply Fin.ext
    simpa only [Nat.ModEq, Nat.mod_eq_of_lt x.isLt, Nat.mod_eq_of_lt y.isLt] using hz
  obtain ⟨t, ht⟩ := (Finite.surjective_of_injective hinj) ⟨N % m, Nat.mod_lt _ hm⟩
  exact ⟨t.val, t.isLt, (congrArg Fin.val ht).symm⟩


/-- Dyadic intervals with two mantissas: 4 and 5 suffice to bridge the adjacent scales. -/
lemma bands (N : ℕ) (hN : 2560 ≤ N) : ∃ a b : ℕ, 2 ≤ a ∧ b ≤ 1 ∧
    10*(2^a*5^b)^2 ≤ N ∧ N ≤ (2^a*5^b)*((2^(a+1)-1)*13*(if b=0 then 1 else 6)) := by
  have aux (j : ℕ) : N < 160*(2^(j+2))^2 → ∃ a b : ℕ, 2 ≤ a ∧ b ≤ 1 ∧
      10*(2^a*5^b)^2 ≤ N ∧ N ≤ (2^a*5^b)*((2^(a+1)-1)*13*(if b=0 then 1 else 6)) := by
    induction j with
    | zero => norm_num; omega
    | succ j ih =>
      intro hu
      by_cases h : N < 160*(2^(j+2))^2
      · exact ih h
      let L := (2:ℕ)^(j+2)
      have hl : 160*L^2 ≤ N := by dsimp [L]; omega
      have hL : 4 ≤ L := Nat.pow_le_pow_right (n := 2) (by decide) (by omega : 2 ≤ j+2)
      have hu' : N < 640*L^2 := by
        change N < 160*(2^((j+2)+1))^2 at hu
        rw [pow_succ (2:ℕ) (j+2)] at hu
        change N < 160*(L*2)^2 at hu
        nlinarith only [hu]
      by_cases mid : N < 250*L^2
      · refine ⟨(j+2)+2,0,by omega,by decide,?_,?_⟩
        · simp only [pow_zero, mul_one, pow_add (2:ℕ) (j+2) 2]; change 10*(L*4)^2 ≤ N; nlinarith only [hl]
        · simp only [pow_zero, mul_one, ite_true, pow_succ (2:ℕ) ((j+2)+2), pow_add (2:ℕ) (j+2) 2]
          change N ≤ L*4*((L*4*2-1)*13)
          have t := Nat.sub_add_cancel (show 1 ≤ L*4*2 by omega)
          nlinarith only [mid, congrArg (fun z : ℕ => z*L) t, Nat.mul_le_mul_left L hL]
      · refine ⟨j+2,1,by omega,by decide,?_,?_⟩
        · simp only [pow_one]; change 10*(L*5)^2 ≤ N; nlinarith only [Nat.le_of_not_gt mid]
        · simp only [pow_one, if_neg (by decide : (1:ℕ) ≠ 0), pow_succ (2:ℕ) (j+2)]
          change N ≤ L*5*((L*2-1)*13*6)
          have t := Nat.sub_add_cancel (show 1 ≤ L*2 by omega)
          nlinarith only [hu', congrArg (fun z : ℕ => z*L) t, Nat.mul_le_mul_left L hL]
  apply aux N
  have h : N+2 < (2:ℕ)^(N+2) := Nat.lt_two_pow_self
  nlinarith only [h, Nat.le_mul_of_pos_right (2^(N+2)) (by positivity : 0 < (2:ℕ)^(N+2))]



-- Modulus-doubling argument adapted from ax-co-5's A373443Lift.
private lemma step (v t M : ℤ) (h : v ≡ 10*t^2+11*t+3 [ZMOD M]) :
    v ≡ 10*t^2+11*t+3 [ZMOD 2*M] ∨ v ≡ 10*(t+M)^2+11*(t+M)+3 [ZMOD 2*M] := by
  obtain ⟨z,hz⟩ := Int.modEq_iff_dvd.mp h
  by_cases he : z%2=0
  · left
    apply Int.modEq_iff_dvd.mpr
    refine ⟨z/2,?_⟩
    have e : z=2*(z/2) := by omega
    linear_combination hz + M*e
  · right
    apply Int.modEq_iff_dvd.mpr
    refine ⟨z/2+10*t+5*M+6,?_⟩
    have e : z=2*(z/2)+1 := by omega
    linear_combination hz + M*e

private lemma root (v a : ℕ) : ∃ t<2^a, v ≡ 10*t^2+11*t+3 [MOD 2^a] := by
  induction a with
  | zero => exact ⟨0,by decide,by change v%1=0; omega⟩
  | succ a ih =>
    obtain ⟨t,ht,hc⟩ := ih
    let M := 2^a
    change t < M at ht
    change v ≡ _ [MOD M] at hc
    have hi := Int.natCast_modEq_iff.mpr hc
    push_cast at hi
    rcases step v t M hi with h | h
    · refine ⟨t,by rw [pow_succ']; change t<2*M; omega,Int.natCast_modEq_iff.mp ?_⟩
      simpa only [pow_succ' (2:ℕ) a, ←show M=2^a from rfl, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_pow] using h
    · refine ⟨t+M,by rw [pow_succ']; change t+M<2*M; omega,Int.natCast_modEq_iff.mp ?_⟩
      simpa only [pow_succ' (2:ℕ) a, ←show M=2^a from rfl, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_pow] using h

-- Dyadic band induction adapted from comb-3's A373443Large.octave.
private lemma octave (v : ℕ) (hv : 640 ≤ v) :
    ∃ a : ℕ, 3 ≤ a ∧ 10*(2^a)^2 ≤ v ∧ v < 40*(2^a)^2 := by
  induction v using Nat.strong_induction_on with
  | h v ih =>
    by_cases hs : v < 2560
    · exact ⟨3,by decide,by simpa using hv,by simpa using hs⟩
    · obtain ⟨a,ha,hl,hu⟩ := ih (v/4) (by omega) (by omega)
      refine ⟨a+1,by omega,?_,?_⟩ <;> rw [pow_succ (2:ℕ) a, mul_pow] <;> omega

/-- For n=49v+1≥31361, the candidate practical summand is 49·2^a times a positive b≤49·2^a. The other summand is the heptagonal number at 14t+8. -/
theorem class49Cert (v : ℕ) (hv : 640 ≤ v) : ∃ a t b : ℕ, 3 ≤ a ∧
    0 < b ∧ b ≤ 49*2^a ∧
    49*2^a*b + (14*t+8)*(5*(14*t+8)-3)/2 = 49*v+1 := by
  obtain ⟨a,ha,hl,hu⟩ := octave v hv
  obtain ⟨t,ht,hc⟩ := root v a
  let q := 2^a
  change t<q at ht
  change 10*q^2≤v at hl
  change v<40*q^2 at hu
  let f := 10*t^2+11*t+3
  have hf : f < v := by
    dsimp [f]
    nlinarith [Nat.pow_le_pow_left (show t+1≤q by omega) 2]
  change v ≡ f [MOD q] at hc
  obtain ⟨b,hb⟩ := (Nat.modEq_iff_dvd' hf.le).mp hc.symm
  have e : f+q*b=v := by omega
  have hq : 0<q := by dsimp [q]; positivity
  have hbpos : 0<b := by
    by_contra! h
    have hb0 : b=0 := by omega
    rw [hb0, Nat.mul_zero, Nat.add_zero] at e
    omega
  refine ⟨a,t,b,ha,hbpos,?_,?_⟩
  · change b≤49*q
    by_contra! h
    nlinarith [Nat.mul_le_mul_left q h.le]
  · change 49*q*b+_=_
    have e1 : 5*(14*t+8)-3=70*t+37 := by omega
    rw [e1, show (14*t+8)*(70*t+37) = 2*(49*f+1) by dsimp [f]; ring]
    simp only [Nat.mul_div_cancel_left _ (by decide : 0<2)]
    nlinarith [congrArg (fun x : ℕ => 49*x) e]

private lemma sigma_lb (m : ℕ) (hm : 0 < m) : m ≤ (∑ d ∈ m.divisors, d) :=
  Finset.single_le_sum (f := fun d : ℕ => d) (fun d _ => Nat.zero_le d) (Nat.mem_divisors.mpr ⟨dvd_rfl, hm.ne'⟩)

/-- The progression 1 modulo 49 is covered by a bounded practical multiplier. -/
theorem class49 (n : ℕ) (hn : 79445 < n) (hr : n % 49 = 1) :
    ∃ p k : ℕ, (0 < p ∧ ∀ m : ℕ, m ≤ p → ∃ s ⊆ p.divisors, ∑ i ∈ s, i = m) ∧
      p+k*(5*k-3)/2=n := by
  have hsplit : 49*(n/49)+1=n := by omega
  obtain ⟨a,t,b,ha,hb,hb',he⟩ := class49Cert (n/49) (by omega)
  have hq : 8 ≤ 2^a := by simpa using (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) ha)
  have hP : IsPractical (2^a) := by simpa using pracScale a 0 (by omega)
  have h7 := pracMul (n:=7) hP (by decide) (by have := sigma_lb _ hP.1; omega)
  have h49 := pracMul (n:=7) h7 (by decide) (by have := sigma_lb _ h7.1; omega)
  have hp : IsPractical (49*2^a) := by convert h49 using 1 <;> ring
  have hfinal := pracMul hp hb (by have := sigma_lb _ hp.1; omega)
  refine ⟨49*2^a*b, 14*t+8, ⟨hfinal.1, ?_⟩, he.trans hsplit⟩
  intro m hm
  rcases hm.eq_or_lt with rfl | hlt
  · exact ⟨{_}, Finset.singleton_subset_iff.mpr (Nat.mem_divisors.mpr ⟨dvd_rfl, hfinal.1.ne'⟩), by simp⟩
  · exact hfinal.2 m (Nat.le_of_lt hlt)
/-- The ramified substitution: P₇(6t)=9t(10t−1) on naturals, also at t=0. -/
lemma heptSix (t : ℕ) : polygonal (6*t) = 9*(t*(10*t-1)) := by
  unfold polygonal
  have h : 5*(6*t)-3 = 3*(10*t-1) := by omega
  rw [h, show 6*t*(3*(10*t-1)) = 9*(t*(10*t-1))*2 by ring, Nat.mul_div_cancel _ (by decide)]

/-- Every multiple of nine ≥23040 is a practical number plus a heptagonal number. -/
lemma nineTail (N : ℕ) (hN : 2560 ≤ N) : IsRepresentable (9*N) := by
  obtain ⟨a,b,ha,hb,hl,hu⟩ := bands N hN
  obtain ⟨t,ht,hc⟩ := modRoot a b N
  let q := 2^a*5^b
  let F := t*(10*t-1)
  change 10*q^2 ≤ N at hl
  change t < q at ht
  have hF : F < N := by
    have H := Nat.mul_le_mul_left t (Nat.sub_le (10*t) 1)
    have hsq := Nat.mul_self_lt_mul_self ht
    dsimp [F]; nlinarith only [hl,H,hsq]
  change N ≡ F [MOD q] at hc
  obtain ⟨c,he⟩ := (Nat.modEq_iff_dvd' hF.le).mp hc.symm
  have hc0 : 0 < c := by
    by_contra! hz
    have : c = 0 := by omega
    subst c; simp at he; omega
  have hq : 0 < q := by dsimp [q]; positivity
  have hσ : (∑ d ∈ (9*q).divisors, d) = (2^(a+1)-1)*13*(if b=0 then 1 else 6) := by
    dsimp [q]; rw [← Nat.mul_assoc]; exact sigmaNine a b hb
  have hmul : q*c ≤ q*(∑ d ∈ (9*q).divisors, d) := by
    rw [← he,hσ]; exact (Nat.sub_le _ _).trans hu
  have hcub := Nat.le_of_mul_le_mul_left hmul hq
  have hp : IsPractical (9*q) := by dsimp [q]; rw [← Nat.mul_assoc]; exact pracNine a b ha hb
  refine ⟨9*q*c, 6*t, pracMul hp hc0 (by omega), ?_⟩
  rw [heptSix]; change 9*q*c+9*F=9*N
  have hsum := Nat.sub_add_cancel hF.le
  rw [he] at hsum
  nlinarith only [hsum]



/-- Finite verification in the range below 10^8 of Somu and Tran's computation. -/
def H1 : Prop := ∀ n : ℕ, 79445 < n → n < 10^8 → ¬9 ∣ n → n%49 ≠ 1 → IsRepresentable n

/-- The unbounded residual tail excludes both established progressions. -/
def H2 : Prop := ∀ n : ℕ, 10^8 ≤ n → ¬9 ∣ n → n%49 ≠ 1 → IsRepresentable n

theorem main : H1 → H2 → OMA.R_oeis_a373444_R1.H2 := by
  intro hfinite htail n hn
  by_cases h : 9 ∣ n
  · obtain ⟨N,rfl⟩ := h
    exact nineTail N (by omega)
  · by_cases hr : n%49=1
    · exact class49 n hn hr
    · by_cases hsmall : n < 10^8
      · exact hfinite n hn hsmall h hr
      · exact htail n (by omega) h hr

end OMA.R_oeis_a373444_R1_H2_R1
