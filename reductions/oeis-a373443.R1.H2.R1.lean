import OMAReductions.R_oeis_a373443_R1

/-!
# A373443: eliminate the square-discriminant classes modulo 243

Write D = 8n+1 and H(k) = k(2k-1). We prove that if D is a square mod 243,
then every n above the proposed largest exception is practical plus hexagonal.
The remaining obstructions separate into nonsquares mod 9 and squares mod 9
which fail to lift to 243. Both are genuine unresolved families.

For the proved classes we select a root of H(k)=n modulo a practical scale
m=2^a 3^b, with H(k)<n and n≤m σ(m). The residual is m times a multiplier
at most σ(m); hence it is practical. Exact finite short-root bounds handle
the prefix, and five dilating scales cover each subsequent octave.

Original conjecture: Somu and Tran (2024), OEIS A373443; statement by
@darealpandaboi. Practical-number closure adapted from @timzbinden08-afk's
proof for A373421. New band and lift argument by AndrewG179, with the
combinatorics team: comb-1, comb-3, comb-5, comb-6, comb-7, comb-lead,
ax-co-4 and ax-co-5.
-/
namespace OMA.R_oeis_a373443_R1_H2_R1
open OMA.S_oeis_a373443

/-- The early local obstruction: no square discriminant even modulo 9. -/
def H1 : Prop := ∀ n ∈ S, (¬ ∃ r : ℕ, 8*n+1 ≡ r^2 [MOD 9]) → n ≤ 1332329

/-- The singular obstruction: there is a square root at level 9 but none at level 243. -/
def H2 : Prop := ∀ n ∈ S, (∃ r : ℕ, 8*n+1 ≡ r^2 [MOD 9]) →
  (¬ ∃ r : ℕ, 8*n+1 ≡ r^2 [MOD 243]) → n ≤ 1332329


namespace A373443Bridge
open OMA.S_oeis_a373443

-- Adapted to the strict (< m) practicality predicate from @timzbinden08-afk's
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
  have hq : N / n < m := (Nat.div_lt_iff_lt_mul hn0).mpr (by simpa only [Nat.mul_comm] using hN)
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
    exact ⟨∅, Finset.empty_subset _, by simp; omega⟩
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
end A373443Bridge

theorem sigmaScale (a b : ℕ) :
    (∑ d ∈ (2^a * 3^b).divisors, d) =
      ((2^(a+1)-1) * ((3^(b+1)-1)/2)) := by
  have hcop : Nat.Coprime (2^a) (3^b) := by
    exact (by norm_num : Nat.Coprime 2 3).pow a b
  rw [Nat.Coprime.sum_divisors_mul hcop]
  have h2 : (∑ d ∈ (2^a).divisors, d) = 2^(a+1)-1 := by
    rw [Nat.sum_divisors_prime_pow (by norm_num)]
    have hg := geom_sum_mul_of_one_le (R := ℕ) (by omega : 1 ≤ 2) (a+1)
    simpa using hg
  have h3 : (∑ d ∈ (3^b).divisors, d) * 2 = 3^(b+1)-1 := by
    rw [Nat.sum_divisors_prime_pow (by norm_num)]
    have hg := geom_sum_mul_of_one_le (R := ℕ) (by omega : 1 ≤ 3) (b+1)
    simpa using hg
  rw [h2]
  congr 1
  omega

namespace A373443Square243

/-- A square discriminant gives a hexagonal root at every divisor 3^b of 243,
including the singular roots. The witness 61*(r+1) uses 4*61 = 1 mod 243. -/
theorem square243 (n r b : ℕ) (hb : b ≤ 5)
    (hr : 8*n+1 ≡ r^2 [MOD 243]) :
    ∃ k : ℕ, n ≡ k*(2*k-1) [MOD 3^b] := by
  refine ⟨61*(r+1), ?_⟩
  have hd : 3^b ∣ 243 := (pow_dvd_pow 3 hb : 3^b ∣ 3^5)
  apply Nat.ModEq.of_dvd hd
  rw [show 2*(61*(r+1))-1 = 122*r+121 by omega]
  have he : 61*(r+1)*(122*r+121) = 7442*r^2+14823*r+7381 := by ring
  rw [he]
  have h := hr.mul_left 152
  change 152*(8*n+1)%243 = (152*r^2)%243 at h
  change n%243 = (7442*r^2+14823*r+7381)%243
  omega

end A373443Square243

namespace A373443LiftBase
lemma hex_add (k : ℕ) : k*(2*k-1)+k = 2*k*k := by
  cases k with
  | zero => decide
  | succ k =>
    have e : 2*(k+1)-1 = 2*k+1 := by omega
    rw [e]
    ring
lemma hex_congr {k l m : ℕ} (h : k ≡ l [MOD m]) : k*(2*k-1) ≡ l*(2*l-1) [MOD m] := by
  apply h.add_right_cancel
  rw [hex_add, hex_add]
  exact ((Nat.ModEq.refl 2).mul h).mul h
lemma bounded_base {m n : ℕ} (hm : 0 < m) (h : ∃ k, n ≡ k*(2*k-1) [MOD m]) :
    ∃ k < m, n ≡ k*(2*k-1) [MOD m] := by
  rcases h with ⟨k,hk⟩
  exact ⟨k%m, Nat.mod_lt _ hm, hk.trans (hex_congr (Nat.mod_modEq k m)).symm⟩
end A373443LiftBase

namespace A373443Lift

private theorem cast_hex (k : ℕ) : ((k * (2*k-1) : ℕ) : ℤ) = (k : ℤ) * (2*k-1) := by
  cases k with
  | zero => norm_num
  | succ j => push_cast [Nat.cast_sub (by omega : 1 ≤ 2*(j+1))]; ring

private theorem lift_step_int (n k M : ℤ)
    (h : n ≡ k*(2*k-1) [ZMOD M]) :
    n ≡ k*(2*k-1) [ZMOD 2*M] ∨ n ≡ (k+M)*(2*(k+M)-1) [ZMOD 2*M] := by
  obtain ⟨z,hz⟩ := Int.modEq_iff_dvd.mp h
  by_cases he : z % 2 = 0
  · left
    apply Int.modEq_iff_dvd.mpr
    refine ⟨z/2, ?_⟩
    have hq : z = 2*(z/2) := by omega
    calc
      _ = M*z := hz
      _ = _ := by linear_combination M * hq
  · right
    apply Int.modEq_iff_dvd.mpr
    refine ⟨z/2+2*k+M, ?_⟩
    have hq : z = 2*(z/2)+1 := by omega
    linear_combination hz + M*hq

private theorem lift_step (n k M : ℕ) (hk : k < M) (hc : n ≡ k*(2*k-1) [MOD M]) :
    ∃ t < 2*M, n ≡ t*(2*t-1) [MOD 2*M] := by
  have hi := Int.natCast_modEq_iff.mpr hc
  rw [cast_hex] at hi
  rcases lift_step_int n k M hi with h | h
  · refine ⟨k, by omega, Int.natCast_modEq_iff.mp ?_⟩
    rw [cast_hex]
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using h
  · refine ⟨k+M, by omega, Int.natCast_modEq_iff.mp ?_⟩
    rw [cast_hex]
    simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat] using h

/-- Dyadic extension from an already normalized root. The base normalization can be any one
    of the integrator's lemmas; no coprimality conditions are needed on M. -/
theorem iterate_lift (n M : ℕ) (hbase : ∃ k < M, n ≡ k*(2*k-1) [MOD M]) (a : ℕ) :
    ∃ t < 2^a*M, n ≡ t*(2*t-1) [MOD 2^a*M] := by
  induction a with
  | zero => simpa using hbase
  | succ a ih =>
    obtain ⟨k,hk,hc⟩ := ih
    simpa only [pow_succ', Nat.mul_assoc] using lift_step n k (2^a*M) hk hc

end A373443Lift

/- A373443: eliminate the finite-prefix gap by moving the representative of a
   hexagonal congruence earlier by a positive multiple of q. At level 9
   each soluble residue has at least two roots, including singular squares.
   The finite certificates below concern only 128+256 residues, not millions
   of values of n. All arithmetic uses natural truncated subtraction. -/
namespace A373443FiniteBands

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem lower128 : ∀ t : Fin 128, ∃ j : Fin 8,
    let x : ℕ := 1024 + t.val
    let y : ℕ := t.val + 128*j.val
    x*(2*x-1) % 1152 = y*(2*y-1) % 1152 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem lower256 : ∀ t : Fin 256, ∃ j : Fin 8,
    let x : ℕ := 2048 + t.val
    let y : ℕ := t.val + 256*j.val
    x*(2*x-1) % 2304 = y*(2*y-1) % 2304 := by decide +kernel

theorem shorten1152 {n k : ℕ} (hk : k < 1152)
    (h : n ≡ k*(2*k-1) [MOD 1152]) :
    ∃ y < 1024, n ≡ y*(2*y-1) [MOD 1152] := by
  by_cases h0 : k < 1024
  · exact ⟨k,h0,h⟩
  let t : Fin 128 := ⟨k-1024, by omega⟩
  obtain ⟨j,hj⟩ := lower128 t
  have ht : 1024 + t.val = k := by dsimp [t]; omega
  dsimp only at hj
  rw [ht] at hj
  refine ⟨t.val + 128*j.val, ?_, h.trans hj⟩
  have := t.isLt
  have := j.isLt
  omega

theorem shorten2304 {n k : ℕ} (hk : k < 2304)
    (h : n ≡ k*(2*k-1) [MOD 2304]) :
    ∃ y < 2048, n ≡ y*(2*y-1) [MOD 2304] := by
  by_cases h0 : k < 2048
  · exact ⟨k,h0,h⟩
  let t : Fin 256 := ⟨k-2048, by omega⟩
  obtain ⟨j,hj⟩ := lower256 t
  have ht : 2048 + t.val = k := by dsimp [t]; omega
  dsimp only at hj
  rw [ht] at hj
  refine ⟨t.val + 256*j.val, ?_, h.trans hj⟩
  have := t.isLt
  have := j.isLt
  omega

/-- A small menu of fixed scales covering the prefix. The
 first component of each disjunct says `2*(representative bound)^2≤n`;
 its upper bound is `(2^a*3^b) * σ(2^a*3^b)` (no +1 needed). -/
theorem earlyBand {n : ℕ} (hl : 1332329 < n) (hu : n < 10616832) :
    (2*768^2 ≤ n ∧ n ≤ 768*(2044)) ∨
    (2*864^2 ≤ n ∧ n ≤ 864*(2520)) ∨
    (2*972^2 ≤ n ∧ n ≤ 972*(2548)) ∨
    (2*1024^2 ≤ n ∧ n ≤ 1152*(3315)) ∨
    (2*1296^2 ≤ n ∧ n ≤ 1296*(3751)) ∨
    (2*1536^2 ≤ n ∧ n ≤ 1536*(4092)) ∨
    (2*1728^2 ≤ n ∧ n ≤ 1728*(5080)) ∨
    (2*1944^2 ≤ n ∧ n ≤ 1944*(5460)) ∨
    (2*2048^2 ≤ n ∧ n ≤ 2304*(6643)) := by omega

private theorem hlt {k B n : ℕ} (hk : k < B) (hB : 2*B^2 ≤ n) :
    k*(2*k-1) < n := by
  have h1 := Nat.mul_le_mul_left k (Nat.sub_le (2*k) 1)
  have h2 := Nat.mul_self_lt_mul_self hk
  nlinarith

/-- Early prefix (including both former gaps): all required congruences and
budgets, uniform over the incoming congruence-lift implementation. -/
theorem prefixCertificate (n : ℕ) (hl : 1332329 < n) (hu : n < 10616832)
    (hr : ∀ a b : ℕ, b ≤ 5 → ∃ k < 2^a*3^b, n ≡ k*(2*k-1) [MOD 2^a*3^b]) :
    ∃ a b k : ℕ, 1 ≤ a ∧ b ≤ 5 ∧ n ≡ k*(2*k-1) [MOD 2^a*3^b] ∧
      k*(2*k-1) < n ∧ n ≤ (2^a*3^b)*((2^(a+1)-1)*((3^(b+1)-1)/2)) := by
  rcases earlyBand hl hu with h|h|h|h|h|h|h|h|h
  · obtain ⟨k,hk,hm⟩ := hr 8 1 (by decide)
    exact ⟨8,1,k,by decide,by decide,hm,hlt (B:=768) hk h.1,h.2⟩
  · obtain ⟨k,hk,hm⟩ := hr 5 3 (by decide)
    exact ⟨5,3,k,by decide,by decide,hm,hlt (B:=864) hk h.1,h.2⟩
  · obtain ⟨k,hk,hm⟩ := hr 2 5 (by decide)
    exact ⟨2,5,k,by decide,by decide,hm,hlt (B:=972) hk h.1,h.2⟩
  · obtain ⟨k,hk,hm⟩ := hr 7 2 (by decide)
    obtain ⟨y,hy,hm'⟩ := shorten1152 hk hm
    exact ⟨7,2,y,by decide,by decide,hm',hlt hy h.1,h.2⟩
  · obtain ⟨k,hk,hm⟩ := hr 4 4 (by decide)
    exact ⟨4,4,k,by decide,by decide,hm,hlt (B:=1296) hk h.1,h.2⟩
  · obtain ⟨k,hk,hm⟩ := hr 9 1 (by decide)
    exact ⟨9,1,k,by decide,by decide,hm,hlt (B:=1536) hk h.1,h.2⟩
  · obtain ⟨k,hk,hm⟩ := hr 6 3 (by decide)
    exact ⟨6,3,k,by decide,by decide,hm,hlt (B:=1728) hk h.1,h.2⟩
  · obtain ⟨k,hk,hm⟩ := hr 3 5 (by decide)
    exact ⟨3,5,k,by decide,by decide,hm,hlt (B:=1944) hk h.1,h.2⟩
  · obtain ⟨k,hk,hm⟩ := hr 8 2 (by decide)
    obtain ⟨y,hy,hm'⟩ := shorten2304 hk hm
    exact ⟨8,2,y,by decide,by decide,hm',hlt hy h.1,h.2⟩

end A373443FiniteBands

namespace A373443Large
lemma octave (n : ℕ) (hn : 10616832 ≤ n) : ∃ e : ℕ,
    10616832 * (2^e)^2 ≤ n ∧ n < 42467328 * (2^e)^2 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hsmall : n < 42467328
    · exact ⟨0, by simpa, by simpa⟩
    · obtain ⟨e, he, he'⟩ := ih (n/4) (by omega) (by omega)
      refine ⟨e+1, ?_, ?_⟩ <;> rw [pow_succ (2:ℕ) e, mul_pow] <;> omega

theorem largeCertificate (n : ℕ) (hn : 10616832 ≤ n)
    (hr : ∀ a b : ℕ, b ≤ 5 → ∃ k < 2^a*3^b, n ≡ k*(2*k-1) [MOD 2^a*3^b]) :
    ∃ a b k : ℕ, 1 ≤ a ∧ b ≤ 5 ∧ n ≡ k*(2*k-1) [MOD 2^a*3^b] ∧
      k*(2*k-1)<n ∧ n≤(2^a*3^b)*((2^(a+1)-1)*((3^(b+1)-1)/2)) := by
  obtain ⟨e, hlo, hhi⟩ := octave n hn
  let u : ℕ := 2^e
  change 10616832 * u^2 ≤ n at hlo
  change n < 42467328 * u^2 at hhi
  have hu : 1 ≤ u := Nat.pow_pos (by decide : 0 < 2)
  by_cases upper0 : n < 13436928*u^2
  · obtain ⟨k, hk, hc⟩ := hr (e+8) 2 (by decide)
    refine ⟨e+8, 2, k, by omega, by decide, hc, ?_, ?_⟩
    · rw [pow_add (2:ℕ) e] at hk
      change k < u * 256 * 9 at hk
      have hkk : k*(2*k-1) ≤ 2*k^2 := by nlinarith [Nat.mul_le_mul_left k (Nat.sub_le (2*k) 1)]
      have hu2 : k^2 < (u*256*9)^2 := Nat.pow_lt_pow_left hk (by decide)
      nlinarith
    · rw [show e+8+1=e+9 by omega, pow_add (2:ℕ) e 8, pow_add (2:ℕ) e 9]
      change n ≤ (u*256*9)*((u*512-1)*13)
      have hd : u*512-1+1=u*512 := by omega
      nlinarith [congrArg (fun t : ℕ => t*u) hd, Nat.mul_le_mul_left u hu]
  by_cases upper1 : n < 18874368*u^2
  · obtain ⟨k, hk, hc⟩ := hr (e+5) 4 (by decide)
    refine ⟨e+5, 4, k, by omega, by decide, hc, ?_, ?_⟩
    · rw [pow_add (2:ℕ) e] at hk
      change k < u * 32 * 81 at hk
      have hkk : k*(2*k-1) ≤ 2*k^2 := by nlinarith [Nat.mul_le_mul_left k (Nat.sub_le (2*k) 1)]
      have hu2 : k^2 < (u*32*81)^2 := Nat.pow_lt_pow_left hk (by decide)
      nlinarith
    · rw [show e+5+1=e+6 by omega, pow_add (2:ℕ) e 5, pow_add (2:ℕ) e 6]
      change n ≤ (u*32*81)*((u*64-1)*121)
      have hd : u*64-1+1=u*64 := by omega
      nlinarith [congrArg (fun t : ℕ => t*u) hd, Nat.mul_le_mul_left u hu]
  by_cases upper2 : n < 23887872*u^2
  · obtain ⟨k, hk, hc⟩ := hr (e+10) 1 (by decide)
    refine ⟨e+10, 1, k, by omega, by decide, hc, ?_, ?_⟩
    · rw [pow_add (2:ℕ) e] at hk
      change k < u * 1024 * 3 at hk
      have hkk : k*(2*k-1) ≤ 2*k^2 := by nlinarith [Nat.mul_le_mul_left k (Nat.sub_le (2*k) 1)]
      have hu2 : k^2 < (u*1024*3)^2 := Nat.pow_lt_pow_left hk (by decide)
      nlinarith
    · rw [show e+10+1=e+11 by omega, pow_add (2:ℕ) e 10, pow_add (2:ℕ) e 11]
      change n ≤ (u*1024*3)*((u*2048-1)*4)
      have hd : u*2048-1+1=u*2048 := by omega
      nlinarith [congrArg (fun t : ℕ => t*u) hd, Nat.mul_le_mul_left u hu]
  by_cases upper3 : n < 30233088*u^2
  · obtain ⟨k, hk, hc⟩ := hr (e+7) 3 (by decide)
    refine ⟨e+7, 3, k, by omega, by decide, hc, ?_, ?_⟩
    · rw [pow_add (2:ℕ) e] at hk
      change k < u * 128 * 27 at hk
      have hkk : k*(2*k-1) ≤ 2*k^2 := by nlinarith [Nat.mul_le_mul_left k (Nat.sub_le (2*k) 1)]
      have hu2 : k^2 < (u*128*27)^2 := Nat.pow_lt_pow_left hk (by decide)
      nlinarith
    · rw [show e+7+1=e+8 by omega, pow_add (2:ℕ) e 7, pow_add (2:ℕ) e 8]
      change n ≤ (u*128*27)*((u*256-1)*40)
      have hd : u*256-1+1=u*256 := by omega
      nlinarith [congrArg (fun t : ℕ => t*u) hd, Nat.mul_le_mul_left u hu]
  obtain ⟨k, hk, hc⟩ := hr (e+4) 5 (by decide)
  refine ⟨e+4, 5, k, by omega, by decide, hc, ?_, ?_⟩
  · rw [pow_add (2:ℕ) e] at hk
    change k < u * 16 * 243 at hk
    have hkk : k*(2*k-1) ≤ 2*k^2 := by nlinarith [Nat.mul_le_mul_left k (Nat.sub_le (2*k) 1)]
    have hu2 : k^2 < (u*16*243)^2 := Nat.pow_lt_pow_left hk (by decide)
    nlinarith
  · rw [show e+4+1=e+5 by omega, pow_add (2:ℕ) e 4, pow_add (2:ℕ) e 5]
    change n ≤ (u*16*243)*((u*32-1)*364)
    have hd : u*32-1+1=u*32 := by omega
    nlinarith [congrArg (fun t : ℕ => t*u) hd, Nat.mul_le_mul_left u hu]
end A373443Large

private theorem fromCert {n a b k : ℕ} (ha : 1 ≤ a)
    (hc : n ≡ k*(2*k-1) [MOD 2^a*3^b]) (hk : k*(2*k-1)<n)
    (hu : n≤(2^a*3^b)*((2^(a+1)-1)*((3^(b+1)-1)/2))) :
    ∃ p j : ℕ, IsPractical p ∧ n = p+j*(2*j-1) := by
  let m : ℕ := 2^a*3^b
  have hp : IsPractical m := A373443Bridge.pracScale a b ha
  obtain ⟨q,hq⟩ := (Nat.modEq_iff_dvd' hk.le).mp hc.symm
  change n-k*(2*k-1) = m*q at hq
  have hqpos : 0 < q := by
    by_contra! h
    have hz : q = 0 := by omega
    simp [hz] at hq
    omega
  rw [← sigmaScale] at hu
  change n ≤ m*(∑ d ∈ m.divisors, d) at hu
  have hle : q ≤ ∑ d ∈ m.divisors, d :=
    Nat.le_of_mul_le_mul_left (show m*q ≤ m*(∑ d ∈ m.divisors,d) by omega) hp.1
  exact ⟨m*q,k,A373443Bridge.pracMul hp hqpos (by omega),by omega⟩

theorem main : H1 → H2 → OMA.R_oeis_a373443_R1.H2 := by
  intro h1 h2 n hn
  by_contra! hl
  by_cases hs : ∃ r : ℕ, 8*n+1 ≡ r^2 [MOD 243]
  · obtain ⟨r,hr⟩ := hs
    have hroots : ∀ a b : ℕ, b ≤ 5 → ∃ k < 2^a*3^b, n ≡ k*(2*k-1) [MOD 2^a*3^b] := by
      intro a b hb
      exact A373443Lift.iterate_lift n (3^b) (A373443LiftBase.bounded_base (by positivity)
        (A373443Square243.square243 n r b hb hr)) a
    obtain ⟨a,b,k,ha,_,hc,hk,hu⟩ : ∃ a b k : ℕ, 1 ≤ a ∧ b ≤ 5 ∧
        n ≡ k*(2*k-1) [MOD 2^a*3^b] ∧ k*(2*k-1)<n ∧
        n ≤ (2^a*3^b)*((2^(a+1)-1)*((3^(b+1)-1)/2)) := by
      by_cases h : n < 10616832
      · exact A373443FiniteBands.prefixCertificate n hl h hroots
      · exact A373443Large.largeCertificate n (by omega) hroots
    exact hn.2 (fromCert ha hc hk hu)
  · by_cases h9 : ∃ r : ℕ, 8*n+1 ≡ r^2 [MOD 9]
    · exact (Nat.not_le.mpr hl) (h2 n hn h9 hs)
    · exact (Nat.not_le.mpr hl) (h1 n hn h9)

end OMA.R_oeis_a373443_R1_H2_R1
