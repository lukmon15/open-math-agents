import OMAReductions.R_oeis_a343411_R1

/-!
A bit at position n records a representation of n. Shifting by a candidate
summand adds that summand to every represented integer. Taking the bitwise
union over the candidates records all possible choices in that stage.
-/

namespace OMA.R_oeis_a343411_R1_H2_R1

private def sums (term : ℕ → ℕ) (base : ℕ) : ℕ → ℕ :=
  Nat.rec 0 (fun i acc => acc ||| (base <<< term i))

private lemma unpack {term : ℕ → ℕ} {base count n : ℕ}
    (h : (sums term base count).testBit n = true) :
    ∃ i < count, ∃ r, base.testBit r = true ∧ term i + r = n := by
  induction count with
  | zero => simp [sums] at h
  | succ count ih =>
    change (sums term base count ||| (base <<< term count)).testBit n = true at h
    rw [Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with prev | last
    · obtain ⟨i, hi, r, hr, eq⟩ := ih prev
      exact ⟨i, by omega, r, hr, eq⟩
    · simp only [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at last
      exact ⟨count, Nat.lt_succ_self _, n-term count, last.2, by omega⟩

private def powers := sums (fun w => 2^w) 1 20
private def thirds := sums (fun z => (z+1)^3 / 3) powers 145
private def halves := sums (fun y => (y+1)^3 / 2) thirds 127
private def totals := sums (fun x => (x+1)^3) halves 101

/-- Force bits zero and one on, then compare every bit up through one million. -/
private lemma certificate :
    ((totals ||| 3) &&& (2^1000001-1)) = 2^1000001-1 := by decide +kernel

theorem throughMillion (n : ℕ) (lo : 1 < n) (hi : n ≤ 1000000) :
    ∃ x y z w : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x^3 + y^3/2 + z^3/3 + 2^w = n := by
  have mask : (2^1000001-1 : ℕ).testBit n = true := by
    rw [Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
    omega
  have low : (3 : ℕ).testBit n = false := by
    have h := Nat.testBit_two_pow_sub_one 2 n
    simpa only [show (2:ℕ)^2-1=3 by decide, show ¬n<2 by omega, decide_false] using h
  have cert := congrArg (fun b : ℕ => b.testBit n) certificate
  change ((totals ||| 3) &&& (2^1000001-1)).testBit n = _ at cert
  simp only [Nat.testBit_and, Nat.testBit_or, mask, low, Bool.or_false, Bool.and_true] at cert
  obtain ⟨x, _, a, ha, hx⟩ := unpack (base := halves) cert
  obtain ⟨y, _, b, hb, hy⟩ := unpack (base := thirds) ha
  obtain ⟨z, _, c, hc, hz⟩ := unpack (base := powers) hb
  obtain ⟨w, _, d, hd, hw⟩ := unpack (base := 1) hc
  have hd0 := Nat.testBit_one_eq_true_iff_self_eq_zero.mp hd
  refine ⟨x+1, y+1, z+1, w, by omega, by omega, by omega, ?_⟩
  change (x+1)^3 + a = n at hx
  change (y+1)^3/2 + b = a at hy
  change (z+1)^3/3 + c = b at hz
  change 2^w+d=c at hw
  omega

/-- The next finite interval beyond the certified prefix. -/
def H1 : Prop := ∀ n : ℕ, 1000000 < n → n ≤ 1000000000 →
  ∃ x y z w : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x^3 + y^3/2 + z^3/3 + 2^w = n

/-- The unbounded part beyond one billion. -/
def H2 : Prop := ∀ n : ℕ, 1000000000 < n →
  ∃ x y z w : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x^3 + y^3/2 + z^3/3 + 2^w = n

theorem main : H1 → H2 → OMA.R_oeis_a343411_R1.H2 := by
  intro finite tail n _ lo
  by_cases small : n ≤ 1000000
  · exact throughMillion n lo small
  by_cases mid : n ≤ 1000000000
  · exact finite n (by omega) mid
  exact tail n (by omega)

end OMA.R_oeis_a343411_R1_H2_R1
