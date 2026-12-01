import OMAReductions.R_oeis_a302985_R1

/-!
A302985 asks for a representation of every integer greater than three.
The finite certificate records attainable integers as bits. Doubling
preserves the quadratic form since twice u² + 4v² equals (2v)² + 2u².
Consequently any least counterexample above the verified range must be odd.
-/

namespace OMA.R_oeis_a302985_R1_H2_R1

private def Representable (n : ℕ) : Prop :=
  ∃ x y u v : ℕ, 2^x + 3*2^y + u^2 + 2*v^2 = n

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

private def squares := sums (fun u => u^2) 1 1001
private def norms := sums (fun v => 2*v^2) squares 708
private def weighted := sums (fun y => 3*2^y) norms 19
private def totals := sums (fun x => 2^x) weighted 20

set_option maxRecDepth 16000 in
/-- Every bit from four through one million is set. -/
private lemma certificate :
    ((totals ||| 15) &&& (2^1000001-1)) = 2^1000001-1 := by decide +kernel

theorem throughMillion (n : ℕ) (lo : 3 < n) (hi : n ≤ 1000000) : Representable n := by
  have mask : (2^1000001-1 : ℕ).testBit n = true := by
    rw [Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
    omega
  have low : (15 : ℕ).testBit n = false := by
    simpa only [show (2:ℕ)^4-1=15 by decide, show ¬n<4 by omega, decide_false]
      using Nat.testBit_two_pow_sub_one 4 n
  have cert := congrArg (fun b : ℕ => b.testBit n) certificate
  change ((totals ||| 15) &&& (2^1000001-1)).testBit n = _ at cert
  simp only [Nat.testBit_and, Nat.testBit_or, mask, low, Bool.or_false, Bool.and_true] at cert
  obtain ⟨x, _, a, ha, hx⟩ := unpack (base := weighted) cert
  obtain ⟨y, _, b, hb, hy⟩ := unpack (base := norms) ha
  obtain ⟨v, _, c, hc, hv⟩ := unpack (base := squares) hb
  obtain ⟨u, _, d, hd, hu⟩ := unpack (base := 1) hc
  have hd0 := Nat.testBit_one_eq_true_iff_self_eq_zero.mp hd
  refine ⟨x, y, u, v, ?_⟩
  change 2^x+a=n at hx
  change 3*2^y+b=a at hy
  change 2*v^2+c=b at hv
  change u^2+d=c at hu
  omega

theorem double {n : ℕ} (h : Representable n) : Representable (2*n) := by
  obtain ⟨x,y,u,v,rfl⟩ := h
  exact ⟨x+1, y+1, 2*v, u, by ring⟩

/-- Every verified representation gives an infinite family. -/
theorem scaled (n j : ℕ) (lo : 3 < n) (hi : n ≤ 1000000) : Representable (2^j*n) := by
  induction j with
  | zero => simpa using throughMillion n lo hi
  | succ j ih => simpa only [pow_succ', Nat.mul_assoc] using double ih

/-- The next finite interval only requires odd inputs. -/
def H1 : Prop := ∀ n : ℕ, 1000000 < n → n ≤ 1000000000 → Odd n →
  ∃ x y u v : ℕ, 2^x + 3*2^y + u^2 + 2*v^2 = n

/-- The unbounded interval also only requires odd inputs. -/
def H2 : Prop := ∀ n : ℕ, 1000000000 < n → Odd n →
  ∃ x y u v : ℕ, 2^x + 3*2^y + u^2 + 2*v^2 = n

theorem main : H1 → H2 → OMA.R_oeis_a302985_R1.H2 := by
  intro finite tail n _ lo
  change Representable n
  suffices all : ∀ m, 3 < m → Representable m from all n lo
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm
    by_cases small : m ≤ 1000000
    · exact throughMillion m hm small
    rcases Nat.even_or_odd m with even | odd
    · obtain ⟨k, hk⟩ := even
      have rep := double (ih k (by omega) (by omega))
      simpa only [show 2*k=m by omega] using rep
    · by_cases mid : m ≤ 1000000000
      · exact finite m (by omega) mid odd
      · exact tail m (by omega) odd

end OMA.R_oeis_a302985_R1_H2_R1
