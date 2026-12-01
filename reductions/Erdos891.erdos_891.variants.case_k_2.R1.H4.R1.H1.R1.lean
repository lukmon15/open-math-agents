import OMAReductions.R_Erdos891_erdos_891_variants_case_k_2_R1_H4_R1

/-! Positive offsets from common odd exponents. The offsets M+1, M+2,
and M+3 belong to all three windows. M+4 applies only to the first two.
The last case uses the previously checked classA of @rickmanelius, PR #38146. -/
namespace OMA.R_Erdos891_erdos_891_variants_case_k_2_R1_H4_R1_H1_R1
open Finset Filter
open scoped ArithmeticFunction.omega
open OMA.R_Erdos891_erdos_891_variants_case_k_2_R1_H4_R1

/-- An odd power plus one of an even base ≥4 has two distinct prime factors. -/
def H1 : Prop := ∀ u d : ℕ, 4 ≤ u → Even u → 3 ≤ d → Odd d →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p ∣ u^d+1 ∧ q ∣ u^d+1

/-- In the surviving exponents none of the three indicated gcds admits an
odd-power factorization. When the cube-free part is four only offset i=2 remains. -/
def H2 : Prop := ∀ᶠ M : ℕ in atTop, ∀ a b : ℕ, 0 < a → 0 < b → M = 2^a*3^b →
    b % 3 = 0 → a % 3 ≠ 1 →
    (∀ d : ℕ, 3 ≤ d → Odd d →
      ¬(d ∣ a-1 ∧ d ∣ b) ∧ ¬(d ∣ a ∧ d ∣ b-1) ∧ ¬(3*d ∣ a ∧ 3*d ∣ b)) →
    ∀ i : ℕ, i ≤ 2 → (a % 3 = 2 → i = 2) →
      ∃ m ∈ Ico (M-i) (M-i+6), 3 ≤ ω m

lemma omega_mono_for_window {m n : ℕ} (hn : n ≠ 0) (h : m ∣ n) : ω m ≤ ω n := by
  have eq (x : ℕ) : ω x = x.primeFactors.card := by
    rw [ArithmeticFunction.cardDistinctFactors_apply,Nat.primeFactors,List.card_toFinset]
  rw [eq,eq]
  exact Finset.card_le_card (Nat.primeFactors_mono h hn)

private lemma shared {a b d : ℕ} (ha : 0 < a) (hb : 0 < b) (da : d ∣ a) (db : d ∣ b) :
    ∃ u : ℕ, 0 < u ∧ 6 ∣ u ∧ 2^a*3^b = u^d := by
  obtain ⟨A,rfl⟩ := da
  obtain ⟨B,rfl⟩ := db
  obtain _ | x := A
  · simp at ha
  obtain _ | y := B
  · simp at hb
  refine ⟨2^(x+1)*3^(y+1),by positivity,⟨2^x*3^y,by rw [pow_succ,pow_succ 3];ring⟩,?_⟩
  rw [mul_pow,←pow_mul,←pow_mul,Nat.mul_comm d (x+1),Nat.mul_comm d (y+1)]

private lemma scaled {u d c : ℕ} (power : H1) (hu : 0 < u) (six : 6 ∣ u)
    (dd : 3 ≤ d) (odd : Odd d) (cp : c.Prime) (c6 : c ∣ 6) :
    3 ≤ ω (c*(u^d+1)) := by
  have size := Nat.le_of_dvd hu six
  obtain ⟨p,q,hp,hq,diff,hpn,hqn⟩ := power u d (by omega)
    (even_iff_two_dvd.mpr ((by decide : 2 ∣ 6).trans six)) dd odd
  have nod : ¬c ∣ u^d+1 := by
    intro h
    have dv := (c6.trans six).trans (dvd_pow_self u (by omega : d ≠ 0))
    exact cp.not_dvd_one ((Nat.dvd_add_iff_right dv).mpr h)
  have nz : c*(u^d+1) ≠ 0 := Nat.mul_ne_zero cp.ne_zero (by omega)
  exact three_le_omega nz cp hp hq (fun e => nod (e ▸ hpn)) (fun e => nod (e ▸ hqn))
    diff (dvd_mul_right _ _) (dvd_mul_of_dvd_right hpn _) (dvd_mul_of_dvd_right hqn _)

private lemma nested {u d : ℕ} (power : H1) (hu : 0 < u) (six : 6 ∣ u)
    (dd : 3 ≤ d) (odd : Odd d) : 3 ≤ ω (u^(3*d)+1) := by
  have large := Nat.le_of_dvd hu six
  obtain ⟨p,q,hp,hq,neq,pd,qd⟩ := power u d (by omega)
    (even_iff_two_dvd.mpr ((by decide : 2 ∣ 6).trans six)) dd odd
  let t := u^d
  have big : 2 ≤ t := (show 2 ≤ u by omega).trans (Nat.le_self_pow (by omega) u)
  have tr : 3 ∣ t := ((by decide : 3 ∣ 6).trans six).trans (dvd_pow_self u (by omega))
  obtain ⟨s,hs⟩ : ∃ s, t=s+2 := ⟨t-2,by omega⟩
  have eq : u^(3*d)+1 = (t+1)*(s*(s+3)+3) := by
    rw [Nat.mul_comm 3 d,pow_mul,show u^d=t from rfl,hs]
    ring
  have pos : 2 ≤ s*(s+3)+3 := by omega
  obtain ⟨r,hr,rd⟩ := Nat.exists_prime_and_dvd (by omega : s*(s+3)+3 ≠ 1)
  have rn : ¬r ∣ t+1 := by
    intro h
    have h' : r ∣ s+3 := by simpa [hs,Nat.add_assoc] using h
    have r3 : r ∣ 3 := (Nat.dvd_add_iff_right (dvd_mul_of_dvd_right h' s)).mpr rd
    have er := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_three).mp r3
    subst r
    omega
  rw [eq]
  exact three_le_omega (by positivity) hp hq hr neq (fun e => rn (e ▸ pd))
    (fun e => rn (e ▸ qd)) (dvd_mul_of_dvd_left pd _) (dvd_mul_of_dvd_left qd _)
    (dvd_mul_of_dvd_right rd _)

theorem main : H1 → H2 → OMA.R_Erdos891_erdos_891_variants_case_k_2_R1_H4_R1.H1 := by
  intro power residual
  filter_upwards [residual,eventually_ge_atTop 4000] with M rest big a b ha hb rep bmod amod i hi
  have al : 1 < a := by omega
  have bl : 1 < b := by omega
  have covers (c : ℕ) (hc : c ≤ 3) : M+c ∈ Ico (M-i) (M-i+6) := by rw [mem_Ico]; omega
  by_cases one : ∃ d : ℕ, 3 ≤ d ∧ Odd d ∧ d ∣ a-1 ∧ d ∣ b
  · obtain ⟨d,dd,odd,da,db⟩ := one
    obtain ⟨u,hu,six,e⟩ := shared (by omega : 0 < a-1) hb da db
    have base : M=2*u^d := by
      rw [rep,show a=(a-1)+1 by omega,pow_succ,←e]
      ring
    exact ⟨M+2,covers 2 (by decide),by rw [base,show 2*u^d+2=2*(u^d+1) by ring];exact scaled power hu six dd odd Nat.prime_two (by decide)⟩
  by_cases three : ∃ d : ℕ, 3 ≤ d ∧ Odd d ∧ d ∣ a ∧ d ∣ b-1
  · obtain ⟨d,dd,odd,da,db⟩ := three
    obtain ⟨u,hu,six,e⟩ := shared ha (by omega : 0 < b-1) da db
    have base : M=3*u^d := by
      rw [rep,show b=(b-1)+1 by omega,pow_succ,←e]
      ring
    exact ⟨M+3,covers 3 (by decide),by rw [base,show 3*u^d+3=3*(u^d+1) by ring];exact scaled power hu six dd odd Nat.prime_three (by decide)⟩
  by_cases cube : ∃ d : ℕ, 3 ≤ d ∧ Odd d ∧ 3*d ∣ a ∧ 3*d ∣ b
  · obtain ⟨d,dd,odd,da,db⟩ := cube
    obtain ⟨u,hu,six,e⟩ := shared ha hb da db
    exact ⟨M+1,covers 1 (by decide),by rw [rep,e]; exact nested power hu six dd odd⟩
  by_cases front : a % 3 = 2 ∧ i < 2
  · let K := 2^(a-1)*3^b
    have eq : M=K*2 := by
      rw [rep,show a=(a-1)+1 by omega,pow_succ]
      dsimp [K]
      ring
    have old : 3 ≤ ω (K+2) := classA (by omega : (a-1)%3=1) bmod hb (by omega)
    refine ⟨M+4,by rw [mem_Ico]; omega, old.trans (omega_mono_for_window (by omega) ?_)⟩
    exact ⟨2,by omega⟩
  apply rest a b ha hb rep bmod amod _ i hi (by omega)
  intro d dd od
  exact ⟨fun h => one ⟨d,dd,od,h⟩,fun h => three ⟨d,dd,od,h⟩,fun h => cube ⟨d,dd,od,h⟩⟩

end OMA.R_Erdos891_erdos_891_variants_case_k_2_R1_H4_R1_H1_R1
