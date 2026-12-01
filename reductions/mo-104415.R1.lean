import OMAStatements.S_mo_104415
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Tactic

/-!
# Counting coprime triangles by signed sparse triangles

The two steps separate counting an ordinary graph with vertex signs from
preparing that graph and passing its edge list to a word-RAM program.
-/

namespace OMA.R_mo_104415_R1

open OMA.S_mo_104415

lemma coeff_eq {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    (fun (a b : ℕ) => ∑ v ∈ (a.primeFactors ∩ b.primeFactors).powerset, (-1 : ℤ)^v.card) a b = if a.Coprime b then 1 else 0 := by
  dsimp only
  simp only [Finset.sum_powerset_neg_one_pow_card, ← Finset.disjoint_iff_inter_eq_empty,
    Nat.disjoint_primeFactors ha.ne' hb.ne']

lemma signedLiftCount_eq {n : ℕ} (w : Fin n → Fin n → ℕ) :
    let coeff := fun (a b : ℕ) => ∑ v ∈ (a.primeFactors ∩ b.primeFactors).powerset, (-1 : ℤ)^v.card
    (∑ t : Fin n × Fin n × Fin n,
        let i := t.1
        let j := t.2.1
        let k := t.2.2
        let a := w i j
        let b := w j k
        let c := w k i
        if i < j ∧ j < k ∧ 0 < a ∧ 0 < b ∧ 0 < c then coeff a b * coeff b c * coeff c a else 0) = (triangleCount w : ℤ) := by
  dsimp only
  unfold triangleCount
  rw [← Finset.sum_boole]
  apply Finset.sum_congr rfl
  rintro ⟨i,j,k⟩ _
  dsimp only
  by_cases he : i < j ∧ j < k ∧ 0 < w i j ∧ 0 < w j k ∧ 0 < w k i
  · obtain ⟨hij,hjk,ha,hb,hc⟩ := he
    simp only [hij,hjk,ha,hb,hc,true_and,if_true,coeff_eq ha hb,coeff_eq hb hc,coeff_eq hc ha]
    split_ifs <;> simp_all
  · simp only [if_neg he]
    split_ifs <;> tauto

/-- Signed sparse triangle counting. An even vertex label has sign +1 and an odd
label has sign -1. The edge list is oriented from smaller to larger labels. -/
def H1 : Prop :=
  ∀ B : ℕ, ∃ (p : List Instr) (b K : ℕ), ∀ (n : ℕ) (E : List (ℕ × ℕ)),
    (E.Nodup ∧ (∀ e ∈ E, e.1 < e.2 ∧ e.2 ≤ 4*E.length+1) ∧
      E.length^100 ≤ B*(n+2)^201) → ∃ t : ℕ,
    let data := n :: E.length :: E.flatMap (fun e => [e.1, e.2])
    let start : Config := ⟨0, fun _ => 0, fun a => data.getD a 0, false⟩
    let out := (step p (2^(b*((n+2).log2+1))))^[t] start
    t^100 ≤ K*(n+2)^299 ∧ out.halted = true ∧ out.reg 0 = (E.map (fun e => ((E.filter (fun f => f.1 = e.2 ∧ (e.1,f.2) ∈ E)).map
        (fun f => (-1 : ℤ)^(e.1+e.2+f.2))).sum)).sum.toNat

/-- Construct the sparse signed edge list and pass it to any supplied program.
The constructed graph is independent of the program. Its signed sum must equal
the inclusion-exclusion expansion over pairs of incident weights. -/
def H2 : Prop :=
  ∀ C : ℕ, ∃ (B : ℕ) (build : (n : ℕ) → (Fin n → Fin n → ℕ) → List (ℕ × ℕ)),
    (∀ n w, ValidInput C w →
      let E := build n w
      let coeff := fun (a b : ℕ) => ∑ v ∈ (a.primeFactors ∩ b.primeFactors).powerset, (-1 : ℤ)^v.card
      (E.Nodup ∧ (∀ e ∈ E, e.1 < e.2 ∧ e.2 ≤ 4*E.length+1) ∧
      E.length^100 ≤ B*(n+2)^201) ∧
      (E.map (fun e => ((E.filter (fun f => f.1 = e.2 ∧ (e.1,f.2) ∈ E)).map
        (fun f => (-1 : ℤ)^(e.1+e.2+f.2))).sum)).sum = (∑ t : Fin n × Fin n × Fin n,
        let i := t.1
        let j := t.2.1
        let k := t.2.2
        let a := w i j
        let b := w j k
        let c := w k i
        if i < j ∧ j < k ∧ 0 < a ∧ 0 < b ∧ 0 < c then coeff a b * coeff b c * coeff c a else 0)) ∧
    ∀ (p : List Instr) (b : ℕ), ∃ (q : List Instr) (d A : ℕ), C+4 ≤ d ∧
      ∀ n w, ValidInput C w → ∀ t : ℕ,
      let E := build n w
      let data := n :: E.length :: E.flatMap (fun e => [e.1, e.2])
      let start : Config := ⟨0, fun _ => 0, fun a => data.getD a 0, false⟩
      let out := (step p (2^(b*((n+2).log2+1))))^[t] start
      out.halted = true → ∃ u, u^100 ≤ A*((n+2)^299+t^100) ∧
        (run q d n w u).halted = true ∧ (run q d n w u).reg 0 = out.reg 0

theorem main : H1 → H2 → type_of% @OMA.S_mo_104415.main := by
  intro hcount hbuild C
  obtain ⟨B, build, hg, hcompile⟩ := hbuild C
  obtain ⟨p, b, K, hp⟩ := hcount B
  obtain ⟨q, d, A, hd, hq⟩ := hcompile p b
  refine ⟨q, d, A*(1+K), 100, hd, by decide, ?_⟩
  intro n w hw
  obtain ⟨hsmall, heq⟩ := hg n w hw
  obtain ⟨t, ht, hstop, hscore⟩ := hp n (build n w) hsmall
  obtain ⟨u, hu, huStop, huScore⟩ := hq n w hw t hstop
  refine ⟨u, ?_, huStop, ?_⟩
  · calc
      u^100 ≤ A*((n+2)^299+t^100) := hu
      _ ≤ A*((n+2)^299+K*(n+2)^299) := Nat.mul_le_mul_left _ (Nat.add_le_add_left ht _)
      _ = A*(1+K)*(n+2)^(3*100-1) := by
        change A*((n+2)^299+K*(n+2)^299) = (A*(1+K))*(n+2)^299
        rw [Nat.mul_assoc, Nat.add_mul, Nat.one_mul]
  · rw [huScore,hscore,heq,signedLiftCount_eq,Int.toNat_natCast]

end OMA.R_mo_104415_R1
