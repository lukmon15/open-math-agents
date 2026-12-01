import OMAStatements.S_oeis_a364332

-- Reduction oeis-a364332.R1 of A364332: a(n) = f(prime(n)), where f(2) = 0 and for an odd prime p, f(p) = max{f(q)+1: q ranges over all prime factors of p-1}.
-- Credit: @minimumnz
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a364332_R1

open OMA.S_oeis_a364332 Finset

private theorem child_lt {p q : ℕ} (hp : 2 < p) (h : q ∈ (p-1).primeFactors) : q < p :=
  (Nat.le_of_dvd (by omega : 0 < p-1) (Nat.dvd_of_mem_primeFactors h)).trans_lt (by omega)

private theorem stable (p : ℕ) : ∀ k, p ≤ k → fAux k p = f p := by
  induction p using Nat.strong_induction_on with
  | h p ih =>
    intro k hk
    cases p with
    | zero => cases k <;> rfl
    | succ p =>
      obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      simp only [f, fAux]
      split
      · rfl
      · apply Finset.sup_congr rfl
        intro q hq
        have hlt := child_lt (by omega : 2 < p+1) hq
        rw [ih q hlt k (by omega), ih q hlt p (by omega)]

private theorem height_rec {p : ℕ} (hp : 2 < p) :
    f p = (p-1).primeFactors.sup (fun q => f q + 1) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
  simp only [f, fAux, if_neg (by omega : ¬ j+1 ≤ 2)]
  apply Finset.sup_congr rfl
  intro q hq
  rw [stable q j (by have := child_lt hp hq; omega)]
  rfl

private theorem exact_height_below {p : ℕ} (hp : p.Prime) (m : ℕ) (hm : m ≤ f p) :
    ∃ q, q.Prime ∧ q ≤ p ∧ f q = m := by
  induction p using Nat.strong_induction_on with
  | h p ih =>
    by_cases he : f p = m
    · exact ⟨p,hp,le_rfl,he⟩
    have hp2 : 2 < p := by
      have := hp.two_le
      by_contra h
      have heq : p = 2 := by omega
      subst p
      have hf : f 2 = 0 := by decide
      omega
    obtain ⟨q,hq,hbig⟩ := Finset.lt_sup_iff.mp (show m < (p-1).primeFactors.sup (fun q => f q+1) by
      rw [← height_rec hp2]; omega)
    obtain ⟨r,hr,hrq,hrm⟩ := ih q (child_lt hp2 hq) (Nat.prime_of_mem_primeFactors hq) (by omega)
    exact ⟨r,hr,hrq.trans (child_lt hp2 hq).le,hrm⟩

theorem every_height (m : ℕ) : ∃ p, p.Prime ∧ f p = m := by
  induction m with
  | zero => exact ⟨2, Nat.prime_two, by decide⟩
  | succ m ih =>
    obtain ⟨q,hq,he⟩ := ih
    obtain ⟨p,hp,hpgt,hmod⟩ := Nat.exists_prime_gt_modEq_one q hq.ne_zero
    have hp2 : 2 < p := by have := hq.two_le; omega
    have hd : q ∣ p-1 := (Nat.modEq_iff_dvd' (by omega : 1 ≤ p)).mp hmod.symm
    have hmem := Nat.mem_primeFactors.mpr ⟨hq,hd,(by omega : p-1 ≠ 0)⟩
    have hh : m+1 ≤ f p := by
      rw [height_rec hp2, ← he]
      exact Finset.le_sup (f := fun r => f r+1) hmem
    obtain ⟨r,hr,_,hh⟩ := exact_height_below hp _ hh
    exact ⟨r,hr,hh⟩

private theorem largest_mem {p : ℕ} (hp : 2 < p) :
    gpf (p-1) ∈ (p-1).primeFactors := by
  obtain ⟨q,hq,hd⟩ := Nat.exists_prime_and_dvd (by omega : p-1 ≠ 1)
  have h := Nat.mem_primeFactors.mpr ⟨hq,hd,(by omega : p-1 ≠ 0)⟩
  have hn : (p-1).primeFactors.Nonempty := ⟨_,h⟩
  obtain ⟨q,hq,he⟩ := Finset.sup_mem_of_nonempty (f := id) hn
  change q = gpf (p-1) at he
  rwa [← he]

private theorem steps_stable (p : ℕ) : ∀ k, p ≤ k → stepsAux k p = steps p := by
  induction p using Nat.strong_induction_on with
  | h p ih =>
    intro k hk
    cases p with
    | zero => cases k <;> rfl
    | succ p =>
      obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      simp only [steps, stepsAux]
      split
      · rfl
      · rename_i hgt
        have lt := child_lt (by omega : 2 < p+1) (largest_mem (by omega : 2 < p+1))
        rw [ih _ lt k (by omega), ih _ lt p (by omega)]

private theorem steps_rec {p : ℕ} (hp : 2 < p) : steps p = steps (gpf (p-1))+1 := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
  change stepsAux (j+1) (j+1) = _
  rw [stepsAux, if_neg (by omega : ¬ j+1 ≤ 2)]
  exact congrArg (·+1) (steps_stable _ j (Nat.le_of_lt_succ (child_lt hp (largest_mem hp))))

private theorem steps_le_height (p : ℕ) : steps p ≤ f p := by
  induction p using Nat.strong_induction_on with
  | h p ih =>
    by_cases hp : 2 < p
    · rw [height_rec hp, steps_rec hp]
      exact (Nat.add_le_add_right (ih _ (child_lt hp (largest_mem hp))) 1).trans
        (Finset.le_sup (f := fun r => f r+1) (largest_mem hp))
    · interval_cases p <;> decide

/-- If a smaller prime factor gives a longer subtree than the largest factor, a
smaller root should already reach one level beyond that subtree. -/
def H1 : Prop := ∀ p q : ℕ, p.Prime → 2 < p → q ∈ (p-1).primeFactors →
  f (gpf (p-1)) < f q → ∃ r < p, Nat.Prime r ∧ f q < f r

/-- If the greedy path at the largest factor is already shorter than the full
tree, a smaller root should attain one level beyond that factor's height. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → 2 < p → steps (gpf (p-1)) < f (gpf (p-1)) →
  ∃ r < p, Nat.Prime r ∧ f (gpf (p-1)) < f r

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a364332.main := by
  intro direct inherited m
  let S := {p : ℕ | p.Prime ∧ f p = m}
  have hS : S.Nonempty := every_height m
  let p := sInf S
  obtain ⟨hp, hm⟩ : p.Prime ∧ f p = m := Nat.sInf_mem hS
  have minimal {q : ℕ} (hq : q.Prime) (h : m ≤ f q) : p ≤ q := by
    obtain ⟨r,hr,hrq,hrm⟩ := exact_height_below hq m h
    exact (Nat.sInf_le (s := S) (show r ∈ S from ⟨hr,hrm⟩)).trans hrq
  have greedy : steps p = m := by
    by_cases small : p ≤ 2
    · have ep : p = 2 := by have := hp.two_le; omega
      rw [ep] at hm ⊢
      exact hm
    have hgt : 2 < p := by omega
    let g := gpf (p-1)
    have height : f p = f g + 1 := by
      rw [height_rec hgt]
      apply le_antisymm _ (Finset.le_sup (f := fun r => f r+1) (largest_mem hgt))
      by_contra! h
      obtain ⟨q,hq,heq⟩ := Finset.sup_mem_of_nonempty (f := fun r => f r+1)
        (show (p-1).primeFactors.Nonempty from ⟨_,largest_mem hgt⟩)
      change f q + 1 = (p-1).primeFactors.sup (fun r => f r+1) at heq
      change f g + 1 < (p-1).primeFactors.sup (fun r => f r+1) at h
      have hm' := heq.trans ((height_rec hgt).symm.trans hm)
      obtain ⟨v,hv,hvprime,hvf⟩ := direct p q hp hgt hq (show f g < f q by omega)
      exact (Nat.not_le_of_lt hv) (minimal hvprime (by omega))
    have correct : steps g = f g := by
      apply le_antisymm (steps_le_height g)
      by_contra! h
      obtain ⟨q,hq,hprime,hh⟩ := inherited p hp hgt h
      change f g < f q at hh
      exact (Nat.not_le_of_lt hq) (minimal hprime (by omega))
    rw [steps_rec hgt]
    exact (congrArg (· + 1) correct).trans (height.symm.trans hm)
  let G := {q : ℕ | q.Prime ∧ m ≤ steps q}
  have hG : G.Nonempty := ⟨p,hp,greedy.ge⟩
  change p = sInf G
  apply le_antisymm
  · obtain ⟨hq, hqsteps⟩ : (sInf G).Prime ∧ m ≤ steps (sInf G) := Nat.sInf_mem hG
    exact minimal hq (hqsteps.trans (steps_le_height _))
  · exact Nat.sInf_le (s := G) (show p ∈ G from ⟨hp,greedy.ge⟩)

end OMA.R_oeis_a364332_R1
