import OMAStatements.S_arxiv_2205_12017

-- Reduction arxiv-2205.12017.R1 of Weak Sequenceability in Cyclic Groups
-- Credit: @shunendo181-boop
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
Proved here: sets with at most two elements. Any ordering works: the partial sums of `[a]` are
`0, a`, and those of `[a, b]` are `0, a, a + b`, which are distinct (apart from the allowed pair
`0, a + b`) because `a ≠ 0` and `b ≠ 0`.
The remaining sets are split by size: `H1` for exactly 3 elements, `H2` for 4 to 9 and `H3` for at
least 10.
-/

namespace OMA.R_arxiv_2205_12017_R1

open OMA.S_arxiv_2205_12017

/-- Sets with exactly 3 elements. -/
def H1 : Prop := ∀ (G : Type) [AddCommGroup G] [DecidableEq G] (A : Finset G), (0 : G) ∉ A →
  A.card = 3 → Sequenceable A

/-- Sets with 4 to 9 elements. -/
def H2 : Prop := ∀ (G : Type) [AddCommGroup G] [DecidableEq G] (A : Finset G), (0 : G) ∉ A →
  4 ≤ A.card → A.card ≤ 9 → Sequenceable A

/-- Sets with at least 10 elements. -/
def H3 : Prop := ∀ (G : Type) [AddCommGroup G] [DecidableEq G] (A : Finset G), (0 : G) ∉ A →
  10 ≤ A.card → Sequenceable A

/-- A list of at most two nonzero entries has the partial-sum property. -/
lemma short_list {G : Type} [AddCommGroup G] (l : List G) (hl : l.length ≤ 2)
    (h0 : ∀ x ∈ l, x ≠ 0) :
    ∀ i j : ℕ, i < j → j ≤ l.length → (l.take i).sum = (l.take j).sum → i = 0 ∧ j = l.length := by
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, t⟩⟩⟩
  · intro i j hij hj _
    simp at hj
    omega
  · intro i j hij hj _
    simp only [List.length_cons, List.length_nil] at hj ⊢
    omega
  · intro i j hij hj hs
    simp only [List.length_cons, List.length_nil] at hj ⊢
    have ha : a ≠ 0 := h0 a (by simp)
    have hb : b ≠ 0 := h0 b (by simp)
    interval_cases j <;> interval_cases i
    · simp at hs; exact absurd hs.symm ha
    · simp
    · simp at hs; exact absurd hs hb
  · simp at hl

lemma small {G : Type} [AddCommGroup G] [DecidableEq G] (A : Finset G) (h0 : (0 : G) ∉ A)
    (hA : A.card ≤ 2) : Sequenceable A :=
  ⟨A.toList, A.nodup_toList, Finset.toList_toFinset A,
    short_list _ (by simpa using hA) (fun x hx hx0 => h0 (hx0 ▸ Finset.mem_toList.mp hx))⟩

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_2205_12017.main := by
  intro h1 h2 h3 G _ _ A h0
  rcases Nat.lt_or_ge A.card 3 with h | h
  · exact small A h0 (by omega)
  rcases Nat.lt_or_ge A.card 4 with h4 | h4
  · exact h1 G A h0 (by omega)
  rcases Nat.lt_or_ge A.card 10 with h' | h'
  · exact h2 G A h0 h4 (by omega)
  · exact h3 G A h0 h'

end OMA.R_arxiv_2205_12017_R1
