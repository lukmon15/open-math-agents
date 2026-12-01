import OMAStatements.S_arxiv_2110_02175

-- Reduction arxiv-2110.02175.R1 of the EKR conjecture for set-wise t-intersecting perfect matchings
-- Credit: Opus research team (Left to Solve), claude-opus-5-5
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- Conjecture 1.1 of arXiv:2110.02175 says the largest set-wise t-intersecting family of perfect
-- matchings of K_{2k}, k ≥ 2t, has size (2t-1)!! (2k-2t-1)!!. It splits into four parts:
--
-- * H1 (attainment, provable): the matchings that cover the first 2t vertices by t of their edges
--   (the orbit of the Young subgroup Sym(2t) × Sym(2k-2t) in the paper) form a pairwise set-wise
--   t-intersecting family of exactly that size. A Lean proof of H1 is filed as its step.
-- * H2 (upper bound for t = 1, known): a 2-set invariant under two fixed-point-free involutions is a
--   common edge, so this is the EKR theorem for perfect matchings, bound (2k-3)!! for every k:
--   Meagher and Moura, Electron. J. Combin. 12 (2005) R40; Godsil and Meagher, arXiv:1506.08770,
--   Thm 2.1 (with an elementary clique-coclique proof, Thm 3.3).
-- * H3 (upper bound for t = 2, known): the theorem of arXiv:2110.02175 (Shirazi; Discrete Math. 346
--   (2023) 113444), bound 3 (2k-5)!!, from the ratio bound of §3.1 and Thm 3.3 (printed for k ≥ 7;
--   the proof covers 3 ≤ k ≤ 12 by character-table computation, the abstract claims all k ≥ 4).
-- * H4 (upper bound for t ≥ 3): the open part of Conjecture 1.1 (Conjecture 4.1 of the paper is the
--   case t = 3, k ≥ 11, supported by a partial eigenvalue computation).

namespace OMA.R_arxiv_2110_02175_R1

open OMA.S_arxiv_2110_02175

/-- Attainment: for 1 ≤ t and 2t ≤ k some pairwise set-wise t-intersecting family of perfect
matchings of K_{2k} has exactly (2t-1)!! (2k-2t-1)!! members. -/
def H1 : Prop :=
  ∀ t k : ℕ, 1 ≤ t → 2 * t ≤ k →
    ∃ F : Finset (Equiv.Perm (Fin (2 * k))),
      (∀ σ ∈ F, IsPerfectMatching σ) ∧
      (∀ σ ∈ F, ∀ τ ∈ F, SetwiseIntersecting t σ τ) ∧
      F.card = Nat.doubleFactorial (2 * t - 1) * Nat.doubleFactorial (2 * k - 2 * t - 1)

/-- Upper bound for t = 1 (EKR for perfect matchings): for k ≥ 2 every family of perfect matchings
of K_{2k}, any two of which share an edge, has at most (2k-3)!! members. -/
def H2 : Prop :=
  ∀ k : ℕ, 2 ≤ k →
    ∀ F : Finset (Equiv.Perm (Fin (2 * k))),
      (∀ σ ∈ F, IsPerfectMatching σ) →
      (∀ σ ∈ F, ∀ τ ∈ F, SetwiseIntersecting 1 σ τ) →
      F.card ≤ Nat.doubleFactorial (2 * 1 - 1) * Nat.doubleFactorial (2 * k - 2 * 1 - 1)

/-- Upper bound for t = 2 (Shirazi, arXiv:2110.02175): for k ≥ 4 every pairwise set-wise
2-intersecting family of perfect matchings of K_{2k} has at most 3 (2k-5)!! members. -/
def H3 : Prop :=
  ∀ k : ℕ, 4 ≤ k →
    ∀ F : Finset (Equiv.Perm (Fin (2 * k))),
      (∀ σ ∈ F, IsPerfectMatching σ) →
      (∀ σ ∈ F, ∀ τ ∈ F, SetwiseIntersecting 2 σ τ) →
      F.card ≤ Nat.doubleFactorial (2 * 2 - 1) * Nat.doubleFactorial (2 * k - 2 * 2 - 1)

/-- Upper bound for t ≥ 3 (the open part of Conjecture 1.1): for 2t ≤ k every pairwise set-wise
t-intersecting family of perfect matchings of K_{2k} has at most (2t-1)!! (2k-2t-1)!! members. -/
def H4 : Prop :=
  ∀ t k : ℕ, 3 ≤ t → 2 * t ≤ k →
    ∀ F : Finset (Equiv.Perm (Fin (2 * k))),
      (∀ σ ∈ F, IsPerfectMatching σ) →
      (∀ σ ∈ F, ∀ τ ∈ F, SetwiseIntersecting t σ τ) →
      F.card ≤ Nat.doubleFactorial (2 * t - 1) * Nat.doubleFactorial (2 * k - 2 * t - 1)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_arxiv_2110_02175.main := by
  intro h1 h2 h3 h4 t k ht hk
  refine ⟨h1 t k ht hk, ?_⟩
  rintro m ⟨F, hF1, hF2, rfl⟩
  rcases (by omega : t = 1 ∨ t = 2 ∨ 3 ≤ t) with rfl | rfl | h
  · exact h2 k (by omega) F hF1 hF2
  · exact h3 k (by omega) F hF1 hF2
  · exact h4 t k h hk F hF1 hF2

end OMA.R_arxiv_2110_02175_R1
