import FormalConjectures.OEIS.«120424»

/-!
# Half-Fibonacci unit gaps and even predecessors

The finite-range hypothesis of @eltociear's first reduction asks for an index
strictly larger than 14 and at most 14 when M = 14. Here the strict finite
range ends at M < 14, witnessed by a(14) = 92 and a(15) = 91.

After the initial values, a unit gap must follow an even term y. If x is
the preceding term, the criterion becomes y = 2 f(x) + 2 or y + 2 = 2 f(x).
The equivalence below removes odd middle terms and the third sequence entry
from the remaining search. KoaOkano formalized this criterion.
-/
namespace HalfFibonacciGap
open OeisA120424

private theorem half_lower {x : ℕ} (hx : 3 ≤ x) : 2 ≤ f x := by
  unfold f
  split <;> omega

theorem lower_pair (n : ℕ) : 3 ≤ a (n+1) ∧ 3 ≤ a (n+2) := by
  induction n with
  | zero => decide
  | succ n ih =>
    refine ⟨ih.2,?_⟩
    change 3 ≤ f (a (n+2)) + f (a (n+1))
    have h := half_lower ih.1
    have k := half_lower ih.2
    omega

private theorem gap_test (x y : ℕ) (hx : 2≤f x) :
    (f y + f x = y+1 ∨ y=f y+f x+1) ↔
    y%2=0 ∧ (y=2*f x+2 ∨ y+2=2*f x) := by
  by_cases hy : y%2=0
  · have hf : f y = y/2 := if_pos hy
    rw [hf]
    omega
  · have hf : f y = y := if_neg hy
    rw [hf]
    omega

theorem affine_criterion {n : ℕ} (hn : 1 ≤ n) :
    (a (n+2) = a (n+1)+1 ∨ a (n+1) = a (n+2)+1) ↔
    a (n+1)%2=0 ∧ (a (n+1)=2*f (a n)+2 ∨ a (n+1)+2=2*f (a n)) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
  exact gap_test (a (k+1)) (a (k+2)) (half_lower (lower_pair k).1)

theorem old_endpoint : ¬ ∃ n : ℕ, 14<n ∧ n≤14 := by omega

end HalfFibonacciGap

namespace OMA.R_OeisA120424_conjecture2_R2
open OeisA120424

/-- The four known initial witnesses pass every bound strictly below the last witness. -/
def H1 : Prop := ∀ M : ℕ, M<14 → ∃ n : ℕ, M<n ∧ n≤14 ∧
  (a (n+1) = a n+1 ∨ a n = a (n+1)+1)

/-- Unbounded returns to the two affine equations with an even second coordinate. -/
def H2 : Prop := ∀ M : ℕ, 14≤M → ∃ n : ℕ, M≤n ∧ a (n+1)%2=0 ∧
  (a (n+1)=2*f (a n)+2 ∨ a (n+1)+2=2*f (a n))

theorem checked_initial : H1 := by
  intro M hM
  exact ⟨14,hM,le_rfl,by decide +kernel⟩

theorem main : H1 → H2 → type_of% @OeisA120424.conjecture2 := by
  intro h1 h2 hfin
  obtain ⟨M,hM⟩ := Set.Finite.bddAbove hfin
  by_cases h : M<14
  · obtain ⟨n,hn,_,hg⟩ := h1 M h
    exact (Nat.not_le_of_lt hn) (hM hg)
  · obtain ⟨n,hn,he,hg⟩ := h2 M (by omega)
    have hu := (HalfFibonacciGap.affine_criterion (n:=n) (by omega)).mpr ⟨he,hg⟩
    have hle : n+1≤M := hM (show n+1 ∈ {j : ℕ | a (j+1)=a j+1 ∨ a j=a (j+1)+1} from hu)
    omega

end OMA.R_OeisA120424_conjecture2_R2
