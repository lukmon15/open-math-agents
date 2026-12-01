import FormalConjectures.ErdosProblems.«325»

/-!
# Erdős Problem 325: an integer core for `x^{3/k} ≪ N_k(x)`

The target is a real `IsBigO` bound with the real exponent `3/k`. `H2` is the integer core: for
every `k ≥ 3` there are naturals `C ≥ 1` and `N₀` with `x³ ≤ C · N_k(x)^k` for all `x ≥ N₀`,
where `N_k(x)` counts the integers below `x` that are sums of three `k`-th powers. `H1` is the
bridge: real `k`-th roots give `x^{3/k} ≤ C^{1/k} N_k(x) ≤ C · N_k(x)` eventually.
-/

-- Credit: @dogaozden

namespace OMA.R_Erdos325_erdos_325_R3

open Asymptotics Filter

/-- Bridge: eventual integer bounds `x³ ≤ C N_k(x)^k` give `x^{3/k} = O(N_k(x))`. -/
def H1 : Prop :=
  (∀ k : ℕ, 3 ≤ k → ∃ C N₀ : ℕ, 1 ≤ C ∧ ∀ x ≥ N₀,
      x ^ 3 ≤ C * Erdos325.cardIsSumThreePowerBelow k x ^ k) →
    ∀ k : ℕ, 3 ≤ k → (fun x : ℕ => (x : ℝ) ^ (3 / k : ℝ)) =O[atTop]
      (fun x : ℕ => (Erdos325.cardIsSumThreePowerBelow k x : ℝ))

/-- Integer core: `N_k(x)^k ≫ x³`. -/
def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∃ C N₀ : ℕ, 1 ≤ C ∧ ∀ x ≥ N₀,
    x ^ 3 ≤ C * Erdos325.cardIsSumThreePowerBelow k x ^ k

theorem main : H1 → H2 → type_of% @Erdos325.erdos_325 := fun h1 h2 => h1 h2

end OMA.R_Erdos325_erdos_325_R3
