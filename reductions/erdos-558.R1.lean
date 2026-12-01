import OMAStatements.S_erdos_558

/-!
# erdos-558: existence of the multicolour bipartite Ramsey numbers, plus the three asymptotic claims

The target is a conjunction of four claims about `R k s t = R_k(K_{s,t})`. The split follows it:

* `H1`: for `k, s, t ≥ 1` the number `R k s t` really forces a monochromatic `K_{s,t}`, i.e. the set of forcing
  sizes is nonempty. This is the finite (bipartite) Ramsey theorem; it is proved here by a double pigeonhole:
  with `a = k·s` left vertices every right vertex sees `s` left vertices in one colour, and with more than
  `(t-1)·k·2^a` right vertices `t` of them pick the same colour and the same `s`-set.
* `H2`: `R_k(K_{2,2}) ~ k²` (Chung–Graham).
* `H3`: `R_k(K_{3,3}) ~ k³` (Alon–Rónyai–Szabó).
* `H4`: `R_k(K_{s,t}) = Θ(k^t)` for `s ≥ (t-1)! + 1` (Alon–Rónyai–Szabó / Kollár–Rónyai–Szabó norm graphs).
-/

-- Credit: @dogaozden

namespace OMA.R_erdos_558_R1

open Filter Asymptotics OMA.S_erdos_558

/-- Finite bipartite Ramsey theorem: `R k s t` forces a monochromatic `K_{s,t}`. -/
def H1 : Prop :=
  ∀ k s t : ℕ, 1 ≤ k → 1 ≤ s → 1 ≤ t → Forces k s t (R k s t)

/-- `R_k(K_{2,2}) ~ k²`. -/
def H2 : Prop :=
  (fun k : ℕ => (R k 2 2 : ℝ)) ~[atTop] (fun k : ℕ => (k : ℝ) ^ 2)

/-- `R_k(K_{3,3}) ~ k³`. -/
def H3 : Prop :=
  (fun k : ℕ => (R k 3 3 : ℝ)) ~[atTop] (fun k : ℕ => (k : ℝ) ^ 3)

/-- `R_k(K_{s,t}) = Θ(k^t)` when `s ≥ (t-1)! + 1`. -/
def H4 : Prop :=
  ∀ s t : ℕ, 1 ≤ t → (t - 1).factorial + 1 ≤ s →
    (fun k : ℕ => (R k s t : ℝ)) =Θ[atTop] (fun k : ℕ => (k : ℝ) ^ t)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_erdos_558.main :=
  fun h1 h2 h3 h4 => ⟨h1, h2, h3, h4⟩

end OMA.R_erdos_558_R1
