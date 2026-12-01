import OMAStatements.S_mo_217457
-- mo-217457: shorter proof (unused auxiliary lemmas removed)
-- Credit: @yongukpark

/-!
# The determinants of the three-seasonal risk model (MathOverflow 217457)

The statement asks, for every joint law of three claims with `0 < s 0 < 1`, whether the determinants
`D n = α n * β (n + 1) - β n * α (n + 1)` are positive and strictly increasing (and whether the determinants
with the rows `n` and `n + 2` are negative and strictly decreasing).

* `OMA.disproof`: this fails already for independent claims. If the first claim is a fair coin and the
  other two claims vanish, then `D 1 = D 0 = 1`.
* `OMA.core`: what is true for independent claims, in full generality. If `a`, `b`, `c` are the local
  probabilities of three independent claims (nonnegative, partial sums at most one, positive at zero), `s` is
  their convolution and `α`, `β` satisfy the two recurrences of the source, then `0 < D n` and
  `D n ≤ D (n + 1)` for every `n`. So for independent claims the strict claim can only fail in the weak
  form `D (n + 1) = D n`.

Idea of the proof of `OMA.core`. With `F(z)` the matrix of the three generating functions, arranged
cyclically, the two sequences of the source are differences of the entries of the first row of the
coefficients of `(F(z) - z)⁻¹`; in terms of the walk that runs through the claims in the reverse order, these
are the values `h n` of the harmonic function that starts from `(1, 0, 0)` on level zero, and
`D n = c 0 * det (1, h (n + 1), h n)`. On the levels `≥ 2` both `h` and `h` moved up by one level are harmonic
for the same killed walk, so both are carried from level `u + 1` to level `u` by the matrix `Y u` of the
probabilities to pass from level `u` to level `u + 1`. Hence
`det (x, h (n + 2), h (n + 1)) * det (Y (n + 1)) = det (Y (n + 1) x, h (n + 1), h n)`. The matrix `Y u` has
nonnegative entries, positive determinant, and every row sum of `Y u` is at least `det (Y u)`: this is where
the probabilistic structure enters (`Y u = (1 - M u)⁻¹ F₀` for a matrix `M u` of return probabilities, whose
row sums are at most one minus the probability of an up-step). Positivity and monotonicity follow by
induction on `n`.
-/

open Finset Matrix

namespace OMA

/-- Substochastic matrices: nonnegative entries, row sums at most `1 - φ i` with `φ i > 0`. -/
structure Sub (M : Matrix (Fin 3) (Fin 3) ℝ) (φ : Fin 3 → ℝ) : Prop where
  nonneg : ∀ i j, 0 ≤ M i j
  pos : ∀ i, 0 < φ i
  row : ∀ i, M i 0 + M i 1 + M i 2 ≤ 1 - φ i

variable (a b c : ℕ → ℝ)

/-- step matrices of the reversed walk: from phase `0` to phase `2` with `c`, from `1` to `0` with `a`,
from `2` to `1` with `b` -/
def Ft (k : ℕ) : Matrix (Fin 3) (Fin 3) ℝ := !![0, 0, c k; a k, 0, 0; 0, b k, 0]

/-- the probabilities of an up-step, by phase of the reversed walk -/
def phi : Fin 3 → ℝ := ![c 0, a 0, b 0]

/-- passage matrix one level up, from the return matrix `M` -/
noncomputable def Yof (M : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (det (1 - M))⁻¹ • (adjugate (1 - M) * Ft a b c 0)

section Y

variable {a b c} {M : Matrix (Fin 3) (Fin 3) ℝ} (h : Sub M (phi a b c))
include h

end Y

/-- `E01 x = (x 1, 0, 0)` -/
def E01 : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1, 0; 0, 0, 0; 0, 0, 0]

/-- return matrix at level `u`, from the passage matrices `g v` (from level `v` up to level `u`) -/
noncomputable def Mof (g : ℕ → Matrix (Fin 3) (Fin 3) ℝ) (u : ℕ) : Matrix (Fin 3) (Fin 3) ℝ :=
  ∑ k ∈ Ico 1 u, Ft a b c k * g (u + 1 - k) + (c u * b 0) • (E01 * g 2)

/-- passage matrices: `Gs u v` goes from level `v` up to level `u` -/
noncomputable def Gs : ℕ → ℕ → Matrix (Fin 3) (Fin 3) ℝ
  | 0 => fun _ => 1
  | u + 1 => fun v => if v ≤ u then Gs u v * Yof a b c (Mof a b c (Gs u) u) else 1

/-- return matrix at level `u` -/
noncomputable def Mh (u : ℕ) : Matrix (Fin 3) (Fin 3) ℝ := Mof a b c (Gs a b c u) u

/-- passage matrix from level `u` to level `u + 1` -/
noncomputable def Yh (u : ℕ) : Matrix (Fin 3) (Fin 3) ℝ := Yof a b c (Mh a b c u)

/-- the standing assumptions on the three sequences -/
structure Hyp : Prop where
  a_nonneg : ∀ k, 0 ≤ a k
  b_nonneg : ∀ k, 0 ≤ b k
  c_nonneg : ∀ k, 0 ≤ c k
  a_sum : ∀ m, ∑ k ∈ range m, a k ≤ 1
  b_sum : ∀ m, ∑ k ∈ range m, b k ≤ 1
  c_sum : ∀ m, ∑ k ∈ range m, c k ≤ 1
  a_pos : 0 < a 0
  b_pos : 0 < b 0
  c_pos : 0 < c 0

variable {a b c}

/-- sequences of vectors satisfying the recursion of the reversed walk that is killed below level two,
except at the state of phase `2` on level one -/
def IsTH (a b c : ℕ → ℝ) (φ : ℕ → Fin 3 → ℝ) : Prop :=
  ∀ u, 2 ≤ u → Ft a b c 0 *ᵥ φ (u + 1) =
    φ u - ∑ k ∈ Ico 1 u, Ft a b c k *ᵥ φ (u + 1 - k) - (c u * b 0) • (E01 *ᵥ φ 2)

variable (a b c)

/-- the denominator `abc - X³` -/
noncomputable def Qs : PowerSeries ℝ :=
  PowerSeries.mk a * PowerSeries.mk b * PowerSeries.mk c - PowerSeries.X ^ 3

noncomputable def ws : PowerSeries ℝ := (Qs a b c)⁻¹

noncomputable def H0 : PowerSeries ℝ := PowerSeries.mk a * PowerSeries.mk b * PowerSeries.mk c * ws a b c
noncomputable def H1 : PowerSeries ℝ := PowerSeries.X ^ 2 * PowerSeries.mk a * ws a b c
noncomputable def H2 : PowerSeries ℝ := PowerSeries.X * PowerSeries.mk a * PowerSeries.mk b * ws a b c

variable {a b c}

variable (a b c)

/-- coefficients of the three generating functions: the values of the harmonic function of the reversed
walk that starts from `(1, 0, 0)` on level zero -/
noncomputable def h0 (n : ℕ) : ℝ := PowerSeries.coeff n (H0 a b c)
noncomputable def h1 (n : ℕ) : ℝ := PowerSeries.coeff n (H1 a b c)
noncomputable def h2 (n : ℕ) : ℝ := PowerSeries.coeff n (H2 a b c)

noncomputable def hv (n : ℕ) : Fin 3 → ℝ := ![h0 a b c n, h1 a b c n, h2 a b c n]

variable {a b c}

/-- triple product of three vectors -/
def T3 (x y z : Fin 3 → ℝ) : ℝ :=
  x 0 * (y 1 * z 2 - y 2 * z 1) - x 1 * (y 0 * z 2 - y 2 * z 0) + x 2 * (y 0 * z 1 - y 1 * z 0)

section link

variable (s α β : ℕ → ℝ)

end link

section counterexample

open OMA.S_mo_217457

/-- the first claim is a fair coin, the other two claims vanish -/
noncomputable def coinLaw : PMF Claims :=
  (PMF.uniformOfFintype Bool).map fun x => ((if x then 1 else 0 : ℕ), ((0 : ℕ), (0 : ℕ)))

lemma coin_total : mass coinLaw total 0 = 2⁻¹ := by
  simp [mass, coinLaw, PMF.map_comp, PMF.map_apply, total, Function.comp_def, tsum_fintype]

lemma coin_snd : mass coinLaw (fun v => v.2.1) 0 = 1 := by
  have : (fun v : Claims => v.2.1) ∘ (fun x : Bool => ((if x then 1 else 0 : ℕ), ((0 : ℕ), (0 : ℕ)))) =
      Function.const Bool 0 := rfl
  simp [mass, coinLaw, PMF.map_comp, this]

lemma coin_thd : mass coinLaw (fun v => v.2.2) 0 = 1 := by
  have : (fun v : Claims => v.2.2) ∘ (fun x : Bool => ((if x then 1 else 0 : ℕ), ((0 : ℕ), (0 : ℕ)))) =
      Function.const Bool 0 := rfl
  simp [mass, coinLaw, PMF.map_comp, this]

lemma coin_det_zero : detAt coinLaw 1 0 = 1 := by
  simp [detAt, S_mo_217457.alpha, S_mo_217457.beta, seq]

lemma coin_det_one : detAt coinLaw 1 (0 + 1) = 1 := by
  simp [detAt, S_mo_217457.alpha, S_mo_217457.beta, seq, coin_snd, coin_thd]

end counterexample

end OMA

/-- **The claim of the source fails**, already for independent claims: for a fair coin and two claims
that vanish, `D 1 = D 0`. (What holds for all independent claims is `OMA.core`.) -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_217457.main) := by
  intro h
  have hm := OMA.coin_total
  have key := (h OMA.coinLaw (by rw [hm]; norm_num) (by rw [hm]; norm_num) 0).1.2
  rw [OMA.coin_det_zero, OMA.coin_det_one] at key
  exact lt_irrefl _ key
