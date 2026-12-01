import Mathlib.Algebra.Algebra.Rat
import Mathlib.Computability.TuringMachine.Computable
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Bits
import Mathlib.FieldTheory.Minpoly.Basic

/-!
# How to test if the power of some algebraic number is the rational combination of two specific algebraic numbers?

Source: https://mathoverflow.net/questions/188290

The input consists of the three minimal polynomials over `ℚ` of the specified algebraic
numbers in `ℂ`, together with their common strict degree bound `m`. The input encoding
uses dense rational coefficients and self-delimiting binary integers. Polynomial time
is measured in the length of this encoding using Mathlib's multitape Turing machines.

The output describes all positive exponents as a finite list of individual exponents
and a finite list of arithmetic progressions, as allowed by the author's clarification.
The same machine must work for every triple and degree bound.
-/

namespace OMA.S_mo_188290

/-- Binary digits preceded by their unary length and a delimiter. -/
def encodeNat (n : ℕ) : List Bool :=
  List.replicate n.bits.length true ++ [false] ++ n.bits

/-- The numerator sign, absolute numerator, and positive denominator. -/
def encodeRat (q : ℚ) : List Bool :=
  [decide (q.num < 0)] ++ encodeNat q.num.natAbs ++ encodeNat q.den

/-- A coefficient count followed by the coefficients in ascending degree order. -/
noncomputable def encodePolynomial (p : Polynomial ℚ) : List Bool :=
  let count := p.natDegree + 1
  encodeNat count ++ (List.range count).flatMap (fun i => encodeRat (p.coeff i))

/-- The strict degree bound and the three ordered minimal polynomials. -/
abbrev PolynomialData := ℕ × Polynomial ℚ × Polynomial ℚ × Polynomial ℚ

/-- An algebraic number whose minimal polynomial has degree strictly below the bound. -/
def HasDegreeBound (m : ℕ) (z : ℂ) : Prop :=
  IsIntegral ℚ z ∧ (minpoly ℚ z).natDegree < m

/-- The input promise that the polynomials describe a triple of the stated degrees. -/
def IsValidInput (data : PolynomialData) : Prop :=
  ∃ α β γ : ℂ, HasDegreeBound data.1 α ∧ HasDegreeBound data.1 β ∧ HasDegreeBound data.1 γ ∧
    data.2 = (minpoly ℚ α, minpoly ℚ β, minpoly ℚ γ)

abbrev Input := {data : PolynomialData // IsValidInput data}

/-- Produce the input data from any admissible triple. -/
noncomputable def inputOf (m : ℕ) {α β γ : ℂ}
    (ha : HasDegreeBound m α) (hb : HasDegreeBound m β) (hc : HasDegreeBound m γ) : Input :=
  ⟨(m, minpoly ℚ α, minpoly ℚ β, minpoly ℚ γ), ⟨α, β, γ, ha, hb, hc, rfl⟩⟩

noncomputable def encodeInput (input : Input) : List Bool :=
  let (m, p, q, r) := input.val
  encodeNat m ++ encodePolynomial p ++ encodePolynomial q ++ encodePolynomial r

/-- Individual exponents and arithmetic progressions given by start and step. -/
abbrev Output := List ℕ × List (ℕ × ℕ)

def encodeOutput : Output → List Bool
  | (points, progressions) =>
      encodeNat points.length ++ points.flatMap encodeNat ++
      encodeNat progressions.length ++
      progressions.flatMap (fun (start, step) => encodeNat start ++ encodeNat step)

/-- Membership among the positive exponents represented by the output. -/
def Output.Contains (out : Output) (n : ℕ) : Prop :=
  0 < n ∧ (n ∈ out.1 ∨ ∃ start step : ℕ,
    (start, step) ∈ out.2 ∧ 0 < step ∧ ∃ k : ℕ, n = start + k * step)

theorem main :
    ∃ solve : Input → Output,
      (∃ machine : Turing.TM2ComputableInPolyTime encodeInput encodeOutput solve,
        ∀ k : machine.tm.K, Finite (machine.tm.Γ k)) ∧
      ∀ (m : ℕ) (α β γ : ℂ) (ha : HasDegreeBound m α) (hb : HasDegreeBound m β)
        (hc : HasDegreeBound m γ),
        ∀ n : ℕ,
          (solve (inputOf m ha hb hc)).Contains n ↔
            0 < n ∧ ∃ r s : ℚ, α ^ n = (r : ℂ) * β + (s : ℂ) * γ := by sorry

end OMA.S_mo_188290
