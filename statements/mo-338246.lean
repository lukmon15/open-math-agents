import Mathlib

/-!
MathOverflow 338246, Conjecture 1.
https://mathoverflow.net/questions/338246/complexity-of-representations-of-sets-using-elementary-functions

The source asks whether a single-variable arithmetic expression formed from
0, 1, addition, multiplication, and exponentiation can enumerate the primes
with finitely many extra values. A nullary expression has singleton image.
-/

namespace OMA.S_mo_338246

inductive Expr where
  | zero
  | one
  | input
  | add (a b : Expr)
  | mul (a b : Expr)
  | pow (a b : Expr)

def Expr.eval (e : Expr) (n : ℕ) : ℕ :=
  match e with
  | .zero => 0
  | .one => 1
  | .input => n
  | .add a b => a.eval n + b.eval n
  | .mul a b => a.eval n * b.eval n
  | .pow a b => a.eval n ^ b.eval n

theorem main :
    ¬ ∃ e : Expr, ∃ extras : Set ℕ,
      extras.Finite ∧ Set.range e.eval = {p : ℕ | p.Prime} ∪ extras := by
  sorry

end OMA.S_mo_338246
