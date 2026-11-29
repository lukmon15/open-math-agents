import TriangleInput

namespace GraphIsoResearch.TriangleInputPort

open Turing.TM2 Function

variable {I L R : Type} [DecidableEq I]
variable (input size : I) (loop next : L) (read : Option Bool → R) (bit : R → Bool) (idle : R)

def code : Stmt (fun _ : I => Bool) L R :=
  .pop input (fun _ x => read x)
    (.branch bit
      (.push size (fun _ => true) (.load (fun _ => idle) (.goto (fun _ => loop))))
      (.load (fun _ => idle) (.goto (fun _ => next))))

def state (l : L) (s : I → List Bool) : Cfg (fun _ : I => Bool) L R := ⟨some l,idle,s⟩

def bank (base : I → List Bool) (bits : List Bool) (n : ℕ) : I → List Bool :=
  update (update base input bits) size (List.replicate n true)

variable (p : L → Stmt (fun _ : I => Bool) L R)
variable (install : p loop = code input size loop next read bit idle)
variable (separate : input ≠ size) (valid : ∀ b, bit (read (some b)) = b)
include install separate valid

theorem run (base : I → List Bool) (bits : List Bool) (n k : ℕ) :
    (flip Option.bind (step p))^[n+1]
      (some (state idle loop (bank input size base (List.replicate n true ++ false::bits) k))) =
    some (state idle next (bank input size base bits (n+k))) := by
  induction n generalizing k with
  | zero =>
    change some (stepAux (p loop) _ _) = _
    rw [install]
    simp [code, stepAux, bank, state, update_of_ne separate, valid, ← update_comm separate, update_idem]
  | succ n ih =>
    rw [Nat.succ_add, Function.iterate_succ_apply]
    have one : step p (state idle loop (bank input size base
        (List.replicate (n+1) true ++ false::bits) k)) =
        some (state idle loop (bank input size base (List.replicate n true ++ false::bits) (k+1))) := by
      change some (stepAux (p loop) _ _) = _
      rw [install]
      simp [code, stepAux, bank, state, List.replicate_succ, update_of_ne separate, valid,
        ← update_comm separate, update_idem]
    change (flip Option.bind (step p))^[n+1] (step p (state idle loop (bank input size base
      (List.replicate (n+1) true ++ false::bits) k))) = _
    rw [one,ih]
    rw [Nat.succ_add, Nat.add_succ]

end GraphIsoResearch.TriangleInputPort
