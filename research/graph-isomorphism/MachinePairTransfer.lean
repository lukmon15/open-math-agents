import MachinePairMap
import Encoding

/-! Caller-side stack transfer for the framed-pair controller. -/

namespace GraphIsoResearch.MachinePairTransfer

open Turing.TM2 Function

variable {K L S : Type} [DecidableEq K] {A : K → Type}

/-- Update two selected bank, leaving the caller's remaining stacks intact. -/
def place (src dst : K) (base : ∀ k, List (A k)) (xs : List (A src)) (ys : List (A dst)) :
    ∀ k, List (A k) :=
  update (update base src xs) dst ys

private theorem placed_src {src dst : K} (hne : src ≠ dst) (base : ∀ k, List (A k))
    (xs : List (A src)) (ys : List (A dst)) : place src dst base xs ys src = xs := by
  rw [place, update_of_ne hne, update_self]

private theorem placed_dst (src dst : K) (base : ∀ k, List (A k))
    (xs : List (A src)) (ys : List (A dst)) : place src dst base xs ys dst = ys :=
  update_self _ _ _

private theorem place_src {src dst : K} (hne : src ≠ dst) (base : ∀ k, List (A k))
    (xs xs' : List (A src)) (ys : List (A dst)) :
    update (place src dst base xs ys) src xs' = place src dst base xs' ys := by
  rw [place, place, ← update_comm hne, update_idem]

private theorem place_dst (src dst : K) (base : ∀ k, List (A k))
    (xs : List (A src)) (ys ys' : List (A dst)) :
    update (place src dst base xs ys) dst ys' = place src dst base xs ys' :=
  update_idem _ _ _

/-- The caller register is preserved, and the scratch bit register is empty
at every loop boundary. -/
def atLabel (label : L) (caller : S) (bank : ∀ k, List (A k)) : Cfg A L (S × Option Bool) :=
  ⟨some label, (caller, none), bank⟩

/-- A transfer can prefix each converted bit with one extra symbol, for example
to insert the `true` flag in a delimiter frame. -/
def word {dst : K} (encode : Bool → A dst) (flag : Option (A dst)) (b : Bool) : List (A dst) :=
  match flag with
  | none => [encode b]
  | some x => [x, encode b]

private def returnTo (label : L) : Stmt A L (S × Option Bool) :=
  .load (fun r => (r.1, none)) (.goto (fun _ => label))

private def emit (dst : K) (encode : Bool → A dst) (flag : Option (A dst))
    (loop : L) : Stmt A L (S × Option Bool) :=
  .push dst (fun r => encode (r.2.getD false))
    (match flag with
    | none => returnTo loop
    | some x => .push dst (fun _ => x) (returnTo loop))

/-- Move one symbol per step until the selected source stack is empty. -/
def code (src dst : K) (decode : A src → Bool) (encode : Bool → A dst) (flag : Option (A dst))
    (loop next : L) : Stmt A L (S × Option Bool) :=
  .pop src (fun r a => (r.1, a.map decode))
    (.branch (fun r => r.2.isNone) (.goto (fun _ => next)) (emit dst encode flag loop))

section Run

variable {src dst : K} (hne : src ≠ dst) (decode : A src → Bool) (encode : Bool → A dst)
variable (flag : Option (A dst)) (loop next : L) (program : L → Stmt A L (S × Option Bool))
variable (instruction : program loop = code src dst decode encode flag loop next)
include hne instruction

private theorem step_cons (caller : S) (base : ∀ k, List (A k)) (x : A src)
    (xs : List (A src)) (ys : List (A dst)) :
    step program (atLabel loop caller (place src dst base (x :: xs) ys)) =
      some (atLabel loop caller (place src dst base xs (word encode flag (decode x) ++ ys))) := by
  change some (stepAux (program loop) (caller, none) (place src dst base (x :: xs) ys)) = _
  rw [instruction]
  cases flag <;> simp [code, emit, returnTo, atLabel, word, stepAux,
    placed_src hne, placed_dst, place_src hne, place_dst]

private theorem step_nil (caller : S) (base : ∀ k, List (A k)) (ys : List (A dst)) :
    step program (atLabel loop caller (place src dst base [] ys)) =
      some (atLabel next caller (place src dst base [] ys)) := by
  change some (stepAux (program loop) (caller, none) (place src dst base [] ys)) = _
  rw [instruction]
  simp [code, atLabel, stepAux, placed_src hne, place_src hne]

/-- The caller's transfer uses one step per source symbol and one return step.
Every stack except source and destination, and the caller's register, is preserved. -/
theorem run (caller : S) (base : ∀ k, List (A k)) (xs : List (A src)) (ys : List (A dst)) :
    (flip Option.bind (step program))^[xs.length + 1]
        (some (atLabel loop caller (place src dst base xs ys))) =
      some (atLabel next caller (place src dst base []
        (xs.reverse.flatMap (fun a => word encode flag (decode a)) ++ ys))) := by
  induction xs generalizing ys with
  | nil =>
    change step program (atLabel loop caller (place src dst base [] ys)) = _
    exact step_nil hne decode encode flag loop next program instruction caller base ys
  | cons x xs ih =>
    rw [List.length_cons, Nat.add_succ, Function.iterate_succ_apply]
    change (flip Option.bind (step program))^[xs.length + 1]
      (step program (atLabel loop caller (place src dst base (x :: xs) ys))) = _
    rw [step_cons hne decode encode flag loop next program instruction, ih]
    simp [List.reverse_cons, List.append_assoc]

end Run

open OMA.S_wpc_graph_isomorphism_in_p (delimit)

/-- Decode one framed field into a caller-selected stack. A false marker
returns immediately, preserving the unexamined source suffix. -/
def unframeCode (src dst : K) (decode : A src ≃ Bool) (encode : Bool → A dst)
    (loop next : L) : Stmt A L (S × Option Bool) :=
  .pop src (fun r a => (r.1, a.map decode))
    (.branch (fun r => r.2.getD false)
      (.pop src (fun r a => (r.1, a.map decode)) (emit dst encode none loop))
      (returnTo next))

section Frame

variable {src dst : K} (hne : src ≠ dst) (decode : A src ≃ Bool) (encode : Bool → A dst)
variable (loop next : L) (program : L → Stmt A L (S × Option Bool))
variable (instruction : program loop = unframeCode src dst decode encode loop next)

include hne instruction

private theorem unframe_cons (caller : S) (base : ∀ k, List (A k)) (b : Bool)
    (xs : List (A src)) (ys : List (A dst)) :
    step program (atLabel loop caller (place src dst base (decode.symm true :: decode.symm b :: xs) ys)) =
      some (atLabel loop caller (place src dst base xs (encode b :: ys))) := by
  change some (stepAux (program loop) (caller, none)
    (place src dst base (decode.symm true :: decode.symm b :: xs) ys)) = _
  rw [instruction]
  simp [unframeCode, emit, returnTo, atLabel, stepAux, placed_src hne, placed_dst, place_src hne, place_dst]

private theorem unframe_nil (caller : S) (base : ∀ k, List (A k))
    (xs : List (A src)) (ys : List (A dst)) :
    step program (atLabel loop caller (place src dst base (decode.symm false :: xs) ys)) =
      some (atLabel next caller (place src dst base xs ys)) := by
  change some (stepAux (program loop) (caller, none)
    (place src dst base (decode.symm false :: xs) ys)) = _
  rw [instruction]
  simp [unframeCode, returnTo, atLabel, stepAux, placed_src hne, place_src hne]

/-- A framed field costs one step per payload bit and one step for its
terminator. No element of the saved source suffix is inspected. -/
theorem run_unframe (caller : S) (base : ∀ k, List (A k))
    (field : List Bool) (suffix : List (A src)) (ys : List (A dst)) :
    (flip Option.bind (step program))^[field.length + 1]
      (some (atLabel loop caller (place src dst base ((delimit field).map decode.symm ++ suffix) ys))) =
      some (atLabel next caller (place src dst base suffix (field.reverse.map encode ++ ys))) := by
  induction field generalizing ys with
  | nil =>
    change step program (atLabel loop caller (place src dst base (decode.symm false :: suffix) ys)) = _
    exact unframe_nil hne decode encode loop next program instruction caller base suffix ys
  | cons b field ih =>
    rw [List.length_cons, Nat.add_succ, Function.iterate_succ_apply]
    change (flip Option.bind (step program))^[field.length + 1]
      (step program (atLabel loop caller (place src dst base
        (decode.symm true :: decode.symm b :: ((delimit field).map decode.symm ++ suffix)) ys))) = _
    rw [unframe_cons hne decode encode loop next program instruction, ih]
    simp [List.reverse_cons, List.append_assoc]

end Frame

end GraphIsoResearch.MachinePairTransfer
