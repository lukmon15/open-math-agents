import MachineBoolAnd
import MachineDuplicate

namespace GraphIsoResearch.MachineBoolCopy

open Turing Turing.TM2 StateTransition Function Turing.MachineStacks Polynomial
open MachineBoolAnd

variable (M N : FinTM2)

private abbrev raw : MachineBoolAnd.Index M N := .inr (.inr 0)
private abbrev scratch : MachineBoolAnd.Index M N := .inr (.inr 1)
private abbrev left : MachineBoolAnd.Index M N := .inl M.k₀
private abbrev right : MachineBoolAnd.Index M N := .inr (.inl N.k₀)
private abbrev label (phase : Bool) : Label M N Bool := .inr (.inr (.inr phase))

/-- Reverse the shared input onto scratch, then distribute it in forward order. -/
def copyCode (mIn : Bool → M.Γ M.k₀) (nIn : Bool → N.Γ N.k₀) : Code M N Bool (C := Bool)
  | false => MachinePairTransfer.code (raw M N) (scratch M N) id id none
      (label M N false) (label M N true)
  | true => MachineDuplicate.code (scratch M N) (left M N) (right M N) id
      mIn nIn (label M N true) (.inl M.main)

private theorem staged (xs : List Bool) :
    update (fun k => ([] : List (Alphabet M N Bool k))) (raw M N) xs =
      banks M N Bool (fun _ => []) (fun _ => []) xs [] [] := by
  funext k
  rcases k with k | (k | k)
  · rfl
  · rfl
  · fin_cases k <;> rfl

private theorem ready (xs : List (M.Γ M.k₀)) (ys : List (N.Γ N.k₀)) :
    update (update (fun k => ([] : List (Alphabet M N Bool k))) (left M N) xs)
      (right M N) ys =
      banks M N Bool (initList M xs).stk (initList N ys).stk [] [] [] := by
  rw [initList_stacks, initList_stacks]
  funext k
  rcases k with k | (k | k)
  · by_cases h : k = M.k₀
    · subst k
      (simp [banks, left, right, Function.update]; rfl)
    · (simp [banks, left, right, Function.update, h]; rfl)
  · by_cases h : k = N.k₀
    · subst k
      (simp [banks, right, Function.update]; rfl)
    · (simp [banks, left, right, Function.update, h]; rfl)
  · fin_cases k <;> rfl

/-- Copying does not touch either controller register or any other stack. -/
theorem run_copy (mIn : Bool → M.Γ M.k₀) (nIn : Bool → N.Γ N.k₀)
    (mOut : M.Γ M.k₁ → Bool) (nOut : N.Γ N.k₁ → Bool) (xs : List Bool) :
    (flip Option.bind (TM2.step (program M N Bool mOut nOut (copyCode M N mIn nIn))))^[
      (xs.length+1)+(xs.length+1)]
      (some (atBank M N Bool (some (label M N false))
        (banks M N Bool (fun _ => []) (fun _ => []) xs [] []))) =
      some (atBank M N Bool (some (.inl M.main))
        (banks M N Bool (initList M (xs.map mIn)).stk (initList N (xs.map nIn)).stk [] [] [])) := by
  have ht : raw M N ≠ scratch M N := by
    intro h
    have h' := Sum.inr.inj (Sum.inr.inj h)
    exact (by decide : (0 : Fin 3) ≠ 1) h'
  have hl : scratch M N ≠ left M N := by intro h; cases h
  have hr : scratch M N ≠ right M N := by intro h; cases Sum.inr.inj h
  have hd : left M N ≠ right M N := by intro h; cases h
  have h := MachineDuplicate.install ht hl hr hd
    (Equiv.refl Bool) (Equiv.refl Bool) mIn nIn
    (label M N false) (label M N true) (.inl M.main)
    (program M N Bool mOut nOut (copyCode M N mIn nIn))
    rfl rfl (M.initialState, N.initialState) xs
  change (flip Option.bind (TM2.step (program M N Bool mOut nOut (copyCode M N mIn nIn))))^[
      (xs.length+1)+(xs.length+1)]
      (some (atBank M N Bool (some (label M N false))
        (update (fun k => ([] : List (Alphabet M N Bool k))) (raw M N) (xs.map id)))) =
      some (atBank M N Bool (some (.inl M.main))
        (update (update (fun k => ([] : List (Alphabet M N Bool k))) (left M N)
          (xs.map mIn)) (right M N) (xs.map nIn))) at h
  rw (config := { transparency := .default }) [List.map_id, staged, ready] at h
  exact h

/-- Run two polynomial-time Boolean predicates on copies of the same encoded
input and halt with the official Boolean encoding of their conjunction. -/
noncomputable def computeAnd {X : Type} {encode : X → List Bool} {P Q : X → Bool}
    (m : TM2ComputableInPolyTime encode Computability.encodeBool P)
    (n : TM2ComputableInPolyTime encode Computability.encodeBool Q) :
    TM2ComputableInPolyTime encode Computability.encodeBool (fun x => P x && Q x) := by
  refine withCopy m n false (copyCode m.tm n.tm m.inputAlphabet.symm n.inputAlphabet.symm)
    (C 2 * Polynomial.X + C 2) (fun xs => ?_)
  exact ⟨⟨(xs.length+1)+(xs.length+1),
    run_copy m.tm n.tm m.inputAlphabet.symm n.inputAlphabet.symm
      m.outputAlphabet n.outputAlphabet xs⟩, by
        simp only [eval_add, eval_mul, eval_C, eval_X]
        omega⟩

end GraphIsoResearch.MachineBoolCopy
