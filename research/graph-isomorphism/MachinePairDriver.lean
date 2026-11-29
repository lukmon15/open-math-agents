import MachinePairMapCalls
import Mathlib.Data.Fin.VecNotation

/-! Execute the framed-pair driver on two encoded words. -/

namespace GraphIsoResearch.MachinePairDriver

open Turing Turing.TM2 Turing.MachineStacks StateTransition Function
open GraphIsoResearch.MachinePairMap
open GraphIsoResearch.MachinePairMapCalls
open GraphIsoResearch.MachinePairTransfer (atLabel place word)
open GraphIsoResearch.LiftCellWorkspace (Alphabet pack)
open OMA.S_wpc_graph_isomorphism_in_p (delimit delimit_length)
open Polynomial

abbrev Slot := Fin 4
abbrev Phase := Fin 10

variable (M : FinTM2) (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)

private def ret (pass : Bool) : Phase := if pass then 5 else 3

private def caller : Controller M Slot Phase
  | 0 => MachinePairTransfer.unframeCode (.inr 0) (.inr 1) (Equiv.refl Bool) id (.inr 0) (.inr 1)
  | 1 => MachinePairTransfer.code (.inr 0) (.inr 2) id id none (.inr 1) (.inr 2)
  | 2 => MachinePairTransfer.code (.inr 1) (.inl M.k₀) id eIn.symm none (.inr 2) (.inl (false, M.main))
  | 3 => MachinePairTransfer.code (.inl M.k₁) (.inr 1) eOut id none (.inr 3) (.inr 4)
  | 4 => MachinePairTransfer.code (.inr 2) (.inl M.k₀) id eIn.symm none (.inr 4) (.inl (true, M.main))
  | 5 => MachinePairTransfer.code (.inl M.k₁) (.inr 2) eOut id none (.inr 5) (.inr 6)
  | 6 => MachinePairTransfer.code (.inr 2) (.inr 3) id id none (.inr 6) (.inr 7)
  | 7 => .push (.inr 3) (fun _ => false) (.goto (fun _ => .inr 8))
  | 8 => MachinePairTransfer.code (.inr 1) (.inr 3) id id (some true) (.inr 8) (.inr 9)
  | _ => .halt

private abbrev code := program M (Extra Slot) ret (caller M eIn eOut)

def machine : FinTM2 where
  K := M.K ⊕ Slot
  k₀ := .inr 0
  k₁ := .inr 3
  kFin := by
    letI := M.kFin
    infer_instance
  Γ := Bank M Slot
  Λ := Label M Phase
  ΛFin := by
    letI := M.ΛFin
    infer_instance
  main := .inr 0
  σ := Reg M
  σFin := by
    letI := M.σFin
    infer_instance
  initialState := (M.initialState, none)
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := code M eIn eOut

private def saved (raw first second out : List Bool) : Slot → List Bool :=
  ![raw, first, second, out]

private theorem saved_0 (raw first second out xs : List Bool) :
    update (saved raw first second out) 0 xs = saved xs first second out := by
  funext k
  fin_cases k <;> rfl

private theorem saved_1 (raw first second out xs : List Bool) :
    update (saved raw first second out) 1 xs = saved raw xs second out := by
  funext k
  fin_cases k <;> rfl

private theorem saved_2 (raw first second out xs : List Bool) :
    update (saved raw first second out) 2 xs = saved raw first xs out := by
  funext k
  fin_cases k <;> rfl

private theorem saved_3 (raw first second out xs : List Bool) :
    update (saved raw first second out) 3 xs = saved raw first second xs := by
  funext k
  fin_cases k <;> rfl

private abbrev emptyLocal (M : FinTM2) : ∀ k, List (M.Γ k) := fun _ => []

private abbrev external (pc : Phase) (localBank : ∀ k, List (M.Γ k))
    (raw first second out : List Bool) : (machine M eIn eOut).Cfg :=
  atLabel (.inr pc) M.initialState (pack localBank (saved raw first second out))

private theorem foldMap {A B : Type} (f : A → B) (xs : List A) :
    (xs.flatMap fun a => [f a]) = xs.map f :=
  List.flatMap_pure_eq_map f xs

private theorem frame_append (xs ys : List Bool) :
    (xs.flatMap fun b => [true, b]) ++ false :: ys = delimit xs ++ ys := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, delimit, ih]

private theorem cfg_eq {a b : (machine M eIn eOut).Cfg} (hl : a.l = b.l) (hr : a.var = b.var)
    (hs : a.stk = b.stk) : a = b := by
  cases a
  cases b
  congr

private theorem start_cfg (xs : List Bool) :
    initList (machine M eIn eOut) xs = external M eIn eOut 0 (emptyLocal M) xs [] [] [] := by
  apply cfg_eq
  · rfl
  · rfl
  · rw (config := { transparency := .default }) [initList_stacks]
    funext k
    cases k with
    | inl k =>
      exact only_other (A := Bank M Slot) (i := .inr 0) (k := .inl k) Sum.inl_ne_inr xs
    | inr k => fin_cases k <;> rfl

private theorem stop_step (xs : List Bool) :
    (machine M eIn eOut).step (external M eIn eOut 9 (emptyLocal M) [] [] [] xs) =
      some (haltList (machine M eIn eOut) xs) := by
  apply congrArg some
  apply cfg_eq
  · rfl
  · rfl
  · rw (config := { transparency := .default }) [haltList_stacks]
    funext k
    cases k with
    | inl k =>
      exact (only_other (A := Bank M Slot) (i := .inr 3) (k := .inl k) Sum.inl_ne_inr xs).symm
    | inr k => fin_cases k <;> rfl

private theorem terminator_step (first out : List Bool) :
    (machine M eIn eOut).step (external M eIn eOut 7 (emptyLocal M) [] first [] out) =
      some (external M eIn eOut 8 (emptyLocal M) [] first [] (false :: out)) := by
  change some (stepAux (code M eIn eOut (.inr 7)) (M.initialState, none)
    (pack (emptyLocal M) (saved [] first [] out))) = _
  change some (atLabel (Sum.inr 8 : Label M Phase) M.initialState
    (update (pack (emptyLocal M) (saved [] first [] out)) (.inr 3) (false :: out))) = _
  rw (config := { transparency := .default }) [right_update, saved_3]
  rfl

private theorem slots_ne {a b : Slot} (h : a ≠ b) :
    (Sum.inr a : M.K ⊕ Slot) ≠ Sum.inr b := fun e => h (Sum.inr.inj e)

private theorem foldBool (slot : Slot) (xs : List Bool) :
    (xs.flatMap fun a => word (A := Bank M Slot) (dst := Sum.inr slot) id none (id a)) = xs :=
  List.flatMap_singleton' xs

private abbrev stepper := (machine M eIn eOut).step

private def timed {C : Type} (f : C → Option C) (n : ℕ) (a : C) (b : Option C)
    (h : (flip Option.bind f)^[n] (some a) = b) : EvalsToInTime f a b n :=
  ⟨⟨n, h⟩, le_rfl⟩

private def prepare (xs ys : List Bool) :
    EvalsToInTime (stepper M eIn eOut) (initList (machine M eIn eOut) (delimit xs ++ ys))
      (some (entering M (Extra Slot) (saved [] [] ys.reverse []) false (ret false)
        (xs.map eIn.symm))) (xs.length + 1 + (ys.length + 1 + (xs.length + 1))) := by
  let f := stepper M eIn eOut
  let base := pack (emptyLocal M) (saved [] [] [] [])
  have initial := MachinePairTransfer.run_unframe (A := Bank M Slot)
    (src := Sum.inr 0) (dst := Sum.inr 1) (slots_ne M (by decide)) (Equiv.refl Bool) id (.inr 0) (.inr 1)
    (code M eIn eOut) rfl M.initialState base xs ys []
  have h₀ : (flip Option.bind f)^[xs.length + 1]
      (some (initList (machine M eIn eOut) (delimit xs ++ ys))) =
      some (external M eIn eOut 1 (emptyLocal M) ys xs.reverse [] []) := by
    rw (config := { transparency := .default }) [start_cfg]
    have hm : (delimit xs).map (Equiv.refl Bool).symm = delimit xs := List.map_id _
    simp only [base, place] at initial
    repeat rw (config := { transparency := .default }) [right_update] at initial
    rw (config := { transparency := .default })
      [hm, List.map_id, List.append_nil, saved_0, saved_1, saved_0, saved_1] at initial
    exact initial
  have buffer := MachinePairTransfer.run (A := Bank M Slot)
    (src := Sum.inr 0) (dst := Sum.inr 2) (slots_ne M (by decide)) id id none (.inr 1) (.inr 2)
    (code M eIn eOut) rfl M.initialState (pack (emptyLocal M) (saved [] xs.reverse [] [])) ys []
  have h₁ : (flip Option.bind f)^[ys.length + 1]
      (some (external M eIn eOut 1 (emptyLocal M) ys xs.reverse [] [])) =
      some (external M eIn eOut 2 (emptyLocal M) [] xs.reverse ys.reverse []) := by
    simp only [place] at buffer
    repeat rw (config := { transparency := .default }) [right_update] at buffer
    rw (config := { transparency := .default })
      [foldBool M 2, List.append_nil, saved_0, saved_2, saved_0, saved_2] at buffer
    exact buffer
  have load := MachinePairTransfer.run (A := Bank M Slot)
    (src := Sum.inr 1) (dst := Sum.inl M.k₀) Sum.inr_ne_inl id eIn.symm none
    (.inr 2) (.inl (false, M.main)) (code M eIn eOut) rfl M.initialState
    (pack (emptyLocal M) (saved [] [] ys.reverse [])) xs.reverse []
  have h₂ : (flip Option.bind f)^[xs.length + 1]
      (some (external M eIn eOut 2 (emptyLocal M) [] xs.reverse ys.reverse [])) =
      some (entering M (Extra Slot) (saved [] [] ys.reverse []) false (ret false)
        (xs.map eIn.symm)) := by
    have start :
        place (A := Bank M Slot) (.inr 1) (.inl M.k₀)
          (pack (emptyLocal M) (saved [] [] ys.reverse [])) xs.reverse [] =
        pack (emptyLocal M) (saved [] xs.reverse ys.reverse []) := by
      rw (config := { transparency := .default }) [place, right_update, left_update, saved_1, update_eq_self]
    have stop :
        place (A := Bank M Slot) (.inr 1) (.inl M.k₀)
          (pack (emptyLocal M) (saved [] [] ys.reverse [])) [] (xs.map eIn.symm) =
          pack (initList M (xs.map eIn.symm)).stk (saved [] [] ys.reverse []) := by
      rw (config := { transparency := .default })
        [place, right_update, left_update, saved_1, initList_stacks, only_eq_update]
      rfl
    have map : (xs.reverse.reverse.flatMap fun a =>
        word (A := Bank M Slot) (dst := Sum.inl M.k₀) eIn.symm none (id a)) = xs.map eIn.symm :=
      by rw [List.reverse_reverse]; exact foldMap eIn.symm xs
    rw (config := { transparency := .default }) [start, map, List.append_nil, stop] at load
    rw (config := { transparency := .default }) [List.length_reverse] at load
    exact load
  exact EvalsToInTime.trans _ _ _ _ _ _
    (EvalsToInTime.trans _ _ _ _ _ _ (timed _ _ _ _ h₀) (timed _ _ _ _ h₁)) (timed _ _ _ _ h₂)

private def finish (first : List Bool) (second : List (M.Γ M.k₁)) :
    EvalsToInTime (stepper M eIn eOut)
      (returned M (Extra Slot) (saved [] first.reverse [] []) true (ret true) second)
      (some (haltList (machine M eIn eOut) (delimit first ++ second.map eOut)))
      (1 + (first.length + 1 + (1 + (second.length + 1 + (second.length + 1))))) := by
  let f := stepper M eIn eOut
  let rawSecond := second.map eOut
  have transfer := MachinePairTransfer.run (A := Bank M Slot)
    (src := Sum.inl M.k₁) (dst := Sum.inr 2) Sum.inl_ne_inr eOut id none
    (.inr 5) (.inr 6) (code M eIn eOut) rfl M.initialState
    (pack (emptyLocal M) (saved [] first.reverse [] [])) second []
  have h₅ : (flip Option.bind f)^[second.length + 1]
      (some (returned M (Extra Slot) (saved [] first.reverse [] []) true (ret true) second)) =
      some (external M eIn eOut 6 (emptyLocal M) [] first.reverse rawSecond.reverse []) := by
    have start : returned M (Extra Slot) (saved [] first.reverse [] []) true (ret true) second =
        atLabel (Sum.inr 5 : Label M Phase) M.initialState
          (place (A := Bank M Slot) (.inl M.k₁) (.inr 2)
            (pack (emptyLocal M) (saved [] first.reverse [] [])) second []) := by
      change atLabel (Sum.inr 5 : Label M Phase) M.initialState
        (pack (haltList M second).stk (saved [] first.reverse [] [])) = _
      rw (config := { transparency := .default })
        [haltList_stacks, only_eq_update, place, left_update, right_update, saved_2]
      rfl
    have stop : place (A := Bank M Slot) (.inl M.k₁) (.inr 2)
        (pack (emptyLocal M) (saved [] first.reverse [] [])) [] rawSecond.reverse =
        pack (emptyLocal M) (saved [] first.reverse rawSecond.reverse []) := by
      rw (config := { transparency := .default })
        [place, left_update, right_update, saved_2, update_eq_self]
    have map : (second.reverse.flatMap fun a =>
        word (A := Bank M Slot) (dst := Sum.inr 2) id none (eOut a)) = rawSecond.reverse := by
      change (second.reverse.flatMap fun a => [eOut a]) = (second.map eOut).reverse
      rw [foldMap, List.map_reverse]
    rw (config := { transparency := .default }) [← start, map, List.append_nil, stop] at transfer
    exact transfer
  have dump := MachinePairTransfer.run (A := Bank M Slot)
    (src := Sum.inr 2) (dst := Sum.inr 3) (slots_ne M (by decide)) id id none (.inr 6) (.inr 7)
    (code M eIn eOut) rfl M.initialState (pack (emptyLocal M) (saved [] first.reverse [] []))
    rawSecond.reverse []
  have h₆ : (flip Option.bind f)^[second.length + 1]
      (some (external M eIn eOut 6 (emptyLocal M) [] first.reverse rawSecond.reverse [])) =
      some (external M eIn eOut 7 (emptyLocal M) [] first.reverse [] rawSecond) := by
    simp only [place] at dump
    repeat rw (config := { transparency := .default }) [right_update] at dump
    rw (config := { transparency := .default })
      [foldBool M 3, List.append_nil, List.reverse_reverse, List.length_reverse,
       saved_2, saved_3, saved_2, saved_3] at dump
    rw (config := { transparency := .default }) [show rawSecond.length = second.length from List.length_map _] at dump
    exact dump
  have frame := MachinePairTransfer.run (A := Bank M Slot)
    (src := Sum.inr 1) (dst := Sum.inr 3) (slots_ne M (by decide)) id id (some true) (.inr 8) (.inr 9)
    (code M eIn eOut) rfl M.initialState (pack (emptyLocal M) (saved [] [] [] []))
    first.reverse (false :: rawSecond)
  have h₈ : (flip Option.bind f)^[first.length + 1]
      (some (external M eIn eOut 8 (emptyLocal M) [] first.reverse [] (false :: rawSecond))) =
      some (external M eIn eOut 9 (emptyLocal M) [] [] [] (delimit first ++ rawSecond)) := by
    have map : (first.reverse.reverse.flatMap (fun a =>
        word (A := Bank M Slot) (dst := Sum.inr 3) id (some true) (id a)) : List Bool) ++ false :: rawSecond =
        delimit first ++ rawSecond := by
      rw [List.reverse_reverse]
      exact frame_append first rawSecond
    simp only [place] at frame
    repeat rw (config := { transparency := .default }) [right_update] at frame
    rw (config := { transparency := .default })
      [map, List.length_reverse, saved_1, saved_3, saved_1, saved_3] at frame
    exact frame
  have h₇ := terminator_step M eIn eOut first.reverse rawSecond
  have h₉ := stop_step M eIn eOut (delimit first ++ rawSecond)
  exact EvalsToInTime.trans _ _ _ _ _ _
    (EvalsToInTime.trans _ _ _ _ _ _
      (EvalsToInTime.trans _ _ _ _ _ _
        (EvalsToInTime.trans _ _ _ _ _ _ (timed _ _ _ _ h₅) (timed _ _ _ _ h₆))
        (timed _ 1 _ _ h₇))
      (timed _ _ _ _ h₈))
    (timed _ 1 _ _ h₉)

private def callBoth (xs ys : List Bool) (us vs : List (M.Γ M.k₁))
    (s t : ℕ) (first : TM2OutputsInTime M (xs.map eIn.symm) (some us) s)
    (second : TM2OutputsInTime M (ys.map eIn.symm) (some vs) t) :
    EvalsToInTime (stepper M eIn eOut)
      (entering M (Extra Slot) (saved [] [] ys.reverse []) false (ret false) (xs.map eIn.symm))
      (some (returned M (Extra Slot) (saved [] (us.map eOut).reverse [] []) true (ret true) vs))
      (t + ((ys.length + 1 + (us.length + 1)) + s)) := by
  have run := MachinePairMapCalls.run_pair M eIn eOut (E := Slot) 1 2 (by decide) ret
    4 (caller M eIn eOut) rfl rfl (saved [] [] ys.reverse []) (ys₂ := vs) (t₂ := t) first
  have call := run (by
    change TM2OutputsInTime M (ys.reverse.reverse.map eIn.symm) (some vs) t
    rw [List.reverse_reverse]
    exact second)
  have h₁ : (saved [] [] ys.reverse []) 1 = [] := rfl
  have h₂ : (saved [] [] ys.reverse []) 2 = ys.reverse := rfl
  rw (config := { transparency := .default })
    [h₁, List.append_nil, List.map_reverse, saved_1, saved_2, h₂, List.length_reverse] at call
  exact call

/-- From an encoded pair, run the transformer on both independent words,
then produce both transformed words in exactly the official pair framing. -/
noncomputable def outputs (xs ys : List Bool) (us vs : List (M.Γ M.k₁))
    (s t : ℕ) (first : TM2OutputsInTime M (xs.map eIn.symm) (some us) s)
    (second : TM2OutputsInTime M (ys.map eIn.symm) (some vs) t) :
    TM2OutputsInTime (machine M eIn eOut) (delimit xs ++ ys)
      (some (delimit (us.map eOut) ++ vs.map eOut))
      (2*xs.length + 2*ys.length + 2*us.length + 2*vs.length + s + t + 10) := by
  have run := EvalsToInTime.trans (stepper M eIn eOut) _ _ _ _ _
    (EvalsToInTime.trans (stepper M eIn eOut) _ _ _ _ _
      (prepare M eIn eOut xs ys) (callBoth M eIn eOut xs ys us vs s t first second))
    (finish M eIn eOut (us.map eOut) vs)
  refine ⟨run.toEvalsTo, run.steps_le_m.trans ?_⟩
  simp only [List.length_map]
  omega

/-- Pair encoding used by the statement: frame the first word, then append the second. -/
def pairEncoding {X : Type} (e : X → List Bool) (p : X × X) : List Bool :=
  delimit (e p.1) ++ e p.2

private theorem recode {V : Type} (e : V ≃ Bool) (xs : List Bool) :
    (xs.map e.symm).map e = xs := by
  induction xs with
  | nil => rfl
  | cons b xs ih => simp [ih]

private theorem polynomial_mono (p : Polynomial ℕ) {n m : ℕ} (h : n ≤ m) :
    p.eval n ≤ p.eval m := by
  simp only [Polynomial.eval_eq_sum, Polynomial.sum]
  exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h i)

/-- Apply a polynomial-time Bool-word transformer independently to both
components of a framed pair. Only the transformer's guarantee on valid
single-component encodings is used. -/
noncomputable def computePairs {D Y : Type} {ea : D → List Bool} {eb : Y → List Bool}
    {f : D → Y} (h : TM2ComputableInPolyTime ea eb f) :
    TM2ComputableInPolyTime (pairEncoding ea) (pairEncoding eb) (fun p => (f p.1, f p.2)) where
  tm := machine h.tm h.inputAlphabet h.outputAlphabet
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := C 4 * X + C (4 * GraphIsoResearch.MachineGrowth.stepBound h.tm + 2) * h.time + C 10
  outputsFun p := by
    let l := (pairEncoding ea p).length
    let B := GraphIsoResearch.MachineGrowth.stepBound h.tm
    let a := (ea p.1).length
    let b := (ea p.2).length
    let u := (eb (f p.1)).length
    let v := (eb (f p.2)).length
    let s := h.time.eval a
    let t := h.time.eval b
    let pTime := h.time.eval l
    have run := outputs h.tm h.inputAlphabet h.outputAlphabet (ea p.1) (ea p.2)
      ((eb (f p.1)).map h.outputAlphabet.symm) ((eb (f p.2)).map h.outputAlphabet.symm)
      s t (h.outputsFun p.1) (h.outputsFun p.2)
    change TM2OutputsInTime (machine h.tm h.inputAlphabet h.outputAlphabet)
      ((delimit (ea p.1) ++ ea p.2).map id)
      (some ((delimit (eb (f p.1)) ++ eb (f p.2)).map id))
      ((C 4 * X + C (4 * B + 2) * h.time + C 10 : Polynomial ℕ).eval l)
    rw (config := { transparency := .default }) [List.map_id, List.map_id]
    rw (config := { transparency := .default }) [recode, recode] at run
    simp only [List.length_map] at run
    refine ⟨run.toEvalsTo, run.steps_le_m.trans ?_⟩
    have hl : a + b ≤ l := by
      change (ea p.1).length + (ea p.2).length ≤ (delimit (ea p.1) ++ ea p.2).length
      rw [List.length_append, delimit_length]
      omega
    have hs : s ≤ pTime := polynomial_mono _ (by omega)
    have ht : t ≤ pTime := polynomial_mono _ (by omega)
    have hu : u ≤ a + s * B := GraphIsoResearch.MachineGrowth.poly_output_length h p.1
    have hv : v ≤ b + t * B := GraphIsoResearch.MachineGrowth.poly_output_length h p.2
    have hsB := Nat.mul_le_mul_right B hs
    have htB := Nat.mul_le_mul_right B ht
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    change 2*a + 2*b + 2*u + 2*v + s + t + 10 ≤ 4*l + (4*B+2)*pTime + 10
    have rate : (4*B+2)*pTime = 4*(pTime*B) + 2*pTime := by ring
    rw [rate]
    omega

/-- Pair closure for exactly the graph encodings of the open conjecture. -/
noncomputable def computeGraphPairs
    {f : OMA.S_wpc_graph_isomorphism_in_p.FiniteGraph →
      OMA.S_wpc_graph_isomorphism_in_p.FiniteGraph}
    (h : TM2ComputableInPolyTime OMA.S_wpc_graph_isomorphism_in_p.encodeGraph
      OMA.S_wpc_graph_isomorphism_in_p.encodeGraph f) :
    TM2ComputableInPolyTime OMA.S_wpc_graph_isomorphism_in_p.encodeGraphPair
      OMA.S_wpc_graph_isomorphism_in_p.encodeGraphPair (fun p => (f p.1, f p.2)) :=
  computePairs h

end GraphIsoResearch.MachinePairDriver
