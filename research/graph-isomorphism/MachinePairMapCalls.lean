import MachinePairTransfer

/-! Concrete caller-side transitions between two calls of a framed-pair transformer. -/

namespace GraphIsoResearch.MachinePairMapCalls

open Turing Turing.TM2 Turing.MachineStacks StateTransition Function
open GraphIsoResearch.MachinePairMap
open GraphIsoResearch.MachinePairTransfer (atLabel place word)
open GraphIsoResearch.LiftCellWorkspace (Alphabet pack)

variable {E R : Type} [DecidableEq E]

abbrev Extra (E : Type) := fun _ : E => Bool
abbrev Bank (M : FinTM2) (E : Type) := Alphabet M.Γ (Extra E)
abbrev Controller (M : FinTM2) (E R : Type) :=
  R → Stmt (Bank M E) (Label M R) (Reg M)

theorem left_update (M : FinTM2) (localBank : ∀ k, List (M.Γ k))
    (extra : E → List Bool) (k : M.K) (xs : List (M.Γ k)) :
    update (pack localBank extra) (.inl k) xs = pack (update localBank k xs) extra := by
  funext j
  cases j with
  | inl i =>
    by_cases h : i = k
    · subst i
      simp [Function.update, pack]
      rfl
    · simp [Function.update, pack, h]
      rfl
  | inr i =>
    simp [Function.update, pack]
    rfl

theorem right_update (M : FinTM2) (localBank : ∀ k, List (M.Γ k))
    (extra : E → List Bool) (k : E) (xs : List Bool) :
    update (pack localBank extra) (.inr k) xs = pack localBank (update extra k xs) := by
  funext j
  cases j with
  | inl i =>
    simp [Function.update, pack]
    rfl
  | inr i =>
    by_cases h : i = k
    · subst i
      simp [Function.update, pack]
      rfl
    · simp [Function.update, pack, h]
      rfl

private def clearLocal (M : FinTM2) (extra : E → List Bool) :
    ∀ k, List (Bank M E k) :=
  pack (fun _ => []) extra

/-- Save the first result in reverse order, then load the saved second operand
back into the shared local input stack. The first operand's machine may have
coincident input and output stacks. -/
def intercall (M : FinTM2) (input : M.Γ M.k₀ ≃ Bool) (output : M.Γ M.k₁ ≃ Bool)
    (eFirst eSecond : E) (different : eFirst ≠ eSecond)
    (ret : Bool → R) (load : R) (caller : Controller M E R)
    (saveCode : caller (ret false) = MachinePairTransfer.code
      (Sum.inl M.k₁) (Sum.inr eFirst) output id none (.inr (ret false)) (.inr load))
    (loadCode : caller load = MachinePairTransfer.code
      (Sum.inr eSecond) (Sum.inl M.k₀) id input.symm none (.inr load) (.inl (true, M.main)))
    (saved : E → List Bool) (first : List (M.Γ M.k₁)) :
    let newFirst := first.reverse.map output ++ saved eFirst
    let saved' := update (update saved eFirst newFirst) eSecond []
    EvalsToInTime (step (program M (Extra E) ret caller))
      (returned M (Extra E) saved false (ret false) first)
      (some (entering M (Extra E) saved' true (ret true)
        ((saved eSecond).reverse.map input.symm)))
      ((saved eSecond).length + 1 + (first.length + 1)) := by
  dsimp only
  let savedMid := update saved eFirst (first.reverse.map output ++ saved eFirst)
  let Prog := program M (Extra E) ret caller
  have code₁ : Prog (.inr (ret false)) = MachinePairTransfer.code
      (Sum.inl M.k₁) (Sum.inr eFirst) output id none (.inr (ret false)) (.inr load) := saveCode
  have code₂ : Prog (.inr load) = MachinePairTransfer.code
      (Sum.inr eSecond) (Sum.inl M.k₀) id input.symm none (.inr load) (.inl (true, M.main)) := loadCode
  have start :
      returned M (Extra E) saved false (ret false) first =
      atLabel (.inr (ret false)) M.initialState
        (place (A := Bank M E) (.inl M.k₁) (.inr eFirst) (clearLocal M saved) first (saved eFirst)) := by
    change atLabel (Sum.inr (ret false) : Label M R) M.initialState (pack (haltList M first).stk saved) = _
    rw (config := { transparency := .default })
      [haltList_stacks, place, clearLocal, left_update, right_update, update_eq_self, only_eq_update]
  have middle₁ :
      place (A := Bank M E) (.inl M.k₁) (.inr eFirst) (clearLocal M saved) []
        (first.reverse.map output ++ saved eFirst) = clearLocal M savedMid := by
    rw (config := { transparency := .default })
      [place, clearLocal, left_update, right_update, update_eq_self]
    rfl
  have middle₂ : place (A := Bank M E) (.inr eSecond) (.inl M.k₀) (clearLocal M savedMid) (saved eSecond) [] =
      clearLocal M savedMid := by
    have h : savedMid eSecond = saved eSecond := update_of_ne different.symm _ _
    rw (config := { transparency := .default })
      [place, clearLocal, right_update, left_update, update_eq_self, ← h, update_eq_self]
  have stop :
      place (A := Bank M E) (.inr eSecond) (.inl M.k₀) (clearLocal M savedMid) []
        ((saved eSecond).reverse.map input.symm) =
      pack (initList M ((saved eSecond).reverse.map input.symm)).stk (update savedMid eSecond []) := by
    rw (config := { transparency := .default })
      [initList_stacks, place, clearLocal, right_update, left_update, only_eq_update]
    rfl
  have firstRun := MachinePairTransfer.run (src := Sum.inl M.k₁) (dst := Sum.inr eFirst)
    Sum.inl_ne_inr output id none (.inr (ret false)) (.inr load) Prog code₁
    M.initialState (clearLocal M saved) first (saved eFirst)
  have secondRun := MachinePairTransfer.run (src := Sum.inr eSecond) (dst := Sum.inl M.k₀)
    Sum.inr_ne_inl id input.symm none (.inr load) (.inl (true, M.main)) Prog code₂
    M.initialState (clearLocal M savedMid) (saved eSecond) []
  have map₁ :
      (first.reverse.flatMap fun a => word (A := Bank M E) (dst := Sum.inr eFirst) id none (output a)) =
        first.reverse.map output := by
    change (first.reverse.flatMap fun a => [output a]) = _
    exact List.flatMap_pure_eq_map output first.reverse
  have map₂ :
      ((saved eSecond).reverse.flatMap fun a => word (A := Bank M E) (dst := Sum.inl M.k₀) input.symm none (id a)) =
        (saved eSecond).reverse.map input.symm := by
    change ((saved eSecond).reverse.flatMap fun a => [input.symm a]) = _
    exact List.flatMap_pure_eq_map input.symm (saved eSecond).reverse
  rw (config := { transparency := .default }) [map₁, ← start, middle₁] at firstRun
  rw (config := { transparency := .default }) [middle₂, map₂, List.append_nil, stop] at secondRun
  refine ⟨⟨_, ?_⟩, le_rfl⟩
  rw (config := { transparency := .default }) [Function.iterate_add_apply, firstRun, secondRun]
  rfl

/-- Run both actual calls on split operands. The second one begins as its
reverse on the caller stack, and the first result ends on a separate stack. -/
def run_pair (M : FinTM2) (input : M.Γ M.k₀ ≃ Bool) (output : M.Γ M.k₁ ≃ Bool)
    (eFirst eSecond : E) (different : eFirst ≠ eSecond)
    (ret : Bool → R) (load : R) (caller : Controller M E R)
    (saveCode : caller (ret false) = MachinePairTransfer.code
      (Sum.inl M.k₁) (Sum.inr eFirst) output id none (.inr (ret false)) (.inr load))
    (loadCode : caller load = MachinePairTransfer.code
      (Sum.inr eSecond) (Sum.inl M.k₀) id input.symm none (.inr load) (.inl (true, M.main)))
    (saved : E → List Bool)
    {xs : List (M.Γ M.k₀)} {ys₁ ys₂ : List (M.Γ M.k₁)} {t₁ t₂ : ℕ}
    (first : TM2OutputsInTime M xs (some ys₁) t₁)
    (second : TM2OutputsInTime M ((saved eSecond).reverse.map input.symm) (some ys₂) t₂) :
    EvalsToInTime (step (program M (Extra E) ret caller))
      (entering M (Extra E) saved false (ret false) xs)
      (some (returned M (Extra E)
        (update (update saved eFirst (ys₁.reverse.map output ++ saved eFirst)) eSecond [])
        true (ret true) ys₂))
      (t₂ + (((saved eSecond).length + 1 + (ys₁.length + 1)) + t₁)) :=
  call_pair M (Extra E) ret caller saved _ first
    (intercall M input output eFirst eSecond different ret load caller saveCode loadCode saved ys₁) second

end GraphIsoResearch.MachinePairMapCalls
