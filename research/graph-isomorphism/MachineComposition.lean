import MachineStacks
import MachineSimulation
import MachineGrowth
import Mathlib.Tactic

/-! Polynomial-time composition by sharing the first output stack with the
second input stack. The last instruction of the first phase transfers control
to the second. No copies or uncounted transition steps are required. -/

namespace GraphIsoResearch.MachineComposition

open Turing Turing.MachineStacks GraphIsomorphismResearch.MachineSimulation
open StateTransition Polynomial

variable (M N : FinTM2) (bridge : M.Γ M.k₁ ≃ N.Γ N.k₀)

private def left : Context M.Γ (Alphabet M N) M.Λ (M.Λ ⊕ N.Λ) M.σ (M.σ × N.σ) where
  stack := leftIndex M N
  symbol := leftAlphabet M N
  label := Function.Embedding.inl
  reg v := (v, N.initialState)
  read := Prod.fst
  write _ v := (v, N.initialState)
  read_reg _ := rfl
  write_reg _ _ := rfl
  embedStacks := leftStacks M N
  lookup := leftStacks_get M N
  update := leftStacks_update M N
  finish := some (.inr N.main)

private def right : Context N.Γ (Alphabet M N) N.Λ (M.Λ ⊕ N.Λ) N.σ (M.σ × N.σ) where
  stack := rightIndex M N
  symbol := rightAlphabet M N bridge
  label := Function.Embedding.inr
  reg v := (M.initialState, v)
  read := Prod.snd
  write _ v := (M.initialState, v)
  read_reg _ := rfl
  write_reg _ _ := rfl
  embedStacks := rightStacks M N bridge
  lookup := rightStacks_get M N bridge
  update := rightStacks_update M N bridge
  finish := none

/-- The two compilation contexts also support calls with live private stacks. -/
abbrev leftContext := left M N
abbrev rightContext := right M N bridge

noncomputable def machine : FinTM2 where
  K := Index M N
  k₀ := leftIndex M N M.k₀
  k₁ := rightIndex M N N.k₁
  Γ := Alphabet M N
  Λ := M.Λ ⊕ N.Λ
  main := .inl M.main
  ΛFin := by
    letI := M.ΛFin
    letI := N.ΛFin
    infer_instance
  σ := M.σ × N.σ
  initialState := (M.initialState, N.initialState)
  σFin := @instFintypeProd _ _ M.σFin N.σFin
  Γk₀Fin := @Fintype.ofEquiv _ _ M.Γk₀Fin (leftAlphabet M N M.k₀)
  m := Sum.elim (fun l => (left M N).compile (M.m l))
    (fun l => (right M N bridge).compile (N.m l))

private theorem cfg_ext {K Λ σ : Type} {Γ : K → Type} {a b : TM2.Cfg Γ Λ σ}
    (hl : a.l = b.l) (hv : a.var = b.var) (hs : a.stk = b.stk) : a = b := by
  cases a; cases b; congr

private theorem start_cfg (xs : List (M.Γ M.k₀)) :
    (left M N).cfg (initList M xs) =
      initList (machine M N bridge) (xs.map (leftAlphabet M N M.k₀)) := by
  apply cfg_ext
  · rfl
  · rfl
  rw [initList_stacks (machine M N bridge)]
  exact leftStacks_init M N xs

private theorem bridge_cfg (xs : List (M.Γ M.k₁)) :
    (left M N).cfg (haltList M xs) = (right M N bridge).cfg (initList N (xs.map bridge)) := by
  exact cfg_ext rfl rfl (stacks_bridge M N bridge xs)

private theorem stop_cfg (ys : List (N.Γ N.k₁)) :
    (right M N bridge).cfg (haltList N ys) =
      haltList (machine M N bridge) (ys.map (rightAlphabet M N bridge N.k₁)) := by
  apply cfg_ext
  · rfl
  · rfl
  rw [haltList_stacks (machine M N bridge)]
  exact rightStacks_halt M N bridge ys

/-- Compose successful runs with different stack alphabets. The time bound is the
sum of the component bounds, including when either has coincident input/output stacks. -/
noncomputable def outputs {xs : List (M.Γ M.k₀)} {ys : List (M.Γ M.k₁)} {zs : List (N.Γ N.k₁)}
    {s t : ℕ} (hs : TM2OutputsInTime M xs (some ys) s)
    (ht : TM2OutputsInTime N (ys.map bridge) (some zs) t) :
    TM2OutputsInTime (machine M N bridge) (xs.map (leftAlphabet M N M.k₀))
      (some (zs.map (rightAlphabet M N bridge N.k₁))) (t + s) := by
  let T := machine M N bridge
  have first := (left M N).simulate_eval (M' := T.m) (M := M.m) (fun _ => rfl)
    (a := initList M xs) (b := haltList M ys) hs
  have second := (right M N bridge).simulate_eval (M' := T.m) (M := N.m) (fun _ => rfl)
    (a := initList N (ys.map bridge)) (b := haltList N zs) ht
  rw [start_cfg M N bridge, bridge_cfg M N bridge] at first
  rw [stop_cfg M N bridge] at second
  exact EvalsToInTime.trans T.step s t _ _ _ first second

private theorem eval_mono (p : Polynomial ℕ) {n m : ℕ} (h : n ≤ m) : p.eval n ≤ p.eval m := by
  simp only [eval_eq_sum, sum]
  exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h i)

/-- Polynomial-time closure for encoded functions on the same intermediate alphabet.
This proves the assertion recorded as a proof request in the pinned Mathlib. -/
noncomputable def compose {α β γ A B C : Type}
    {ea : α → List A} {eb : β → List B} {ec : γ → List C}
    {f : α → β} {g : β → γ}
    (h₁ : TM2ComputableInPolyTime ea eb f) (h₂ : TM2ComputableInPolyTime eb ec g) :
    TM2ComputableInPolyTime ea ec (g ∘ f) := by
  let M := h₁.tm
  let N := h₂.tm
  let bridge : M.Γ M.k₁ ≃ N.Γ N.k₀ := h₁.outputAlphabet.trans h₂.inputAlphabet.symm
  let inEquiv := (leftAlphabet M N M.k₀).symm.trans h₁.inputAlphabet
  let outEquiv := (rightAlphabet M N bridge N.k₁).symm.trans h₂.outputAlphabet
  let size : Polynomial ℕ := X + h₁.time * Polynomial.C (MachineGrowth.stepBound M)
  refine { tm := machine M N bridge, inputAlphabet := inEquiv, outputAlphabet := outEquiv,
           time := h₂.time.comp size + h₁.time, outputsFun := ?_ }
  intro a
  let xs := (ea a).map h₁.inputAlphabet.invFun
  let ys := (eb (f a)).map h₁.outputAlphabet.invFun
  let zs := (ec (g (f a))).map h₂.outputAlphabet.invFun
  have hx : (ea a).map inEquiv.invFun = xs.map (leftAlphabet M N M.k₀) := by
    rw [List.map_map]
    rfl
  have hy : ys.map bridge = (eb (f a)).map h₂.inputAlphabet.invFun := by
    simp [ys, bridge, List.map_map, Function.comp_def]
  have hz : (ec (g (f a))).map outEquiv.invFun = zs.map (rightAlphabet M N bridge N.k₁) := by
    rw [List.map_map]
    rfl
  have ht : TM2OutputsInTime N (ys.map bridge) (some zs) (h₂.time.eval (eb (f a)).length) := by
    rw [hy]
    exact h₂.outputsFun (f a)
  have h := outputs M N bridge (xs := xs) (ys := ys) (zs := zs) (h₁.outputsFun a) ht
  have hsize : (eb (f a)).length ≤ size.eval (ea a).length := by
    simpa [size] using MachineGrowth.poly_output_length h₁ a
  change TM2OutputsInTime (machine M N bridge) ((ea a).map inEquiv.invFun)
    (some ((ec (g (f a))).map outEquiv.invFun)) _
  erw [hx, hz]
  refine ⟨h.toEvalsTo, h.steps_le_m.trans ?_⟩
  rw [eval_add, eval_comp]
  exact Nat.add_le_add_right (eval_mono _ hsize) _

end GraphIsoResearch.MachineComposition
