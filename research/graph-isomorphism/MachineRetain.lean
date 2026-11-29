import MachineComposition
import MachinePorts

namespace GraphIsoResearch.MachineRetain

open Turing Turing.MachineStacks GraphIsomorphismResearch.MachineSimulation MachinePorts
open MachineComposition

variable (M N : FinTM2) (bridge : M.Γ M.k₁ ≃ N.Γ N.k₀)

private def ports : Ports N.Γ (Alphabet M N) where
  index := rightIndex M N
  symbol := rightAlphabet M N bridge

/-- The right program has sole use of its local stacks. All other stacks
keep their left-program contents. -/
noncomputable def after (s : Stacks M.Γ) :
    Context N.Γ (Alphabet M N) N.Λ (M.Λ ⊕ N.Λ) N.σ (M.σ × N.σ) :=
  (ports M N bridge).context (leftStacks M N s) Function.Embedding.inr none
    (fun v => (M.initialState,v)) Prod.snd (fun _ v => (M.initialState,v))
    (fun _ => rfl) (fun _ _ => rfl)

private theorem same_code (s : Stacks M.Γ) (q : N.Stmt) :
    (rightContext M N bridge).compile q = (after M N bridge s).compile q := by
  induction q <;> simp only [Context.compile, *] <;> rfl

def endState (s : Stacks M.Γ) : M.Cfg where
  l := none
  var := M.initialState
  stk := s

private theorem cfg_eq {a b : (machine M N bridge).Cfg} (h₁ : a.l = b.l) (h₂ : a.var = b.var)
    (hs : a.stk = b.stk) : a = b := by cases a; cases b; congr

theorem switch (s : Stacks M.Γ) :
    (leftContext M N).cfg (endState M s) = (after M N bridge s).cfg
      (initList N ((s M.k₁).map bridge)) := by
  apply cfg_eq M N bridge <;> try rfl
  funext j
  change leftStacks M N s j = (ports M N bridge).install _ (leftStacks M N s) j
  by_cases h : ∃ k, (ports M N bridge).index k = j
  · obtain ⟨k,rfl⟩ := h
    rw [(ports M N bridge).at_port]
    change leftStacks M N s (rightIndex M N k) =
      ((initList N ((s M.k₁).map bridge)).stk k).map (rightAlphabet M N bridge k)
    rw [initList_stacks]
    have common := congrFun (stacks_bridge M N bridge (s M.k₁)) (rightIndex M N k)
    rw [rightStacks_get, initList_stacks, haltList_stacks] at common
    rw [← common]
    by_cases hk : k = N.k₀
    · subst k; rw [rightIndex_shared]; exact (only_self (A := M.Γ) M.k₁ (s M.k₁)).symm
    · rw [rightIndex_private M N hk]
      rfl
  · exact ((ports M N bridge).off_port _ _ _ h).symm

/-- Compose arbitrary partial machine traces through their shared stack.
Private stacks may contain saved input and output at the transfer of control. -/
theorem run {x : M.Cfg} {s : Stacks M.Γ} {y : N.Cfg} {a b : ℕ}
    (first : (flip Option.bind M.step)^[a] (some x) = some (endState M s))
    (second : (flip Option.bind N.step)^[b] (some (initList N ((s M.k₁).map bridge))) = some y) :
    (flip Option.bind (machine M N bridge).step)^[b+a] (some ((leftContext M N).cfg x)) =
      some ((after M N bridge s).cfg y) := by
  let J := machine M N bridge
  have ha := iterate_some (leftContext M N).cfg (g := J.step)
    (fun {_ _} h => (leftContext M N).simulate_step (M' := J.m) (fun _ => rfl) h) _ first
  have hb := iterate_some (after M N bridge s).cfg (g := J.step)
    (fun {_ _} h => (after M N bridge s).simulate_step (M' := J.m)
      (fun l => same_code M N bridge s (N.m l)) h) _ second
  rw (config := {transparency := .default}) [Function.iterate_add_apply, ha, switch]
  exact hb

end GraphIsoResearch.MachineRetain
