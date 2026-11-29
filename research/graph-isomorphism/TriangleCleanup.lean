import MachineStacks
import MachineGrowth
import Mathlib.Tactic

namespace GraphIsoResearch.TriangleCleanup

open Turing.TM2 Function

variable {I L R : Type} [DecidableEq I]
variable (output : I) (entry : Finset I → L) (read : Option Bool → R) (empty : R → Bool)
variable (idle : R) (answer : Bool)

/-- Each cleanup label handles one fixed finite set of remaining physical stacks.
The selected stack index is part of the finite control table. -/
noncomputable def code (s : Finset I) : Stmt (fun _ : I => Bool) L R :=
  if h : s.Nonempty then
    let i := h.choose
    .pop i (fun _ b => read b)
      (.branch empty (.load (fun _ => idle) (.goto (fun _ => entry (s.erase i))))
        (.load (fun _ => idle) (.goto (fun _ => entry s))))
  else .push output (fun _ => answer) (.load (fun _ => idle) .halt)

private def cfg (l : Option L) (stk : I → List Bool) : Cfg (fun _ : I => Bool) L R :=
  ⟨l,idle,stk⟩

variable (prog : L → Stmt (fun _ : I => Bool) L R)
variable (installed : ∀ s, prog (entry s) = code output entry read empty idle answer s)
variable (test : ∀ x, empty (read x) = x.isNone)
include installed test

private theorem drain (s : Finset I) (h : s.Nonempty) (old : I → List Bool) (xs : List Bool) :
    (flip Option.bind (step prog))^[xs.length+1]
      (some (cfg idle (some (entry s)) (update old h.choose xs))) =
      some (cfg idle (some (entry (s.erase h.choose))) (update old h.choose [])) := by
  induction xs with
  | nil =>
    change some (stepAux (prog (entry s)) _ _) = _
    rw [installed]
    simp [code,h,stepAux,cfg,test]
  | cons b bs ih =>
    have one : step prog (cfg idle (some (entry s)) (update old h.choose (b::bs))) =
        some (cfg idle (some (entry s)) (update old h.choose bs)) := by
      change some (stepAux (prog (entry s)) _ _) = _
      rw [installed]
      simp [code,h,stepAux,cfg,test]
    rw [List.length_cons,Nat.add_succ,Function.iterate_succ_apply]
    exact (congrArg ((flip Option.bind (step prog))^[bs.length+1]) one).trans ih

def cleared (s : Finset I) (old : I → List Bool) (i : I) : List Bool :=
  if i ∈ s then [] else old i

/-- Clock includes all data erasures, all empty-stack tests and the output step. -/
theorem run (s : Finset I) (old : I → List Bool) :
    (flip Option.bind (step prog))^[1 + ∑ i ∈ s, ((old i).length+1)]
      (some (cfg idle (some (entry s)) old)) =
      some (cfg idle none (update (cleared s old) output (answer :: cleared s old output))) := by
  induction s using Finset.strongInductionOn generalizing old
  rename_i s ih
  by_cases hn : s.Nonempty
  · let i := hn.choose
    have hi : i ∈ s := hn.choose_spec
    let later := s.erase i
    let next := update old i ([] : List Bool)
    have d := drain output entry read empty idle answer prog installed test s hn old (old i)
    change (flip Option.bind (step prog))^[((old i).length+1)]
      (some (cfg idle (some (entry s)) (update old i (old i)))) =
      some (cfg idle (some (entry later)) next) at d
    rw [update_eq_self] at d
    have h := ih later (Finset.erase_ssubset hi) next
    have sum_eq : (∑ j ∈ later, ((next j).length+1)) = ∑ j ∈ later, ((old j).length+1) := by
      apply Finset.sum_congr rfl
      intro j hj
      have ne : j ≠ i := (Finset.mem_erase.mp hj).1
      simp [next,ne]
    have c : cleared later next = cleared s old := by
      funext j
      by_cases eq : j = i
      · subst j; simp [cleared,later,next,hi]
      · simp [cleared,later,next,eq]
    rw [c,sum_eq] at h
    have total := Finset.sum_erase_add s (fun j => (old j).length+1) hi
    change _ + _ = _ at total
    rw [← total,← Nat.add_assoc,Function.iterate_add_apply,d,h]
  · have hz : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
    subst s
    simp only [Finset.sum_empty,Nat.add_zero,Function.iterate_one]
    change some (stepAux (prog (entry ∅)) _ _) = _
    rw [installed]
    have ec : cleared ∅ old = old := by funext j; simp [cleared]
    simp [code,stepAux,cfg,ec]

omit installed test in
/-- Bound the final sweep uniformly without inspecting the individual working
counters of the decision procedure. -/
theorem time_bound (tm : Turing.FinTM2) [Fintype tm.K] (xs : List (tm.Γ tm.k₀)) (t : ℕ) (d : tm.Cfg)
    (exec : (flip Option.bind tm.step)^[t] (some (Turing.initList tm xs)) = some d) :
    1 + ∑ i : tm.K, ((d.stk i).length+1) ≤
      1 + Fintype.card tm.K * (xs.length + t*MachineGrowth.stepBound tm + 1) := by
  apply Nat.add_le_add_left
  calc
    _ ≤ ∑ _i : tm.K, (xs.length + t*MachineGrowth.stepBound tm + 1) := by
      apply Finset.sum_le_sum
      intro i _
      have h := MachineGrowth.iterate_stack_length tm t _ d i exec
      have init : ((Turing.initList tm xs).stk i).length ≤ xs.length := by
        by_cases hi : i = tm.k₀
        · subst i; simp [Turing.initList]
        · simp [Turing.initList,hi]
      omega
    _ = _ := by simp

end GraphIsoResearch.TriangleCleanup
