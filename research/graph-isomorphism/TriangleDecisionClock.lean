import TriangleCleanup
import MachineComposition

namespace GraphIsoResearch.TriangleDecisionClock

open Turing Polynomial

/-- Convert a decision available in finite control into a clean encoded Boolean
output when the continuation sweeps the working stacks and writes the answer. -/
noncomputable def package {X : Type} (enc : X → List Bool) (accept : X → Bool)
    (tm : FinTM2) [Fintype tm.K] (eIn : tm.Γ tm.k₀ ≃ Bool) (eOut : tm.Γ tm.k₁ ≃ Bool)
    (p : Polynomial ℕ)
    (core : ∀ x, ∃ t : ℕ, ∃ d : tm.Cfg,
      t ≤ p.eval (enc x).length ∧
      (flip Option.bind tm.step)^[t] (some (initList tm ((enc x).map eIn.symm))) = some d ∧
      (flip Option.bind tm.step)^[1 + ∑ i : tm.K, ((d.stk i).length+1)] (some d) =
        some (haltList tm [eOut.symm (accept x)])) :
    TM2ComputableInPolyTime enc Computability.encodeBool accept where
  tm := tm
  inputAlphabet := eIn
  outputAlphabet := eOut
  time := 1 + C (Fintype.card tm.K) * (Polynomial.X + p * C (MachineGrowth.stepBound tm) + 1) + p
  outputsFun x := by
    let t := (core x).choose
    let d := (core x).choose_spec.choose
    obtain ⟨ht,run,finish⟩ := (core x).choose_spec.choose_spec
    change t ≤ _ at ht
    change (flip Option.bind tm.step)^[t] (some (initList tm ((enc x).map eIn.symm))) = some d at run
    let sweep := 1 + ∑ i : tm.K, ((d.stk i).length+1)
    refine ⟨⟨sweep+t,?_⟩,?_⟩
    · change (flip Option.bind tm.step)^[sweep+t] (some (initList tm ((enc x).map eIn.symm))) =
        some (haltList tm [eOut.symm (accept x)])
      rw [Function.iterate_add_apply,run]
      exact finish
    · have bound := TriangleCleanup.time_bound tm _ t d run
      simp only [List.length_map] at bound
      have hs : sweep ≤ 1 + Fintype.card tm.K *
          ((enc x).length + (p.eval (enc x).length)*MachineGrowth.stepBound tm + 1) := by
        refine bound.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ ?_) _)
        exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_right _ ht) _) _
      simpa only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_one,Polynomial.eval_C,
        Polynomial.eval_X] using Nat.add_le_add hs ht

end GraphIsoResearch.TriangleDecisionClock
