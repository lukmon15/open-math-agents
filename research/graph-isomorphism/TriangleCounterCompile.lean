import MachineDuplicate
import Mathlib.Tactic

/-! Physical unary counter primitives for the triangle controller. -/
namespace GraphIsoResearch.TriangleCounterCompile

open Turing.TM2 Function
open GraphIsoResearch.MachinePairTransfer (atLabel)

variable {K L S : Type} [DecidableEq K]
abbrev Bank (K : Type) := K → List Bool
abbrev Program (K L S : Type) := L → Stmt (fun _ : K => Bool) L (S × Option Bool)

/-- Increment one Bool-marker counter in a single physical transition. -/
def incCode (counter : K) (next : L) : Stmt (fun _ : K => Bool) L (S × Option Bool) :=
  .push counter (fun _ => true) (.goto (fun _ => next))

theorem inc_step (p : Program K L S) (counter : K) (loop next : L)
    (instruction : p loop = incCode counter next) (caller : S) (bank : Bank K) :
    step p (atLabel loop caller bank) =
      some (atLabel next caller (update bank counter (true :: bank counter))) := by
  change some (stepAux (p loop) _ _) = _
  rw [instruction]
  simp [incCode, stepAux, atLabel]

/-- Pop one marker, or take the zero exit. The temporary bit is cleared. -/
def decCode (counter : K) (zero nonzero : L) : Stmt (fun _ : K => Bool) L (S × Option Bool) :=
  .pop counter (fun r b => (r.1,b))
    (.branch (fun r => r.2.isNone) (.goto (fun _ => zero))
      (.load (fun r => (r.1,none)) (.goto (fun _ => nonzero))))

theorem dec_zero (p : Program K L S) (counter : K) (loop zero nonzero : L)
    (instruction : p loop = decCode counter zero nonzero) (caller : S) (bank : Bank K)
    (h : bank counter = []) :
    step p (atLabel loop caller bank) = some (atLabel zero caller bank) := by
  change some (stepAux (p loop) _ _) = _
  rw [instruction]
  simp [decCode, stepAux, atLabel, h]

theorem dec_succ (p : Program K L S) (counter : K) (loop zero nonzero : L)
    (instruction : p loop = decCode counter zero nonzero) (caller : S) (bank : Bank K)
    (b : Bool) (rest : List Bool) (h : bank counter = b :: rest) :
    step p (atLabel loop caller bank) = some (atLabel nonzero caller (update bank counter rest)) := by
  change some (stepAux (p loop) _ _) = _
  rw [instruction]
  simp [decCode, stepAux, atLabel, h]

/-- Test a unary counter without changing it. -/
def testCode (counter : K) (zero nonzero : L) : Stmt (fun _ : K => Bool) L (S × Option Bool) :=
  .pop counter (fun r b => (r.1,b))
    (.branch (fun r => r.2.isNone) (.goto (fun _ => zero))
      (.push counter (fun r => r.2.getD false)
        (.load (fun r => (r.1,none)) (.goto (fun _ => nonzero)))))

theorem test_zero (p : Program K L S) (counter : K) (loop zero nonzero : L)
    (instruction : p loop = testCode counter zero nonzero) (caller : S) (bank : Bank K)
    (h : bank counter = []) :
    step p (atLabel loop caller bank) = some (atLabel zero caller bank) := by
  change some (stepAux (p loop) _ _) = _
  rw [instruction]
  simp [testCode, stepAux, atLabel, h]

theorem test_nonzero (p : Program K L S) (counter : K) (loop zero nonzero : L)
    (instruction : p loop = testCode counter zero nonzero) (caller : S) (bank : Bank K)
    (b : Bool) (rest : List Bool) (h : bank counter = b :: rest) :
    step p (atLabel loop caller bank) = some (atLabel nonzero caller bank) := by
  change some (stepAux (p loop) _ _) = _
  rw [instruction]
  simp [testCode, stepAux, atLabel, h, update_idem]

/-- Update the finite caller register without touching stacks. -/
def registerCode (f : S → S) (next : L) : Stmt (fun _ : K => Bool) L (S × Option Bool) :=
  .load (fun r => (f r.1, none)) (.goto (fun _ => next))

theorem register_step (p : Program K L S) (f : S → S) (loop next : L)
    (instruction : p loop = registerCode f next) (caller : S) (bank : Bank K) :
    step p (atLabel loop caller bank) = some (atLabel next (f caller) bank) := by
  change some (stepAux (p loop) _ _) = _
  rw [instruction]
  rfl

/-- Clear a counter by repeatedly taking its nonzero exit. -/
def clearCode (counter : K) (loop next : L) : Stmt (fun _ : K => Bool) L (S × Option Bool) :=
  decCode counter next loop

theorem clear_run (p : Program K L S) (counter : K) (loop next : L)
    (instruction : p loop = clearCode counter loop next) (caller : S) (bank : Bank K)
    (xs : List Bool) :
    (flip Option.bind (step p))^[xs.length+1]
      (some (atLabel loop caller (update bank counter xs))) =
      some (atLabel next caller (update bank counter [])) := by
  induction xs with
  | nil =>
    change step p (atLabel loop caller (update bank counter [])) = _
    apply dec_zero p counter loop next loop instruction
    simp
  | cons b xs ih =>
    rw [List.length_cons, Nat.add_succ, Function.iterate_succ_apply]
    change (flip Option.bind (step p))^[xs.length+1]
      (step p (atLabel loop caller (update bank counter (b::xs)))) = _
    rw [dec_succ p counter loop next loop instruction caller (update bank counter (b::xs)) b xs (by simp)]
    rw [update_idem]
    exact ih

/-- Add a preserved source counter into a distinct destination. `scratch` is
empty on entry and exit. -/
def copyCode (src scratch dst : K) (copy restore next : L) (phase : Bool) :
    Stmt (fun _ : K => Bool) L (S × Option Bool) :=
  if phase then
    GraphIsoResearch.MachinePairTransfer.code scratch src id id none restore next
  else
    GraphIsoResearch.MachineDuplicate.code src scratch dst id id id copy restore

theorem addCopy_run (p : Program K L S) {src scratch dst : K}
    (h₁ : src ≠ scratch) (h₂ : src ≠ dst) (h₃ : scratch ≠ dst)
    (copy restore next : L)
    (hcopy : p copy = copyCode src scratch dst copy restore next false)
    (hrestore : p restore = copyCode src scratch dst copy restore next true)
    (caller : S) (base : Bank K) (n : ℕ) (ys : List Bool) :
    (flip Option.bind (step p))^[(n+1)+(n+1)]
      (some (atLabel copy caller (GraphIsoResearch.MachineDuplicate.place3 src scratch dst base
        (List.replicate n true) [] ys))) =
      some (atLabel next caller (GraphIsoResearch.MachineDuplicate.place3 src scratch dst base
        (List.replicate n true) [] (List.replicate n true ++ ys))) := by
  let xs := List.replicate n true
  have rev : xs.reverse = xs := by simp [xs]
  have first := GraphIsoResearch.MachineDuplicate.run h₁ h₂ h₃ id id id copy restore p
    (by simpa [copyCode] using hcopy) caller base xs [] ys
  have second := GraphIsoResearch.MachinePairTransfer.run h₁.symm id id none restore next p
    (by simpa [copyCode] using hrestore) caller (update base dst (xs.reverse ++ ys)) xs.reverse []
  have middle : GraphIsoResearch.MachineDuplicate.place3 src scratch dst base [] xs.reverse (xs.reverse ++ ys) =
      GraphIsoResearch.MachinePairTransfer.place scratch src (update base dst (xs.reverse ++ ys)) xs.reverse [] := by
    funext k
    by_cases a : k = src <;> by_cases b : k = scratch <;> by_cases c : k = dst <;>
      simp_all [GraphIsoResearch.MachineDuplicate.place3, GraphIsoResearch.MachinePairTransfer.place,
        Function.update]
  have final : GraphIsoResearch.MachinePairTransfer.place scratch src (update base dst (xs.reverse ++ ys))
      [] (xs.reverse.reverse) = GraphIsoResearch.MachineDuplicate.place3 src scratch dst base
        xs [] (xs ++ ys) := by
    funext k
    by_cases a : k = src <;> by_cases b : k = scratch <;> by_cases c : k = dst <;>
      simp_all [GraphIsoResearch.MachineDuplicate.place3, GraphIsoResearch.MachinePairTransfer.place,
        Function.update]
  simp [rev] at first
  simp [rev, GraphIsoResearch.MachinePairTransfer.word] at second
  have first' : (flip Option.bind (step p))^[n+1]
    (some (atLabel copy caller (GraphIsoResearch.MachineDuplicate.place3 src scratch dst base xs [] ys))) =
    some (atLabel restore caller (GraphIsoResearch.MachineDuplicate.place3 src scratch dst base [] xs (xs ++ ys))) := by
    simpa [xs] using first
  have second' : (flip Option.bind (step p))^[n+1]
    (some (atLabel restore caller (GraphIsoResearch.MachinePairTransfer.place scratch src (update base dst (xs ++ ys)) xs []))) =
    some (atLabel next caller (GraphIsoResearch.MachinePairTransfer.place scratch src (update base dst (xs ++ ys)) [] xs)) := by
    simpa [xs] using second
  change _ = some (atLabel _ _ (GraphIsoResearch.MachineDuplicate.place3 src scratch dst base xs [] (xs ++ ys)))
  rw [Function.iterate_add_apply, first']
  have hm : GraphIsoResearch.MachineDuplicate.place3 src scratch dst base [] xs (xs ++ ys) =
      GraphIsoResearch.MachinePairTransfer.place scratch src (update base dst (xs ++ ys)) xs [] := by
    simpa [xs] using middle
  rw [hm]
  simp only [rev] at final
  rw [← final]
  exact second'

/-- The physical bank for an abstract vector of unary counters. -/
def unary (values : K → ℕ) : Bank K := fun r => List.replicate (values r) true

theorem unary_update (values : K → ℕ) (r : K) (n : ℕ) :
    unary (update values r n) = update (unary values) r (List.replicate n true) := by
  funext k
  by_cases h : k = r
  · subst k; simp [unary]
  · simp [unary, Function.update, h]

theorem inc_unary (p : Program K L S) (r : K) (loop next : L)
    (instruction : p loop = incCode r next) (caller : S) (values : K → ℕ) :
    step p (atLabel loop caller (unary values)) =
      some (atLabel next caller (unary (update values r (values r + 1)))) := by
  rw [unary_update, inc_step p r loop next instruction]
  simp [unary, List.replicate_succ]

theorem dec_unary_zero (p : Program K L S) (r : K) (loop zero nonzero : L)
    (instruction : p loop = decCode r zero nonzero) (caller : S) (values : K → ℕ)
    (h : values r = 0) :
    step p (atLabel loop caller (unary values)) = some (atLabel zero caller (unary values)) :=
  dec_zero p r loop zero nonzero instruction caller (unary values) (by simp [unary, h])

theorem dec_unary_succ (p : Program K L S) (r : K) (loop zero nonzero : L)
    (instruction : p loop = decCode r zero nonzero) (caller : S) (values : K → ℕ) (n : ℕ)
    (h : values r = n+1) :
    step p (atLabel loop caller (unary values)) =
      some (atLabel nonzero caller (unary (update values r n))) := by
  rw [unary_update]
  exact dec_succ p r loop zero nonzero instruction caller (unary values) true
    (List.replicate n true) (by simp [unary, h, List.replicate_succ])

theorem clear_unary (p : Program K L S) (r : K) (loop next : L)
    (instruction : p loop = clearCode r loop next) (caller : S) (values : K → ℕ) :
    (flip Option.bind (step p))^[values r+1] (some (atLabel loop caller (unary values))) =
      some (atLabel next caller (unary (update values r 0))) := by
  have h := clear_run p r loop next instruction caller (unary values) (List.replicate (values r) true)
  simp only [List.length_replicate] at h
  have he : List.replicate (values r) true = (unary values) r := rfl
  rw [he, update_eq_self] at h
  simpa only [unary_update, List.replicate_zero] using h

end GraphIsoResearch.TriangleCounterCompile
