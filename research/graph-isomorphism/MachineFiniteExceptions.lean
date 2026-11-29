import MachineBoolCopy
import Mathlib.Tactic

namespace GraphIsoResearch.MachineFiniteExceptions
open Turing Turing.TM2 Polynomial
open Computability (encodeBool)

/-- One transition negates one encoded Boolean and clears the input stack. -/
def notMachine : FinTM2 where
  K := Bool
  k₀ := false
  k₁ := true
  Γ := fun _ => Bool
  Λ := Unit
  main := ()
  σ := Bool
  initialState := false
  m := fun _ => .pop false (fun _ bit => !bit.getD false)
    (.push true id (.load (fun _ => false) .halt))

theorem not_step (b : Bool) :
    notMachine.step (initList notMachine [b]) = some (haltList notMachine [!b]) := by
  have ext {x y : notMachine.Cfg} (hl : x.l = y.l) (hv : x.var = y.var)
      (hs : x.stk = y.stk) : x = y := by cases x; cases y; congr
  apply congrArg some
  apply ext
  · rfl
  · rfl
  · funext k; cases k <;> rfl

noncomputable def notCompute : TM2ComputableInPolyTime encodeBool encodeBool Bool.not where
  tm := notMachine
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := 1
  outputsFun b := by
    refine ⟨⟨1, ?_⟩, by simp⟩
    change notMachine.step (initList notMachine [b]) = some (haltList notMachine [!b])
    exact not_step b

noncomputable def complement {X : Type} {enc : X → List Bool} {P : X → Bool}
    (h : TM2ComputableInPolyTime enc encodeBool P) :
    TM2ComputableInPolyTime enc encodeBool (fun x => !(P x)) :=
  MachineComposition.compose h notCompute

noncomputable def disjoin {X : Type} {enc : X → List Bool} {P Q : X → Bool}
    (p : TM2ComputableInPolyTime enc encodeBool P)
    (q : TM2ComputableInPolyTime enc encodeBool Q) :
    TM2ComputableInPolyTime enc encodeBool (fun x => P x || Q x) := by
  have h := complement (MachineBoolCopy.computeAnd (complement p) (complement q))
  simpa only [Bool.not_and, Bool.not_not] using h

/-- Given polynomial singleton recognizers, every fixed finite collection is
recognized in polynomial time. The list is fixed when the machine is built. -/
noncomputable def finiteMembership
    (single : ∀ word : List Bool, TM2ComputableInPolyTime (id : List Bool → List Bool)
      encodeBool (fun input => decide (input = word)))
    (words : List (List Bool)) :
    TM2ComputableInPolyTime (id : List Bool → List Bool) encodeBool
      (fun input => decide (input ∈ words)) := by
  induction words with
  | nil =>
    have c := MachineBoolCopy.computeAnd (single []) (complement (single []))
    simpa using c
  | cons w ws ih =>
    have c := disjoin (single w) ih
    have he : (fun x : List Bool => decide (x = w) || decide (x ∈ ws)) =
        (fun x => decide (x ∈ w :: ws)) := by
      funext x
      by_cases h : x = w <;> simp [h]
    rw [he] at c
    exact c

namespace Singleton

def S (word : List Bool) := {xs : List Bool // xs ∈ word.tails.toFinset}

instance (word : List Bool) : Fintype (S word) := inferInstanceAs (Fintype {xs : List Bool // xs ∈ word.tails.toFinset})

def start (word : List Bool) : S word := ⟨word, by simp [List.mem_tails]⟩

def tail (word : List Bool) (p : S word) : S word := ⟨p.val.tail, by
  have hp : p.val <:+ word := by simpa [List.mem_tails] using p.property
  simp only [List.mem_toFinset, List.mem_tails]
  exact (List.tail_suffix p.val).trans hp⟩

def advance (word : List Bool) (p : Option (S word)) (b : Bool) : Option (S word) :=
  match p with
  | none => none
  | some q => if q.val.head? = some b then some (tail word q) else none

def accept (word : List Bool) (p : Option (S word)) : Bool :=
  match p with | none => false | some q => decide (q.val = [])

def machine (word : List Bool) : FinTM2 where
  K := Bool
  k₀ := false
  k₁ := true
  Γ := fun _ => Bool
  Λ := Unit
  main := ()
  σ := Option Bool × Option (S word)
  initialState := (none, some (start word))
  m := fun _ => .pop false (fun r b => (b,r.2))
    (.branch (fun r => r.1.isNone)
      (.push true (fun r => accept word r.2)
        (.load (fun _ => (none,some (start word))) .halt))
      (.load (fun r => (none,advance word r.2 (r.1.getD false))) (.goto (fun _ => ()))))

def scanning (word : List Bool) (xs : List Bool) (p : Option (S word)) : (machine word).Cfg where
  l := some ()
  var := (none,p)
  stk | false => xs | true => []

private theorem cfg_eq {word : List Bool} {a b : (machine word).Cfg}
    (hl : a.l = b.l) (hv : a.var = b.var) (hs : a.stk = b.stk) : a = b := by
  cases a; cases b; congr

private theorem scan_init (word xs : List Bool) :
    scanning word xs (some (start word)) = initList (machine word) xs := by
  apply cfg_eq <;> try rfl
  funext k; cases k <;> rfl

private theorem step_cons (word : List Bool) (b : Bool) (xs : List Bool) (p : Option (S word)) :
    (machine word).step (scanning word (b::xs) p) = some (scanning word xs (advance word p b)) := by
  apply congrArg some; apply cfg_eq <;> try rfl
  funext k; cases k <;> rfl

private theorem step_nil (word : List Bool) (p : Option (S word)) :
    (machine word).step (scanning word [] p) = some (haltList (machine word) [accept word p]) := by
  apply congrArg some; apply cfg_eq <;> try rfl
  funext k; cases k <;> rfl

def accepts (word : List Bool) (p : Option (S word)) (xs : List Bool) : Bool :=
  match p with | none => false | some q => decide (q.val = xs)

theorem accepts_nil (word : List Bool) (p : Option (S word)) :
    accepts word p [] = accept word p := by cases p <;> rfl

theorem accepts_cons (word : List Bool) (p : Option (S word)) (b : Bool) (xs : List Bool) :
    accepts word p (b::xs) = accepts word (advance word p b) xs := by
  cases p with
  | none => rfl
  | some q =>
    rcases q with ⟨pending, hp⟩
    cases pending with
    | nil => simp [accepts, advance]
    | cons a rest =>
      cases a <;> cases b <;> simp [accepts, advance, tail]

theorem run (word xs : List Bool) (p : Option (S word)) :
    (flip Option.bind (machine word).step)^[xs.length+1] (some (scanning word xs p)) =
      some (haltList (machine word) [accepts word p xs]) := by
  induction xs generalizing p with
  | nil =>
    change (machine word).step (scanning word [] p) = _
    rw [step_nil, accepts_nil]
  | cons b xs ih =>
    rw [List.length_cons, Nat.add_succ, Function.iterate_succ_apply]
    change (flip Option.bind (machine word).step)^[xs.length+1]
      ((machine word).step (scanning word (b::xs) p)) = _
    rw [step_cons, ih, accepts_cons]

noncomputable def compute (word : List Bool) :
    TM2ComputableInPolyTime (id : List Bool → List Bool) encodeBool
      (fun input => decide (input = word)) where
  tm := machine word
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := X + 1
  outputsFun xs := by
    change TM2OutputsInTime (machine word) (xs.map id) (some ([decide (xs = word)].map id)) _
    rw (config := { transparency := .default }) [List.map_id, List.map_id]
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
    refine ⟨⟨xs.length+1, ?_⟩, le_rfl⟩
    rw [← scan_init]
    change (flip Option.bind (machine word).step)^[xs.length+1]
      (some (scanning word xs (some (start word)))) =
      some (haltList (machine word) [decide (xs = word)])
    have he : decide (word = xs) = decide (xs = word) := by
      by_cases h : xs = word
      · subst xs; rfl
      · have h' : word ≠ xs := Ne.symm h
        simp [h, h']
    have hr := run word xs (some (start word))
    change (flip Option.bind (machine word).step)^[xs.length+1]
      (some (scanning word xs (some (start word)))) =
      some (haltList (machine word) [decide (word = xs)]) at hr
    rw [he] at hr
    exact hr

end Singleton

/-- Unconditional polynomial-time recognition of any fixed finite word list. -/
noncomputable def computeFinite (words : List (List Bool)) :
    TM2ComputableInPolyTime (id : List Bool → List Bool) encodeBool
      (fun input => decide (input ∈ words)) := finiteMembership Singleton.compute words

/-- Arbitrary finite insertions and deletions preserve polynomial-time decidability.
Insertion takes precedence if the two fixed lists overlap. -/
noncomputable def finiteChanges {P : List Bool → Bool}
    (hP : TM2ComputableInPolyTime (id : List Bool → List Bool) encodeBool P)
    (inserted deleted : List (List Bool)) :
    TM2ComputableInPolyTime (id : List Bool → List Bool) encodeBool
      (fun input => decide (input ∈ inserted) || (P input && !(decide (input ∈ deleted)))) :=
  disjoin (computeFinite inserted)
    (MachineBoolCopy.computeAnd hP (complement (computeFinite deleted)))

end GraphIsoResearch.MachineFiniteExceptions
