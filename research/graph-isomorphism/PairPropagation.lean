import PairClasses
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-! Deterministic propagation for Boolean parity constraints. -/

namespace GraphIsoResearch.PairPropagation

/-- An equation `x[left] XOR x[right] = bit`. -/
structure Equation (n : ℕ) where
  left : Fin n
  right : Fin n
  bit : Bool

def Equation.holds {n : ℕ} (e : Equation n) (x : Fin n → Bool) : Prop :=
  (x e.left ^^ x e.right) = e.bit

/-- Each table entry stores a component representative and the XOR offset
from its representative. A vector makes a merge a scan of exactly n entries. -/
abbrev Table (n : ℕ) := Vector (Fin n × Bool) n

def initial (n : ℕ) : Table n :=
  Vector.ofFn fun i => (i, false)

def expand {n : ℕ} (t : Table n) (roots : Fin n → Bool) (i : Fin n) : Bool :=
  roots t[i.val].1 ^^ t[i.val].2

private def redirect {n : ℕ} (t : Table n) (u v : Fin n) (bit : Bool) : Table n :=
  Vector.ofFn fun i => if t[i.val].1 = u then (v, t[i.val].2 ^^ bit) else t[i.val]

private def redirectRoots {n : ℕ} (r : Fin n → Bool) (u v : Fin n) (bit : Bool) :
    Fin n → Bool :=
  fun k => if k = u then r v ^^ bit else r k

private theorem xor_offset :
    ∀ p q a b c : Bool, ((p ^^ a) ^^ (q ^^ b)) = c ↔ (p ^^ q) = ((c ^^ a) ^^ b) := by
  decide

private theorem xor_solve :
    ∀ a b c : Bool, (a ^^ b) = c ↔ a = (b ^^ c) := by decide

private theorem xor_flip :
    ∀ a b c : Bool, ((a ^^ c) ^^ (b ^^ c)) = (a ^^ b) := by decide

private theorem xor_move :
    ∀ a b c : Bool, (a ^^ (b ^^ c)) = ((a ^^ c) ^^ b) := by decide

private theorem redirected {n : ℕ} (t : Table n) (r : Fin n → Bool)
    (u v : Fin n) (bit : Bool) :
    expand (redirect t u v bit) r = expand t (redirectRoots r u v bit) := by
  funext i
  have hget : (redirect t u v bit)[i.val] =
      if t[i.val].1 = u then (v, t[i.val].2 ^^ bit) else t[i.val] :=
    Vector.getElem_ofFn i.isLt
  unfold expand
  rw (config := { transparency := .default }) [hget]
  by_cases h : t[i.val].1 = u
  · rw [if_pos h]
    unfold redirectRoots
    rw [if_pos h]
    exact xor_move _ _ _
  · rw [if_neg h]
    unfold redirectRoots
    rw [if_neg h]

/-- Add one equation. An equation within one component is either redundant
or inconsistent. A cross-component equation performs one merge. -/
def add {n : ℕ} (t : Table n) (e : Equation n) : Option (Table n) :=
  let (u, a) := t[e.left.val]
  let (v, b) := t[e.right.val]
  let delta := (e.bit ^^ a) ^^ b
  if u = v then
    if delta then none else some t
  else some (redirect t u v delta)

/-- An optional table represents the indicated assignment. -/
def Represents {n : ℕ} : Option (Table n) → (Fin n → Bool) → Prop
  | none, _ => False
  | some t, x => ∃ roots, expand t roots = x

theorem add_correct {n : ℕ} (t : Table n) (e : Equation n) (x : Fin n → Bool) :
    Represents (add t e) x ↔ Represents (some t) x ∧ e.holds x := by
  let u := t[e.left.val].1
  let v := t[e.right.val].1
  let delta := (e.bit ^^ t[e.left.val].2) ^^ t[e.right.val].2
  have test (r : Fin n → Bool) :
      e.holds (expand t r) ↔ (r u ^^ r v) = delta := xor_offset _ _ _ _ _
  change Represents (if u = v then if delta then none else some t else some (redirect t u v delta))
    x ↔ _
  by_cases h : u = v
  · rw [if_pos h]
    cases hd : delta
    · constructor
      · rintro ⟨r, rfl⟩
        exact ⟨⟨r, rfl⟩, (test r).2 (by simp [h, hd])⟩
      · exact And.left
    · constructor
      · exact False.elim
      · rintro ⟨⟨r, rfl⟩, sat⟩
        have eq := (test r).mp sat
        simp [h, hd] at eq
  · rw [if_neg h]
    constructor
    · rintro ⟨r, rfl⟩
      have eq := redirected t r u v delta
      refine ⟨⟨redirectRoots r u v delta, eq.symm⟩, ?_⟩
      rw [eq]
      apply (test _).2
      simp only [redirectRoots, if_neg (Ne.symm h)]
      exact (xor_solve _ _ _).2 rfl
    · rintro ⟨⟨r, rfl⟩, sat⟩
      have he := (xor_solve _ _ _).1 ((test r).1 sat)
      refine ⟨r, (redirected t r u v delta).trans ?_⟩
      have ri : redirectRoots r u v delta = r := by
        funext i
        by_cases hi : i = u
        · subst i
          simp [redirectRoots, he]
        · simp [redirectRoots, hi]
      rw [ri]

/-- Scan the equations once. Once an equation is inconsistent, no later merge runs. -/
def runFrom {n : ℕ} : List (Equation n) → Option (Table n) → Option (Table n)
  | [], t => t
  | e :: es, t => runFrom es (t.bind fun t => add t e)

theorem runFrom_correct {n : ℕ} (es : List (Equation n)) (t : Option (Table n)) (x : Fin n → Bool) :
    Represents (runFrom es t) x ↔ Represents t x ∧ ∀ e ∈ es, e.holds x := by
  induction es generalizing t with
  | nil => simp [runFrom]
  | cons e es ih =>
    rw [runFrom, ih]
    have step : Represents (t.bind fun t => add t e) x ↔ Represents t x ∧ e.holds x := by
      cases t with
      | none => simp [Represents]
      | some t => exact add_correct t e x
    simp only [step, List.forall_mem_cons]
    exact and_assoc

/-- Return an explicit solution by choosing the free component root bits zero. -/
def solve {n : ℕ} (es : List (Equation n)) : Option (Table n) :=
  runFrom es (some (initial n))

theorem solve_represents {n : ℕ} (es : List (Equation n)) (x : Fin n → Bool) :
    Represents (solve es) x ↔ ∀ e ∈ es, e.holds x := by
  have initialAll : Represents (some (initial n)) x := by
    refine ⟨x, ?_⟩
    funext i
    simp [initial, expand]
  exact (runFrom_correct es (some (initial n)) x).trans (and_iff_right initialAll)

def witness {n : ℕ} (es : List (Equation n)) : Option (Fin n → Bool) :=
  (solve es).map (fun t => expand t (fun _ => false))

theorem witness_correct {n : ℕ} (es : List (Equation n)) :
    (∃ x, witness es = some x) ↔ ∃ x : Fin n → Bool, ∀ e ∈ es, e.holds x := by
  constructor
  · rintro ⟨x, hx⟩
    cases h : solve es with
    | none => simp [witness, h] at hx
    | some t =>
      have eq : expand t (fun _ => false) = x := by simpa [witness, h] using hx
      apply Exists.intro x
      apply (solve_represents es x).1
      rw [h]
      exact ⟨_, eq⟩
  · rintro ⟨x, hx⟩
    have hrep := (solve_represents es x).2 hx
    cases h : solve es with
    | none => rw [h] at hrep; exact hrep.elim
    | some t => exact ⟨expand t (fun _ => false), by simp [witness, h]⟩

theorem witness_sound {n : ℕ} {es : List (Equation n)} {x : Fin n → Bool}
    (hx : witness es = some x) : ∀ e ∈ es, e.holds x := by
  apply (solve_represents es x).1
  cases h : solve es with
  | none => simp [witness, h] at hx
  | some t =>
    exact ⟨_, by simpa [witness, h] using hx⟩

/-- Normalize the anchor to zero without changing any parity equation.
A singleton fixed to a given bit can be represented by an equation to the anchor. -/
def normalize {n : ℕ} (anchor : Fin n) (x : Fin n → Bool) : Fin n → Bool :=
  fun i => x i ^^ x anchor

@[simp] theorem normalize_anchor {n : ℕ} (anchor : Fin n) (x : Fin n → Bool) :
    normalize anchor x anchor = false := Bool.xor_self _

theorem normalize_holds {n : ℕ} (anchor : Fin n) (x : Fin n → Bool) (e : Equation n) :
    e.holds (normalize anchor x) ↔ e.holds x := by
  unfold Equation.holds normalize
  rw [xor_flip]

section Blocks

variable {C : Type*}

open OMA.GraphIsomorphism.PairClasses

/-- The chosen flips agree on all four entries of a two-color adjacency block. -/
def Compatible (G H : SimpleGraph (C × Bool)) (c d : C) (x y : Bool) : Prop :=
  ∀ a b : Bool, G.Adj (c, a) (d, b) ↔ H.Adj (c, a ^^ x) (d, b ^^ y)

private theorem cancel_last : ∀ a x y : Bool, (((a ^^ x) ^^ y) ^^ y) = (a ^^ x) := by decide

private theorem move_three :
    ∀ a x y z : Bool, (((a ^^ x) ^^ y) ^^ z) = (a ^^ ((x ^^ y) ^^ z)) := by decide

/-- Nonempty sets of compatible flips are affine. In particular, a block
can never permit exactly three of the four possible pairs of flips. -/
theorem compatible_ternary (G H : SimpleGraph (C × Bool)) (c d : C)
    {x y x' y' x'' y'' : Bool}
    (p : Compatible G H c d x y) (q : Compatible G H c d x' y')
    (r : Compatible G H c d x'' y'') :
    Compatible G H c d ((x ^^ x') ^^ x'') ((y ^^ y') ^^ y'') := by
  intro a b
  have hq := q ((a ^^ x) ^^ x') ((b ^^ y) ^^ y')
  have hr := r ((a ^^ x) ^^ x') ((b ^^ y) ^^ y')
  rw [cancel_last, cancel_last] at hq
  rw [move_three, move_three] at hr
  exact (p a b).trans (hq.symm.trans hr)

/-- Each two-color block gives a contradiction, no restriction, a unary
restriction, a parity equation, or two unary restrictions. -/
inductive Pattern
  | reject
  | free
  | left (value : Bool)
  | right (value : Bool)
  | parity (value : Bool)
  | fixed (left right : Bool)

def Pattern.permits : Pattern → Bool → Bool → Bool
  | .reject, _, _ => false
  | .free, _, _ => true
  | .left b, x, _ => x == b
  | .right b, _, y => y == b
  | .parity b, x, y => (x ^^ y) == b
  | .fixed a b, x, y => (x == a) && (y == b)

private def classify : Bool → Bool → Bool → Bool → Pattern
  | true, true, true, true => .free
  | true, false, false, false => .fixed false false
  | false, true, false, false => .fixed false true
  | false, false, true, false => .fixed true false
  | false, false, false, true => .fixed true true
  | true, true, false, false => .left false
  | false, false, true, true => .left true
  | true, false, true, false => .right false
  | false, true, false, true => .right true
  | true, false, false, true => .parity false
  | false, true, true, false => .parity true
  | _, _, _, _ => .reject

private def lookup (a b c d : Bool) : Bool → Bool → Bool
  | false, false => a
  | false, true => b
  | true, false => c
  | true, true => d

private theorem classify_truth_table :
    ∀ a b c d x y : Bool,
      (a = true → b = true → c = true → d = true) →
      (a = true → b = true → d = true → c = true) →
      (a = true → c = true → d = true → b = true) →
      (b = true → c = true → d = true → a = true) →
      (classify a b c d).permits x y = lookup a b c d x y := by decide

private instance (G H : SimpleGraph (C × Bool)) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (c d : C) (x y : Bool) : Decidable (Compatible G H c d x y) :=
  inferInstanceAs (Decidable (∀ a b : Bool, G.Adj (c, a) (d, b) ↔ H.Adj (c, a ^^ x) (d, b ^^ y)))

/-- Check the four choices for each of the four entries of the block. -/
def blockPattern (G H : SimpleGraph (C × Bool)) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (c d : C) : Pattern :=
  classify (decide (Compatible G H c d false false)) (decide (Compatible G H c d false true))
    (decide (Compatible G H c d true false)) (decide (Compatible G H c d true true))

theorem blockPattern_correct (G H : SimpleGraph (C × Bool)) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (c d : C) (x y : Bool) :
    (blockPattern G H c d).permits x y = true ↔ Compatible G H c d x y := by
  have table := classify_truth_table (decide (Compatible G H c d false false))
    (decide (Compatible G H c d false true)) (decide (Compatible G H c d true false))
    (decide (Compatible G H c d true true)) x y
  simp only [decide_eq_true_eq] at table
  have h := table
    (fun h₁ h₂ h₃ => compatible_ternary G H c d h₁ h₂ h₃)
    (fun h₁ h₂ h₃ => compatible_ternary G H c d h₁ h₂ h₃)
    (fun h₁ h₂ h₃ => compatible_ternary G H c d h₁ h₂ h₃)
    (fun h₁ h₂ h₃ => compatible_ternary G H c d h₁ h₂ h₃)
  unfold blockPattern
  rw [h]
  cases x <;> cases y <;> simp [lookup]

private theorem flip_is_xor (x b : Bool) : flipBit x b = (b ^^ x) := by
  cases x <;> cases b <;> rfl

theorem all_blocks_iff (G H : SimpleGraph (C × Bool)) (x : C → Bool) :
    (∀ c d, Compatible G H c d (x c) (x d)) ↔
      ∀ u v, G.Adj u v ↔ H.Adj (flipVertex x u) (flipVertex x v) := by
  constructor
  · intro h
    rintro ⟨c, a⟩ ⟨d, b⟩
    simpa only [flipVertex, flip_is_xor] using h c d a b
  · intro h c d a b
    simpa only [flipVertex, flip_is_xor] using h (c, a) (d, b)

end Blocks

section ColoredSearch

open OMA.GraphIsomorphism.PairClasses

variable {n : ℕ}

private def pinnedEquation (i : Fin n) (bit : Bool) : Equation (n + 1) :=
  ⟨i.castSucc, Fin.last n, bit⟩

/-- Compile a block pattern to at most two parity equations. The last variable
is an anchor representing zero. -/
def Pattern.equations (p : Pattern) (i j : Fin n) : List (Equation (n + 1)) :=
  match p with
  | .reject => [⟨Fin.last n, Fin.last n, true⟩]
  | .free => []
  | .left bit => [pinnedEquation i bit]
  | .right bit => [pinnedEquation j bit]
  | .parity bit => [⟨i.castSucc, j.castSucc, bit⟩]
  | .fixed a b => [pinnedEquation i a, pinnedEquation j b]

theorem Pattern.equations_length (p : Pattern) (i j : Fin n) :
    (p.equations i j).length ≤ 2 := by cases p <;> simp [Pattern.equations]

theorem Pattern.equations_correct (p : Pattern) (i j : Fin n)
    (x : Fin (n+1) → Bool) (anchor : x (Fin.last n) = false) :
    (∀ e ∈ p.equations i j, e.holds x) ↔ p.permits (x i.castSucc) (x j.castSucc) = true := by
  cases p <;> simp [Pattern.equations, Pattern.permits, pinnedEquation, Equation.holds, anchor]

/-- An assignment must fix each singleton color and preserve all adjacencies.
For a singleton, use `false` for the active vertex and `true` for its unused
second position. -/
def ValidFlips (G H : SimpleGraph (Fin n × Bool)) (single : Fin n → Bool) (x : Fin n → Bool) : Prop :=
  (∀ c, single c = true → x c = false) ∧
    ∀ u v, G.Adj u v ↔ H.Adj (flipVertex x u) (flipVertex x v)

/-- Enumerate one pinned equation per singleton and at most two equations per
ordered pair of colors. -/
def constraints (G H : SimpleGraph (Fin n × Bool)) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (single : Fin n → Bool) : List (Equation (n + 1)) :=
  ((List.finRange n).flatMap fun c => if single c then [pinnedEquation c false] else []) ++
    (((List.finRange n).product (List.finRange n)).flatMap fun p =>
      (blockPattern G H p.1 p.2).equations p.1 p.2)

private theorem length_flatMap_le {A B : Type} (xs : List A) (f : A → List B)
    (bound : ℕ) (h : ∀ a, (f a).length ≤ bound) :
    (xs.flatMap f).length ≤ xs.length * bound := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simpa only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul, Nat.add_comm]
      using Nat.add_le_add (h a) ih

theorem constraints_length (G H : SimpleGraph (Fin n × Bool)) [DecidableRel G.Adj]
    [DecidableRel H.Adj] (single : Fin n → Bool) :
    (constraints G H single).length ≤ n + 2 * n ^ 2 := by
  have pins := length_flatMap_le (List.finRange n)
    (fun c => if single c then [pinnedEquation c false] else []) 1 (by
      intro c
      cases single c <;> simp)
  have pairs := length_flatMap_le ((List.finRange n).product (List.finRange n))
    (fun p => (blockPattern G H p.1 p.2).equations p.1 p.2) 2
    (fun p => Pattern.equations_length _ _ _)
  have len : ((List.finRange n).product (List.finRange n)).length = n*n := by
    exact (List.length_product _ _).trans (by simp)
  rw [len] at pairs
  simp only [List.length_finRange, Nat.mul_one] at pins
  simpa only [constraints, List.length_append, pow_two, Nat.mul_comm (n*n) 2]
    using Nat.add_le_add pins pairs

theorem constraints_correct (G H : SimpleGraph (Fin n × Bool)) [DecidableRel G.Adj]
    [DecidableRel H.Adj] (single : Fin n → Bool) (x : Fin (n + 1) → Bool)
    (anchor : x (Fin.last n) = false) :
    (∀ e ∈ constraints G H single, e.holds x) ↔ ValidFlips G H single (fun i => x i.castSucc) := by
  unfold ValidFlips
  rw [← all_blocks_iff]
  constructor
  · intro h
    constructor
    · intro i hi
      have hm : pinnedEquation i false ∈ constraints G H single := by
        apply List.mem_append.mpr
        left
        exact List.mem_flatMap.mpr ⟨i, List.mem_finRange i, by simp [hi]⟩
      simpa [pinnedEquation, Equation.holds, anchor] using h _ hm
    · intro i j
      apply (blockPattern_correct G H i j _ _).mp
      apply (Pattern.equations_correct _ i j x anchor).mp
      intro e he
      apply h
      apply List.mem_append.mpr
      right
      exact List.mem_flatMap.mpr
        ⟨(i, j), List.mem_product.mpr ⟨List.mem_finRange i, List.mem_finRange j⟩, he⟩
  · rintro ⟨pins, blocks⟩ e he
    rcases List.mem_append.mp he with h | h
    · obtain ⟨i, _, h⟩ := List.mem_flatMap.mp h
      by_cases hi : single i = true
      · have eq : e = pinnedEquation i false := by simpa [hi] using h
        subst e
        simpa [pinnedEquation, Equation.holds, anchor] using pins i hi
      · simp [hi] at h
    · obtain ⟨⟨i, j⟩, _, h⟩ := List.mem_flatMap.mp h
      exact (Pattern.equations_correct _ i j x anchor).mpr
        ((blockPattern_correct G H i j _ _).mpr (blocks i j)) e h

/-- Decide and recover the flip for every aligned color. Returns none exactly
when the supplied singleton and adjacency restrictions are inconsistent. -/
def search (G H : SimpleGraph (Fin n × Bool)) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (single : Fin n → Bool) : Option (Fin n → Bool) :=
  (witness (constraints G H single)).map
    (fun x i => normalize (Fin.last n) x i.castSucc)

theorem search_sound (G H : SimpleGraph (Fin n × Bool)) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (single : Fin n → Bool) {x : Fin n → Bool} (h : search G H single = some x) :
    ValidFlips G H single x := by
  cases he : witness (constraints G H single) with
  | none => simp [search, he] at h
  | some raw =>
    have eq : (fun i => normalize (Fin.last n) raw i.castSucc) = x := by
      simpa [search, he] using h
    rw [← eq]
    apply (constraints_correct G H single _ (normalize_anchor _ _)).mp
    intro e hm
    exact (normalize_holds (Fin.last n) raw e).mpr (witness_sound he e hm)

theorem search_complete (G H : SimpleGraph (Fin n × Bool)) [DecidableRel G.Adj]
    [DecidableRel H.Adj] (single : Fin n → Bool)
    (existsValid : ∃ x, ValidFlips G H single x) :
    ∃ x, search G H single = some x := by
  obtain ⟨x, hx⟩ := existsValid
  let pad : Fin (n + 1) → Bool := Fin.lastCases false x
  have he : ∀ e ∈ constraints G H single, e.holds pad :=
    (constraints_correct G H single pad (show pad (Fin.last n) = false from Fin.lastCases_last)).mpr
      (by simpa only [pad, Fin.lastCases_castSucc] using hx)
  obtain ⟨raw, hr⟩ := (witness_correct _).mpr ⟨pad, he⟩
  exact ⟨fun i => normalize (Fin.last n) raw i.castSucc, by simp [search, hr]⟩

/-- Solve the mixed singleton/pair case: a marked singleton fixes its active
slot, and thus also the inactive slot. -/
theorem search_iff_pinnedIso (G H : SimpleGraph (Fin n × Bool))
    [DecidableRel G.Adj] [DecidableRel H.Adj] (single : Fin n → Bool) :
    (∃ x, search G H single = some x) ↔
      ∃ e : G ≃g H, (∀ v, (e v).1 = v.1) ∧
        ∀ c, single c = true → e (c, false) = (c, false) := by
  constructor
  · rintro ⟨x, hx⟩
    have valid := search_sound G H single hx
    have inverse : Function.Involutive (flipVertex x) := by
      rintro ⟨c, b⟩
      cases h : x c <;> cases b <;> simp [flipVertex, flipBit, h]
    let e : G ≃g H :=
      { toEquiv := inverse.toPerm _
        map_rel_iff' := fun {u v} => (valid.2 u v).symm }
    refine ⟨e, (fun _ => rfl), ?_⟩
    intro c hc
    change flipVertex x (c, false) = (c, false)
    simp [flipVertex, flipBit, valid.1 c hc]
  · rintro ⟨e, colors, fixed⟩
    let x c := (e (c, false)).2
    have eq (v : Fin n × Bool) : e v = flipVertex x v := by
      obtain ⟨c, b⟩ := v
      have h𝒻 : (e (c, false)).2 ≠ (e (c, true)).2 := by
        intro h
        have ee := Prod.ext ((colors (c, false)).trans (colors (c, true)).symm) h
        have ef := e.injective ee
        simp at ef
      refine Prod.ext (colors (c, b)) ?_
      cases b with
      | false => cases h : (e (c, false)).2 <;> simp [x, flipVertex, flipBit, h]
      | true =>
        cases h₀ : (e (c, false)).2 <;> cases h₁ : (e (c, true)).2 <;>
          simp_all [x, flipVertex, flipBit]
    apply search_complete
    refine ⟨x, ?_, ?_⟩
    · intro c hc
      exact congrArg Prod.snd (fixed c hc)
    · intro u v
      rw [← eq u, ← eq v]
      exact e.map_rel_iff.symm

/-- If all colors have two vertices, the search decides color-preserving GI. -/
theorem search_iff_colorIso (G H : SimpleGraph (Fin n × Bool))
    [DecidableRel G.Adj] [DecidableRel H.Adj] :
    (∃ x, search G H (fun _ => false) = some x) ↔
      ∃ e : G ≃g H, ∀ v, (e v).1 = v.1 := by
  rw [colorIso_iff_satisfiable]
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨x, (satisfies_iff_preserves_adj G H x).mpr (search_sound G H _ hx).2⟩
  · rintro ⟨x, hx⟩
    exact search_complete G H _ ⟨x, by simpa [ValidFlips] using
      (satisfies_iff_preserves_adj G H x).mp hx⟩

end ColoredSearch

end GraphIsoResearch.PairPropagation
