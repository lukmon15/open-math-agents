import Mathlib.Combinatorics.SimpleGraph.Basic

/-! Translation compatibility of adjacency blocks on Boolean vector spaces. -/

namespace GraphIsoResearch.TranslationBlocks

abbrev Word (I : Type*) := I → Bool

def xor {I : Type*} (x y : Word I) : Word I := fun i => x i ^^ y i

variable {I J A : Type*}

abbrev Translation (I J : Type*) := Word I × Word J

def add (p q : Translation I J) : Translation I J :=
  (xor p.1 q.1, xor p.2 q.2)

def zero : Translation I J := (fun _ => false, fun _ => false)

def shift (p : Translation I J) (F : Word I → Word J → A) :
    Word I → Word J → A :=
  fun x y => F (xor p.1 x) (xor p.2 y)

def Compatible (F G : Word I → Word J → A) (p : Translation I J) : Prop :=
  shift p G = F

private theorem xor_assoc (x y z : Word I) :
    xor x (xor y z) = xor (xor x y) z := by
  funext i
  exact Bool.xor_assoc (x i) (y i) (z i) |>.symm

@[simp] theorem add_self (p : Translation I J) : add p p = zero := by
  apply Prod.ext <;> funext i <;> simp [add, xor, zero]

@[simp] theorem shift_zero (F : Word I → Word J → A) :
    shift zero F = F := by
  funext x y
  have hx : xor (fun _ => false) x = x := by
    funext i
    simp [xor]
  have hy : xor (fun _ => false) y = y := by
    funext i
    simp [xor]
  change F (xor (fun _ => false) x) (xor (fun _ => false) y) = F x y
  rw [hx, hy]

theorem shift_add (p q : Translation I J) (F : Word I → Word J → A) :
    shift p (shift q F) = shift (add q p) F := by
  funext x y
  simp only [shift, add, xor_assoc]

/-- Compatible translations from one block to itself form its stabilizer. -/
theorem stabilizer_zero (F : Word I → Word J → A) : Compatible F F zero :=
  shift_zero F

theorem stabilizer_add {F : Word I → Word J → A} {p q : Translation I J}
    (hp : Compatible F F p) (hq : Compatible F F q) :
    Compatible F F (add p q) := by
  change shift (add p q) F = F
  rw [← shift_add, hp, hq]

/-- Given a compatible translation, all compatible translations form its coset
of the target block's stabilizer. -/
theorem coset_iff {F G : Word I → Word J → A} {p q : Translation I J}
    (hp : Compatible F G p) :
    Compatible F G q ↔ Compatible G G (add q p) := by
  change shift p G = F at hp
  change shift q G = F ↔ shift (add q p) G = G
  have cancel (K : Word I → Word J → A) : shift p (shift p K) = K := by
    rw [shift_add, add_self, shift_zero]
  rw [← shift_add, ← hp]
  constructor
  · intro h
    rw [h, cancel]
  · intro h
    rw [← cancel (shift q G), h]

/-- Closure under ternary XOR holds even for an empty compatibility relation. -/
theorem compatible_ternary {F G : Word I → Word J → A}
    {p q r : Translation I J}
    (hp : Compatible F G p) (hq : Compatible F G q) (hr : Compatible F G r) :
    Compatible F G (add p (add q r)) := by
  change shift p G = F at hp
  change shift q G = F at hq
  change shift r G = F at hr
  change shift (add p (add q r)) G = F
  have hq' : shift q F = G := by
    rw [← hq, shift_add, add_self, shift_zero]
  calc
    shift (add p (add q r)) G = shift (add q r) (shift p G) :=
      (shift_add (add q r) p G).symm
    _ = shift r (shift q (shift p G)) := (shift_add r q _).symm
    _ = F := by rw [hp, hq', hr]

end GraphIsoResearch.TranslationBlocks
