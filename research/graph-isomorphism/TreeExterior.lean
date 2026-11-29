import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.List.Lex
import Mathlib.Data.List.Sort
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-! Bottom-up signatures for finite rooted trees. -/

namespace GraphIsoResearch.TreeExterior

/-- The finite children of a rooted tree. The indexing orders the representation;
rooted isomorphism can freely rearrange each set of children. -/
inductive Tree where
  | node (n : ℕ) (children : Fin n → Tree) : Tree

inductive Isomorphic : Tree → Tree → Prop where
  | node {n m : ℕ} {f : Fin n → Tree} {g : Fin m → Tree}
      (e : Fin n ≃ Fin m) (children : ∀ i, Isomorphic (f i) (g (e i))) :
      Isomorphic (.node n f) (.node m g)

/-- Each child word is prefixed by its length, so the child boundaries are
recoverable even when distinct children use different numbers of tokens. -/
def flatten : List (List ℕ) → List ℕ
  | [] => []
  | x :: xs => x.length :: (x ++ flatten xs)

theorem flatten_injective : Function.Injective flatten := by
  intro xs
  induction xs with
  | nil =>
    intro ys h
    cases ys <;> simp_all [flatten]
  | cons x xs ih =>
    intro ys h
    cases ys with
    | nil => simp [flatten] at h
    | cons y ys =>
      obtain ⟨hl, ht⟩ := List.cons.inj h
      have hs := congrArg (List.take x.length) ht
      rw [hl] at hs
      have same : x = y := by
        simpa [← hl, List.take_left] using hs
      subst y
      exact congrArg (List.cons x) (ih (List.append_cancel_left ht))

/-- Sort the child codes and prefix each with its length. -/
def code : Tree → List ℕ
  | .node _ children =>
    flatten ((List.ofFn fun i => code (children i)).mergeSort (· ≤ ·))

private theorem sorted_eq_ofFn_sort {A : Type*} [LinearOrder A] {n : ℕ} (f : Fin n → A) :
    (List.ofFn f).mergeSort (· ≤ ·) = List.ofFn (f ∘ Tuple.sort f) := by
  apply List.Perm.eq_of_pairwise' (r := (· ≤ ·))
  · exact List.pairwise_mergeSort' (· ≤ ·) _
  · exact List.pairwise_ofFn.mpr (fun _ _ h => Tuple.monotone_sort f h.le)
  · exact (List.mergeSort_perm _ _).trans (Equiv.Perm.ofFn_comp_perm (Tuple.sort f) f).symm

private theorem sorted_eq_iff {A : Type*} [LinearOrder A] {n m : ℕ} (f : Fin n → A) (g : Fin m → A) :
    (List.ofFn f).mergeSort (· ≤ ·) = (List.ofFn g).mergeSort (· ≤ ·) ↔
      ∃ e : Fin n ≃ Fin m, ∀ i, f i = g (e i) := by
  constructor
  · intro h
    have len := congrArg List.length h
    simp at len
    subst m
    rw [sorted_eq_ofFn_sort, sorted_eq_ofFn_sort] at h
    have same : f ∘ Tuple.sort f = g ∘ Tuple.sort g := List.ofFn_injective h
    refine ⟨(Tuple.sort f).symm.trans (Tuple.sort g), fun i => ?_⟩
    have hi := congrFun same ((Tuple.sort f).symm i)
    change f (Tuple.sort f ((Tuple.sort f).symm i)) = _ at hi
    rwa [Equiv.apply_symm_apply] at hi
  · rintro ⟨e,h⟩
    have eq : n = m := by simpa using Fintype.card_congr e
    subst m
    have hg : f = g ∘ e := funext h
    apply List.Perm.eq_of_pairwise' (r := (· ≤ ·))
    · exact List.pairwise_mergeSort' (· ≤ ·) _
    · exact List.pairwise_mergeSort' (· ≤ ·) _
    · have middle : (List.ofFn f).Perm (List.ofFn g) := by
        rw [hg]
        exact Equiv.Perm.ofFn_comp_perm e g
      exact (List.mergeSort_perm _ _).trans (middle.trans (List.mergeSort_perm _ _).symm)

theorem code_eq_iff (x y : Tree) : code x = code y ↔ Isomorphic x y := by
  induction x generalizing y with
  | node n f ih =>
    cases y with
    | node m g =>
      rw [code, code, flatten_injective.eq_iff, sorted_eq_iff]
      constructor
      · rintro ⟨e, h⟩
        exact .node e fun i => (ih i (g (e i))).mp (h i)
      · intro h
        cases h with
        | node e h =>
          exact ⟨e, fun i => (ih i (g (e i))).mpr (h i)⟩

/-- Number of vertices in the finite rooted tree. -/
def vertexCount : Tree → ℕ
  | .node _ children =>
    1 + (List.ofFn fun i => vertexCount (children i)).sum

theorem flatten_length (xs : List (List ℕ)) :
    (flatten xs).length = (xs.map fun x => x.length + 1).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp [flatten, ih, Nat.add_right_comm]

/-- The code uses one token per edge. -/
theorem code_length (x : Tree) : (code x).length + 1 = vertexCount x := by
  induction x with
  | node n f ih =>
    rw [code, flatten_length, vertexCount]
    have perm := List.mergeSort_perm (List.ofFn fun i : Fin n => code (f i))
      (fun a b => decide (a ≤ b))
    rw [(perm.map (fun x => x.length + 1)).sum_eq, List.map_ofFn]
    rw [show ((fun x : List ℕ => x.length + 1) ∘ fun i => code (f i)) =
      (fun i => vertexCount (f i)) from funext ih, Nat.add_comm]

theorem flatten_token_lt (xs : List (List ℕ))
    (hp : ∀ x ∈ xs, ∀ t ∈ x, t < x.length) (t : ℕ) (h : t ∈ flatten xs) :
    t < (flatten xs).length := by
  induction xs with
  | nil => simp [flatten] at h
  | cons x xs ih =>
    simp only [flatten, List.mem_cons, List.mem_append] at h
    simp only [flatten, List.length_cons, List.length_append]
    rcases h with ht | ht | ht
    · omega
    · have hb := hp x (List.mem_cons_self ..) t ht
      omega
    · have hb := ih (fun y hy => hp y (List.mem_cons_of_mem x hy)) ht
      omega

/-- Individual length headers fit within the size of the tree. -/
theorem code_token_lt (x : Tree) (t : ℕ) (h : t ∈ code x) : t < (code x).length := by
  induction x generalizing t with
  | node n f ih =>
    rw [code] at h ⊢
    apply flatten_token_lt _ _ t h
    intro w hw u hu
    have perm := List.mergeSort_perm (List.ofFn fun i : Fin n => code (f i))
      (fun a b => decide (a ≤ b))
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp (perm.mem_iff.mp hw)
    exact ih j u hu

end GraphIsoResearch.TreeExterior
