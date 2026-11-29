import Mathlib.Computability.TuringMachine.Computable
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sum

namespace Turing.MachineStacks

variable (M N : FinTM2)

/-- The first machine's output and second machine's input share the index `none`. -/
abbrev Index := Option ({i : M.K // i ≠ M.k₁} ⊕ {j : N.K // j ≠ N.k₀})

noncomputable instance : Fintype (Index M N) := by
  letI := M.kFin
  letI := N.kFin
  infer_instance

def Alphabet : Index M N → Type
  | none => M.Γ M.k₁
  | some (.inl i) => M.Γ i
  | some (.inr j) => N.Γ j

private def leftPlacement (i : M.K) : Σ k, M.Γ i ≃ Alphabet M N k :=
  if h : i = M.k₁ then
    ⟨none, Equiv.cast (congrArg M.Γ h)⟩
  else
    ⟨some (.inl ⟨i, h⟩), Equiv.refl _⟩

private def rightPosition (j : N.K) : Index M N :=
  if h : j = N.k₀ then none else some (.inr ⟨j, h⟩)

def leftIndex : M.K ↪ Index M N where
  toFun i := (leftPlacement M N i).1
  inj' := by
    intro i j h
    by_cases hi : i = M.k₁ <;> by_cases hj : j = M.k₁ <;> simp_all [leftPlacement]

def rightIndex : N.K ↪ Index M N where
  toFun := rightPosition M N
  inj' := by
    intro i j h
    by_cases hi : i = N.k₀ <;> by_cases hj : j = N.k₀ <;> simp_all [rightPosition]

@[simp] theorem leftIndex_shared : leftIndex M N M.k₁ = none := by
  simp [leftIndex, leftPlacement]

@[simp] theorem rightIndex_shared : rightIndex M N N.k₀ = none := by
  change rightPosition M N N.k₀ = none
  simp [rightPosition]

@[simp] theorem leftIndex_private {i : M.K} (h : i ≠ M.k₁) :
    leftIndex M N i = some (.inl ⟨i, h⟩) := by simp [leftIndex, leftPlacement, h]

@[simp] theorem rightIndex_private {j : N.K} (h : j ≠ N.k₀) :
    rightIndex M N j = some (.inr ⟨j, h⟩) := by
  change rightPosition M N j = _
  simp [rightPosition, h]

def leftAlphabet (i : M.K) : M.Γ i ≃ Alphabet M N (leftIndex M N i) :=
  (leftPlacement M N i).2

variable (bridge : M.Γ M.k₁ ≃ N.Γ N.k₀)

private def rightPlacement (j : N.K) : (k : Index M N) × (N.Γ j ≃ Alphabet M N k) :=
  if h : j = N.k₀ then
    ⟨none, (Equiv.cast (congrArg N.Γ h)).trans bridge.symm⟩
  else
    ⟨some (.inr ⟨j, h⟩), Equiv.refl _⟩

private theorem rightPlacement_index (j : N.K) :
    (rightPlacement M N bridge j).1 = rightIndex M N j := by
  change (rightPlacement M N bridge j).1 = rightPosition M N j
  by_cases h : j = N.k₀ <;> simp [rightPlacement, rightPosition, h]

def rightAlphabet (j : N.K) : N.Γ j ≃ Alphabet M N (rightIndex M N j) :=
  rightPlacement_index M N bridge j ▸ (rightPlacement M N bridge j).2

abbrev Stacks {K : Type} (A : K → Type) := ∀ k, List (A k)

def leftStacks (s : Stacks M.Γ) : Stacks (Alphabet M N)
  | none => s M.k₁
  | some (.inl i) => s i
  | some (.inr _) => []

def rightStacks (s : Stacks N.Γ) : Stacks (Alphabet M N)
  | none => (s N.k₀).map bridge.symm
  | some (.inl _) => []
  | some (.inr j) => s j

@[simp] theorem leftStacks_get (s : Stacks M.Γ) (i : M.K) :
    leftStacks M N s (leftIndex M N i) = (s i).map (leftAlphabet M N i) := by
  change leftStacks M N s (leftPlacement M N i).1 = (s i).map (leftPlacement M N i).2
  by_cases h : i = M.k₁
  · subst i
    rw [leftPlacement, dif_pos rfl]
    exact (List.map_id _).symm
  · rw [leftPlacement, dif_neg h]
    exact (List.map_id _).symm

private theorem rightStacks_get_placement (s : Stacks N.Γ) (j : N.K) :
    rightStacks M N bridge s (rightPlacement M N bridge j).1 =
      (s j).map (rightPlacement M N bridge j).2 := by
  by_cases h : j = N.k₀
  · subst j
    rw [rightPlacement, dif_pos rfl]
    rfl
  · rw [rightPlacement, dif_neg h]
    exact (List.map_id _).symm

private theorem get_transport {J V : Type} {A : J → Type} (s : Stacks A) (xs : List V)
    {j k : J} (h : j = k) (e : V ≃ A j) (hs : s j = xs.map e) :
    s k = xs.map (h ▸ e : V ≃ A k) := by
  cases h
  exact hs

@[simp] theorem rightStacks_get (s : Stacks N.Γ) (j : N.K) :
    rightStacks M N bridge s (rightIndex M N j) = (s j).map (rightAlphabet M N bridge j) :=
  get_transport (rightStacks M N bridge s) (s j) (rightPlacement_index M N bridge j)
    (rightPlacement M N bridge j).2 (rightStacks_get_placement M N bridge s j)

private theorem leftStacks_off (s : Stacks M.Γ) (k : Index M N)
    (h : k ∉ Set.range (leftIndex M N)) : leftStacks M N s k = [] := by
  cases k with
  | none => exact (h ⟨M.k₁, leftIndex_shared M N⟩).elim
  | some k =>
    cases k with
    | inl i => exact (h ⟨i, leftIndex_private M N i.2⟩).elim
    | inr j => rfl

private theorem rightStacks_off (s : Stacks N.Γ) (k : Index M N)
    (h : k ∉ Set.range (rightIndex M N)) : rightStacks M N bridge s k = [] := by
  cases k with
  | none => exact (h ⟨N.k₀, rightIndex_shared M N⟩).elim
  | some k =>
    cases k with
    | inl i => rfl
    | inr j => exact (h ⟨j, rightIndex_private M N j.2⟩).elim

private theorem embed_update {I J : Type} [DecidableEq I] [DecidableEq J]
    {A : I → Type} {B : J → Type} (idx : I ↪ J)
    (alphabet : ∀ i, A i ≃ B (idx i)) (embed : Stacks A → Stacks B)
    (get : ∀ s i, embed s (idx i) = (s i).map (alphabet i))
    (off : ∀ s j, j ∉ Set.range idx → embed s j = [])
    (s : Stacks A) (i : I) (xs : List (A i)) :
    embed (Function.update s i xs) =
      Function.update (embed s) (idx i) (xs.map (alphabet i)) := by
  funext j
  classical
  by_cases hj : j ∈ Set.range idx
  · obtain ⟨k, rfl⟩ := hj
    by_cases hki : k = i
    · subst k
      simp [get]
    · rw [get, Function.update_of_ne hki, Function.update_of_ne (fun h => hki (idx.injective h)), get]
  · rw [off _ _ hj, Function.update_of_ne (fun eq => hj ⟨i, eq.symm⟩), off _ _ hj]

theorem leftStacks_update (s : Stacks M.Γ) (i : M.K) (xs : List (M.Γ i)) :
    leftStacks M N (Function.update s i xs) =
      Function.update (leftStacks M N s) (leftIndex M N i) (xs.map (leftAlphabet M N i)) :=
  embed_update (leftIndex M N) (leftAlphabet M N) (leftStacks M N)
    (leftStacks_get M N) (leftStacks_off M N) s i xs

theorem rightStacks_update (s : Stacks N.Γ) (j : N.K) (xs : List (N.Γ j)) :
    rightStacks M N bridge (Function.update s j xs) =
      Function.update (rightStacks M N bridge s) (rightIndex M N j)
        (xs.map (rightAlphabet M N bridge j)) :=
  embed_update (rightIndex M N) (rightAlphabet M N bridge) (rightStacks M N bridge)
    (rightStacks_get M N bridge) (rightStacks_off M N bridge) s j xs

/-- Stacks with only one specified stack occupied. -/
def only {K : Type} [DecidableEq K] {A : K → Type} (i : K) (xs : List (A i)) :
    Stacks A := fun k => if h : k = i then h.symm ▸ xs else []

@[simp] theorem only_self {K : Type} [DecidableEq K] {A : K → Type}
    (i : K) (xs : List (A i)) : only i xs i = xs := by simp [only]

@[simp] theorem only_other {K : Type} [DecidableEq K] {A : K → Type}
    {i k : K} (h : k ≠ i) (xs : List (A i)) : only i xs k = [] := by simp [only, h]

theorem initList_stacks (xs : List (M.Γ M.k₀)) : (initList M xs).stk = only M.k₀ xs := by
  funext k
  by_cases h : k = M.k₀
  · subst k
    simp [initList, only]
  · simp [initList, only, h]

theorem haltList_stacks (xs : List (M.Γ M.k₁)) : (haltList M xs).stk = only M.k₁ xs := by
  funext k
  by_cases h : k = M.k₁
  · subst k
    simp [haltList, only]
  · simp [haltList, only, h]

theorem only_eq_update {K : Type} [DecidableEq K] {A : K → Type} (i : K) (xs : List (A i)) :
    only i xs = Function.update (fun k => ([] : List (A k))) i xs := by
  funext k
  by_cases h : k = i
  · subst k; simp
  · simp [h, Function.update_of_ne]

theorem leftStacks_only (i : M.K) (xs : List (M.Γ i)) :
    leftStacks M N (only i xs) = only (leftIndex M N i) (xs.map (leftAlphabet M N i)) := by
  simp only [only_eq_update, leftStacks_update]
  congr 1
  funext k
  rcases k with (_ | (i | j)) <;> rfl

theorem rightStacks_only (j : N.K) (xs : List (N.Γ j)) :
    rightStacks M N bridge (only j xs) =
      only (rightIndex M N j) (xs.map (rightAlphabet M N bridge j)) := by
  simp only [only_eq_update, rightStacks_update]
  congr 1
  funext k
  rcases k with (_ | (i | j)) <;> rfl

theorem leftStacks_init (xs : List (M.Γ M.k₀)) :
    leftStacks M N (initList M xs).stk =
      only (leftIndex M N M.k₀) (xs.map (leftAlphabet M N M.k₀)) := by
  rw [initList_stacks, leftStacks_only]

theorem rightStacks_halt (xs : List (N.Γ N.k₁)) :
    rightStacks M N bridge (haltList N xs).stk =
      only (rightIndex M N N.k₁) (xs.map (rightAlphabet M N bridge N.k₁)) := by
  rw [haltList_stacks, rightStacks_only]

theorem stacks_bridge (xs : List (M.Γ M.k₁)) :
    leftStacks M N (haltList M xs).stk =
      rightStacks M N bridge (initList N (xs.map bridge)).stk := by
  rw [haltList_stacks, initList_stacks]
  funext k
  rcases k with (_ | (i | j))
  · change only M.k₁ xs M.k₁ = (only N.k₀ (xs.map bridge) N.k₀).map bridge.symm
    simp [List.map_map, Function.comp_def]
  · change only M.k₁ xs i = []
    exact only_other i.2 xs
  · change [] = only N.k₀ (xs.map bridge) j
    exact (only_other j.2 _).symm

end Turing.MachineStacks
