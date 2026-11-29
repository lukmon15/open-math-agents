import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Abel

/-! Attaching a private path of length two at every vertex removes the adjacency
eigenvalue minus one, independently of the original adjacency operator. -/

namespace GraphIsoResearch.PendantPaths

section Algebra

variable {X : Type*} [AddCommGroup X]

/-- The adjacency action plus identity on the three layers has an explicit inverse. -/
def shiftedEquiv (A : X → X) : X × X × X ≃ X × X × X where
  toFun v := (v.1 + A v.1 + v.2.1, v.1 + v.2.1 + v.2.2, v.2.1 + v.2.2)
  invFun v :=
    let x := v.2.1 - v.2.2
    let y := v.1 - x - A x
    (x, y, v.2.2 - y)
  left_inv := by
    rintro ⟨x, y, z⟩
    have hx : x + y + z - (y + z) = x := by abel
    simp only [hx]
    refine Prod.ext ?_ ?_
    · rfl
    · apply Prod.ext <;> abel
  right_inv := by
    rintro ⟨a, b, c⟩
    apply Prod.ext
    · change b - c + A (b - c) + (a - (b - c) - A (b - c)) = a
      abel
    · apply Prod.ext <;> dsimp <;> abel

end Algebra

variable {V W : Type*}

/-- Vertices in each of the three layers are indexed by the original vertex. -/
abbrev Vertex (V : Type*) := V ⊕ (V ⊕ V)

/-- Retain the base edges and attach a private two-edge path at each base vertex. -/
def decorate (G : SimpleGraph V) : SimpleGraph (Vertex V) where
  Adj u v := match u, v with
    | .inl u, .inl v => G.Adj u v
    | .inl u, .inr (.inl v) | .inr (.inl v), .inl u => u = v
    | .inr (.inl u), .inr (.inr v) | .inr (.inr v), .inr (.inl u) => u = v
    | _, _ => False
  symm.symm := by
    rintro (u | (u | u)) (v | (v | v)) h
    · exact h.symm
    all_goals exact h
  loopless.irrefl := by
    rintro (u | (u | u))
    · exact G.irrefl
    all_goals exact id

instance [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    DecidableRel (decorate G).Adj
  | .inl u, .inl v => inferInstanceAs (Decidable (G.Adj u v))
  | .inl u, .inr (.inl v) | .inr (.inl v), .inl u =>
      inferInstanceAs (Decidable (u = v))
  | .inr (.inl u), .inr (.inr v) | .inr (.inr v), .inr (.inl u) =>
      inferInstanceAs (Decidable (u = v))
  | .inl _, .inr (.inr _) | .inr (.inr _), .inl _ |
      .inr (.inl _), .inr (.inl _) | .inr (.inr _), .inr (.inr _) => isFalse id

/-- Any isomorphism of base graphs lifts to the decoration. -/
def decorateIso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    decorate G ≃g decorate H where
  toEquiv := e.toEquiv.sumCongr (e.toEquiv.sumCongr e.toEquiv)
  map_rel_iff' := by
    rintro (u | (u | u)) (v | (v | v))
    · exact e.map_rel_iff
    all_goals first | exact e.injective.eq_iff | rfl

private def Leaf (G : SimpleGraph V) (u : V) : Prop :=
  Subsingleton (G.neighborSet u)

private def Middle (G : SimpleGraph V) (u : V) : Prop :=
  ¬ Leaf G u ∧ ∃ v, G.Adj u v ∧ Leaf G v

private theorem not_leaf {G : SimpleGraph V} {u a b : V}
    (ha : G.Adj u a) (hb : G.Adj u b) (hne : a ≠ b) : ¬ Leaf G u := by
  intro h
  exact hne (congrArg Subtype.val (h.elim ⟨a, ha⟩ ⟨b, hb⟩))

private theorem endpoint_leaf (G : SimpleGraph V) (v : V) :
    Leaf (decorate G) (.inr (.inr v)) := by
  constructor
  rintro ⟨a | (a | a), ha⟩ ⟨b | (b | b), hb⟩
  all_goals
    first
    | exact False.elim ha
    | exact False.elim hb
    | change a = v at ha
      change b = v at hb
      subst a
      subst b
      rfl

private theorem middle_nonleaf (G : SimpleGraph V) (v : V) :
    ¬ Leaf (decorate G) (.inr (.inl v)) :=
  not_leaf (a := .inl v) (b := .inr (.inr v)) rfl rfl (by simp)

private theorem middle_is_middle (G : SimpleGraph V) (v : V) :
    Middle (decorate G) (.inr (.inl v)) :=
  ⟨middle_nonleaf G v, ⟨.inr (.inr v), rfl, endpoint_leaf G v⟩⟩

private theorem base_not_middle (G : SimpleGraph V) (v : V) :
    ¬ Middle (decorate G) (.inl v) := by
  rintro ⟨_, w | (w | w), h, hl⟩
  · exact not_leaf (a := .inl v) (b := .inr (.inl w)) ((G.adj_comm v w).mp h) rfl (by simp) hl
  · exact middle_nonleaf G w hl
  · exact False.elim h

private def middleVertices (G : SimpleGraph V) :
    V ≃ {v // Middle (decorate G) v} where
  toFun v := ⟨.inr (.inl v), middle_is_middle G v⟩
  invFun
    | ⟨.inl v, h⟩ => (base_not_middle G v h).elim
    | ⟨.inr (.inl v), _⟩ => v
    | ⟨.inr (.inr v), h⟩ => (h.1 (endpoint_leaf G v)).elim
  left_inv _ := rfl
  right_inv := by
    rintro ⟨v | (v | v), h⟩
    · exact (base_not_middle G v h).elim
    · rfl
    · exact (h.1 (endpoint_leaf G v)).elim

private theorem leaf_iso {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ≃g H) (v : V) : Leaf G v ↔ Leaf H (f v) :=
  (f.mapNeighborSet v).subsingleton_congr

private theorem middle_iso {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ≃g H) (v : V) : Middle G v ↔ Middle H (f v) := by
  unfold Middle
  apply and_congr (not_congr (leaf_iso f v))
  constructor
  · rintro ⟨w, ha, hl⟩
    exact ⟨f w, f.map_rel_iff.mpr ha, (leaf_iso f w).mp hl⟩
  · rintro ⟨w, ha, hl⟩
    refine ⟨f.symm w, f.map_rel_iff.mp ?_, (leaf_iso f (f.symm w)).mpr ?_⟩
    · simpa only [f.apply_symm_apply] using ha
    · simpa only [f.apply_symm_apply] using hl

private def NeighborEdge (G : SimpleGraph V) (u v : V) : Prop :=
  ∃ a b, G.Adj u a ∧ G.Adj v b ∧ G.Adj a b

private theorem neighborEdge_map {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ≃g H) {u v : V} (h : NeighborEdge G u v) : NeighborEdge H (f u) (f v) := by
  obtain ⟨a, b, h₁, h₂, h₃⟩ := h
  exact ⟨f a, f b, f.map_rel_iff.mpr h₁, f.map_rel_iff.mpr h₂, f.map_rel_iff.mpr h₃⟩

private theorem adjacency_iff_neighborEdge (G : SimpleGraph V) (u v : V) :
    G.Adj u v ↔ NeighborEdge (decorate G) (.inr (.inl u)) (.inr (.inl v)) := by
  constructor
  · intro h
    exact ⟨.inl u, .inl v, rfl, rfl, h⟩
  · rintro ⟨a | (a | a), b | (b | b), ha, hb, hab⟩
    · change a = u at ha
      change b = v at hb
      subst a; subst b; exact hab
    all_goals first | exact False.elim ha | exact False.elim hb | exact False.elim hab

/-- The middle layer is intrinsic, and adjacency between its neighbors determines
the original graph even when an original vertex was isolated. -/
def recoverIso {G : SimpleGraph V} {H : SimpleGraph W} (f : decorate G ≃g decorate H) :
    G ≃g H := by
  let eH := middleVertices H
  let sub := f.toEquiv.subtypeEquiv (middle_iso f)
  let e := (middleVertices G).trans (sub.trans eH.symm)
  have mid (u : V) : f (.inr (.inl u)) = .inr (.inl (e u)) := by
    have eq := eH.apply_symm_apply (sub (middleVertices G u))
    exact (congrArg Subtype.val eq).symm
  refine ⟨e, ?_⟩
  intro u v
  rw [adjacency_iff_neighborEdge H, adjacency_iff_neighborEdge G, ← mid u, ← mid v]
  refine ⟨fun h => ?_, neighborEdge_map f⟩
  simpa using neighborEdge_map f.symm h

theorem decorate_iso_iff (G : SimpleGraph V) (H : SimpleGraph W) :
    Nonempty (decorate G ≃g decorate H) ↔ Nonempty (G ≃g H) :=
  ⟨fun ⟨e⟩ => ⟨recoverIso e⟩, fun ⟨e⟩ => ⟨decorateIso e⟩⟩

theorem vertex_count [Fintype V] : Fintype.card (Vertex V) = 3 * Fintype.card V := by
  simp only [Fintype.card_sum]
  omega

section GraphOperator

open scoped BigOperators

variable [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Split a vector into its base, middle, and endpoint coordinates. -/
def splitVector : (Vertex V → ℚ) ≃ (V → ℚ) × (V → ℚ) × (V → ℚ) where
  toFun f := (fun v => f (.inl v), fun v => f (.inr (.inl v)), fun v => f (.inr (.inr v)))
  invFun v := Sum.elim v.1 (Sum.elim v.2.1 v.2.2)
  left_inv := by intro f; funext v; rcases v with (_ | (_ | _)) <;> rfl
  right_inv := by rintro ⟨x, y, z⟩; rfl

/-- The adjacency matrix of the decoration is exactly the three-layer operator. -/
theorem shifted_formula (f : Vertex V → ℚ) :
    splitVector (((decorate G).adjMatrix ℚ).mulVecLin f + f) =
      shiftedEquiv (G.adjMatrix ℚ).mulVecLin (splitVector f) := by
  let x (v : V) := f (.inl v)
  let y (v : V) := f (.inr (.inl v))
  let z (v : V) := f (.inr (.inr v))
  have row (u : Vertex V) :
      ((decorate G).adjMatrix ℚ).mulVecLin f u =
        ∑ v, if (decorate G).Adj u v then f v else 0 := by
    rw [Matrix.mulVecLin_apply, SimpleGraph.adjMatrix_mulVec_apply,
      SimpleGraph.neighborFinset_eq_filter, Finset.sum_filter]
  have base (u : V) :
      ((decorate G).adjMatrix ℚ).mulVecLin f (.inl u) = (G.adjMatrix ℚ).mulVecLin x u + y u := by
    rw [row, Fintype.sum_sum_type, Fintype.sum_sum_type]
    change (∑ v, if G.Adj u v then x v else 0) + ((∑ v, if u = v then y v else 0) +
      (∑ _ : V, (0 : ℚ))) = _
    rw [Matrix.mulVecLin_apply, SimpleGraph.adjMatrix_mulVec_apply,
      SimpleGraph.neighborFinset_eq_filter, Finset.sum_filter]
    simp
  have middle (u : V) :
      ((decorate G).adjMatrix ℚ).mulVecLin f (.inr (.inl u)) = x u + z u := by
    rw [row, Fintype.sum_sum_type, Fintype.sum_sum_type]
    change (∑ v, if v = u then x v else 0) + ((∑ _ : V, (0 : ℚ)) +
      (∑ v, if u = v then z v else 0)) = _
    simp
  have endpoint (u : V) :
      ((decorate G).adjMatrix ℚ).mulVecLin f (.inr (.inr u)) = y u := by
    rw [row, Fintype.sum_sum_type, Fintype.sum_sum_type]
    change (∑ _ : V, (0 : ℚ)) + ((∑ v, if v = u then y v else 0) +
      (∑ _ : V, (0 : ℚ))) = _
    simp
  apply Prod.ext
  · funext u
    change ((decorate G).adjMatrix ℚ).mulVecLin f (.inl u) + x u =
      x u + (G.adjMatrix ℚ).mulVecLin x u + y u
    rw [base]
    abel
  · apply Prod.ext
    · funext u
      change ((decorate G).adjMatrix ℚ).mulVecLin f (.inr (.inl u)) + y u =
        x u + y u + z u
      rw [middle]
      abel
    · funext u
      change ((decorate G).adjMatrix ℚ).mulVecLin f (.inr (.inr u)) + z u = y u + z u
      rw [endpoint]

/-- The adjacency operator of the decorated graph, shifted by the identity. -/
abbrev shiftedOperator : (Vertex V → ℚ) →ₗ[ℚ] (Vertex V → ℚ) :=
  ((decorate G).adjMatrix ℚ).mulVecLin + LinearMap.id

/-- The shifted adjacency operator of the decorated graph is bijective. -/
theorem shifted_bijective : Function.Bijective (shiftedOperator G) := by
  let e := splitVector.trans ((shiftedEquiv (G.adjMatrix ℚ).mulVecLin).trans splitVector.symm)
  have h : ⇑(shiftedOperator G) = ⇑e := by
    funext f
    apply splitVector.injective
    rw [shiftedOperator, LinearMap.add_apply, LinearMap.id_apply, shifted_formula]
    exact (splitVector.apply_symm_apply _).symm
  rw [h]
  exact e.bijective

theorem shifted_kernel_eq_bot : LinearMap.ker (shiftedOperator G) = ⊥ :=
  LinearMap.ker_eq_bot.mpr (shifted_bijective G).1

end GraphOperator

end GraphIsoResearch.PendantPaths
