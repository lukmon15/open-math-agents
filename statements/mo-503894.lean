import Mathlib

/-!
# Area of triangles in non-Pappian finite affine planes

Source: https://mathoverflow.net/questions/503894
Credit: @lightsmite

Problem posed by Taras Banakh (MathOverflow, 15 November 2025). An affine plane `(X, 𝓛)` is a set `X`
with a family `𝓛` of subsets (lines) such that two distinct points lie on a unique line, through a
point off a line `L` there is a unique line disjoint from `L`, and some three points lie on no common
line. A triangle is an ordered triple `abc ∈ X³` of non-collinear points. Two triangles `a₁a₂a₃` and
`b₁b₂b₃` have the same base and height (`a ⊠ b`) if there are distinct `i, j, k ∈ {1, 2, 3}` with
`aᵢ = bᵢ`, `aⱼ = bⱼ` and `\overline{aₖbₖ} ∩ \overline{aᵢaⱼ} = ∅`, where `\overline{aₖbₖ} = {aₖ}` if
`aₖ = bₖ`. Two triangles have the same area if they are joined by a chain
`abc = τ₀ ⊠ τ₁ ⊠ ⋯ ⊠ τₙ = xyz`.

Problem. Is it true that any triangles in a non-Pappian finite affine plane have the same area?
(Computer calculations reported in the question confirm this for the known non-Pappian affine
planes of small order.) The affirmative answer is stated below.

Formalization notes:
* `join 𝓛 p q` is the source's `\overline{pq}`: `{p}` if `p = q`, otherwise the intersection of
  the lines through `p` and `q`, which in an affine plane is the unique line through them.
* Triangles are maps `Fin 3 → X`; the index `i : Fin 3` plays the role of the source's `i + 1`.
* `⊠` is defined between triangles, as in the source's Definition 1, and "same area" is its
  reflexive-transitive closure (`n = 0` allowed), as in Definition 2.
* Pappian: for lines `L, L'` and distinct `a, b, c ∈ L \ L'`, distinct `a', b', c' ∈ L' \ L`,
  `\overline{ab'} ∩ \overline{a'b} = ∅ = \overline{bc'} ∩ \overline{b'c}` implies
  `\overline{ac'} ∩ \overline{a'c} = ∅`.
* Sanity check (Python, same definitions): in the coordinate planes over `𝔽₃` and `𝔽₅` the "same
  area" classes are exactly the classes of equal determinant (2 and 4 classes), as the source
  states; the nearfield plane of order 9 satisfies the axioms, is not Pappian, and all its
  466560 triangles have the same area.
-/

namespace OMA.S_mo_503894

variable {X : Type*}

/-- The axioms of an affine plane for the family of lines `𝓛`. -/
def IsAffinePlane (𝓛 : Set (Set X)) : Prop :=
  (∀ x y : X, x ≠ y → ∃! L : Set X, L ∈ 𝓛 ∧ x ∈ L ∧ y ∈ L) ∧
  (∀ L ∈ 𝓛, ∀ x : X, x ∉ L → ∃! M : Set X, M ∈ 𝓛 ∧ x ∈ M ∧ M ∩ L = ∅) ∧
  (∃ x y z : X, ∀ L ∈ 𝓛, ¬ ({x, y, z} : Set X) ⊆ L)

open Classical in
/-- The source's `\overline{pq}`: the line through `p` and `q` if `p ≠ q`, and `{p}` if `p = q`. -/
noncomputable def join (𝓛 : Set (Set X)) (p q : X) : Set X :=
  if p = q then {p} else ⋂₀ {L : Set X | L ∈ 𝓛 ∧ p ∈ L ∧ q ∈ L}

/-- A triangle: an ordered triple of points lying on no common line. -/
def IsTriangle (𝓛 : Set (Set X)) (t : Fin 3 → X) : Prop :=
  ∀ L ∈ 𝓛, ¬ ∀ m : Fin 3, t m ∈ L

/-- Definition 1: the triangles `a` and `b` have the same base and height (`a ⊠ b`). -/
def SameBaseHeight (𝓛 : Set (Set X)) (a b : Fin 3 → X) : Prop :=
  IsTriangle 𝓛 a ∧ IsTriangle 𝓛 b ∧
    ∃ i j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ a i = b i ∧ a j = b j ∧
      join 𝓛 (a k) (b k) ∩ join 𝓛 (a i) (a j) = ∅

/-- Definition 2: `a` and `b` have the same area if `a = τ₀ ⊠ τ₁ ⊠ ⋯ ⊠ τₙ = b`. -/
def SameArea (𝓛 : Set (Set X)) (a b : Fin 3 → X) : Prop :=
  Relation.ReflTransGen (SameBaseHeight 𝓛) a b

/-- The affine plane `(X, 𝓛)` is Pappian. -/
def IsPappian (𝓛 : Set (Set X)) : Prop :=
  ∀ L ∈ 𝓛, ∀ L' ∈ 𝓛, ∀ a b c a' b' c' : X,
    a ∈ L \ L' → b ∈ L \ L' → c ∈ L \ L' → a' ∈ L' \ L → b' ∈ L' \ L → c' ∈ L' \ L →
    a ≠ b → a ≠ c → b ≠ c → a' ≠ b' → a' ≠ c' → b' ≠ c' →
    join 𝓛 a b' ∩ join 𝓛 a' b = ∅ → join 𝓛 b c' ∩ join 𝓛 b' c = ∅ →
    join 𝓛 a c' ∩ join 𝓛 a' c = ∅

theorem main :
    ∀ (X : Type) [Finite X] (𝓛 : Set (Set X)), IsAffinePlane 𝓛 → ¬ IsPappian 𝓛 →
      ∀ a b : Fin 3 → X, IsTriangle 𝓛 a → IsTriangle 𝓛 b → SameArea 𝓛 a b := by
  sorry

end OMA.S_mo_503894
