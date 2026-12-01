import Mathlib

/-!
# Greatest element of ^I W

Source: https://mathoverflow.net/questions/337484
Credit: @xor2k

The question (MathOverflow 337484) reads:
  Let $\mathfrak{g}$ be a finite dimensional complex semisimple Lie algebra with Cartan subalgebra
  $\mathfrak{h}$. Let $W$ be the associated Weyl group and let $\Phi$ be its root system. We write
  $\Phi^+$ for the set of positive roots in $\Phi$.
  Fix a subset of simple roots $I$. We define
  ${}^IW := \{w\in W: w<s_\alpha w \ \text{for all }\alpha\in I\}$,
  where $<$ is the Bruhat ordering on $W$.
  According to Section 3.2 of KOSTANT MODULES IN BLOCKS OF CATEGORY $\mathcal{O}_S$
  [https://arxiv.org/pdf/math/0604336.pdf]:
  ${}^IW$ is an interval (i.e., it has a least and a greatest element).
  It is obviously that $e$ is the least element of ${}^IW$. How to show the fact that ${}^IW$ also
  has a greatest element? I have read Deodhar's paper mentioned in Section 3.2, but I cannot find a
  proof for that.
  Maybe it is a silly question, in my opinion, the statement '${}^IW$ is an interval with least
  element $u$ and greatest element $v$' means the following:
  ${}^I W=[u,v]:=\{x\in{}^IW: u\le x \le v\}$, where $\le$ is the Bruhat ordering.
  I understand a finite Coxeter group contains a unique longest word (which is a maximal
  element), but I think the $v$ in my interpretation is the maximum element: $x\le v$ for all
  $x\in {}^IW$, which may not equal to the maximal element $w_0$: $w_0\le x\implies x=w_0$. Is my
  interpretation correct or not?
(Double quotes of the post are replaced by single quotes.)

What is stated: the fact the asker wants shown (How to show the fact that ^I W also has a greatest
element?), in the asker's own reading of greatest element: there is an element v of ^I W with
x <= v in the Bruhat order for every x of ^I W (a maximum of ^I W, not only a maximal element).
So the statement also answers the last question of the post with yes: ^I W has a maximum in that
sense. The least element (the identity, which the asker calls obvious) is not stated. The asker's
displayed equation, that ^I W is the set of all x of ^I W between u and v, holds by definition
once u is a least and v a greatest element, and is not stated. Whether the quoted paper means by
interval the stronger property that ^I W contains every element of W between u and v is not
asked in the post and not stated.

Reading choices.
* Generality: the statement is for every finite Coxeter system (`CoxeterSystem M W` with `W`
  finite) and every set `I` of indices of simple reflections. The Weyl group of a finite
  dimensional complex semisimple Lie algebra, with the reflections in the simple roots, is a
  finite Coxeter system, its Bruhat order and its length function are those of the Coxeter system,
  and a set of simple roots is a set of indices; so the statement contains the case of the
  question (the asker also argues with finite Coxeter groups). Mathlib has no bridge from the Weyl
  group of a root system to `CoxeterSystem`, so the Weyl group case is not stated separately.
* Bruhat order: Mathlib has none, so it is defined here in the standard way (Humphreys, Reflection
  groups and Coxeter groups, 5.9; Bjorner and Brenti, Combinatorics of Coxeter groups, Definition
  2.1.1): u <= w if there is a chain u = a_0, a_1, ..., a_k = w in which every a_(j+1) = a_j * t_j
  for a reflection t_j (a conjugate of a simple reflection, `CoxeterSystem.IsReflection`) and
  length a_j < length a_(j+1). This is `Relation.ReflTransGen` of the one step relation. Since
  a * t = (a * t * a⁻¹) * a, taking t on the left gives the same order.
* The strict order u < w is: u <= w and u is different from w.
* ^I W is written exactly as in the question: all w with w < s_i * w (Bruhat order, left
  multiplication) for all i in I.
-/

namespace OMA.S_mo_337484

/-- The Bruhat order of a Coxeter system: the reflexive transitive closure of the relation
`a → a * t`, where `t` is a reflection and the length goes up. -/
def BruhatLE {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (u w : W) : Prop :=
  Relation.ReflTransGen
    (fun a b : W => ∃ t : W, cs.IsReflection t ∧ b = a * t ∧ cs.length a < cs.length b) u w

/-- The strict Bruhat order. -/
def BruhatLT {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (u w : W) : Prop :=
  BruhatLE cs u w ∧ u ≠ w

/-- The set `^I W` of the question: all `w` with `w < s_i * w` in the Bruhat order for all
`i ∈ I`. -/
def leftQuotient {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (I : Set B) : Set W :=
  {w | ∀ i ∈ I, BruhatLT cs w (cs.simple i * w)}

/-- In a finite Coxeter group, `^I W` has a greatest element in the Bruhat order. -/
theorem main : ∀ {B W : Type*} [Group W] [Finite W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (I : Set B),
    ∃ v ∈ leftQuotient cs I, ∀ x ∈ leftQuotient cs I, BruhatLE cs x v := by
  sorry

end OMA.S_mo_337484
