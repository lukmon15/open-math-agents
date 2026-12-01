import Mathlib

/-!
# Two simple cases of quantifier elimination for Heyting algebras

Source: https://mathoverflow.net/questions/375150 (მამუკა ჯიბლაძე, 29 October 2020)
Credit: @sobrien032

Question (MathOverflow 375150, მამუკა ჯიბლაძე, 2020; updated 2021).
First part:
"Given a pair of elements $p,p'$ in a Heyting algebra $H$, when can they be written as
$p=q\lor\neg q$ and $p'=q'\lor\neg q'$ with $q\land q'=\bot$?
Is it possible to eliminate existential quantifiers here too?"
Second part (update):
"Can one eliminate the existential quantifier from the following formula (in the language of
Heyting algebras):
$$\exists x\ p = (q\land x)\lor\neg(q\land x)$$"

`main` states the affirmative answer to both questions: both formulas admit quantifier elimination
in the first-order language of Heyting algebras.

Conventions and definitions:
* `heytingLanguage` is the standard first-order algebraic language of Heyting algebras, consisting
  of constants `⊥` and `⊤`, unary pseudocomplement `¬` (`compl`), binary operations `⊓`, `⊔`, `⇨`
  (`himp`), and the built-in equality relation of first-order logic. In every Heyting algebra,
  `⊤ = ⊥ ⇨ ⊥`, `aᶜ = a ⇨ ⊥`, and the lattice order `a ≤ b` is quantifier-free definable as
  `a ⊓ b = a`, so adding `≤` or omitting `⊤` and `¬` yields the same class of quantifier-free
  definable predicates.
* `heytingStructure` equips every Mathlib `HeytingAlgebra H` with its canonical
  `heytingLanguage.Structure H`.
* `CanEliminatePair` asserts that there is a quantifier-free first-order formula
  `φ : heytingLanguage.Formula (Fin 2)` (`φ.IsQF`, with no extra parameters or quantifiers) that
  realizes `∃ q q' : H, p = q ⊔ qᶜ ∧ p' = q' ⊔ q'ᶜ ∧ q ⊓ q' = ⊥` for all `H : Type` with
  `[HeytingAlgebra H]` and all `p, p' : H`.
* `CanEliminateMeet` asserts that there is a quantifier-free first-order formula
  `ψ : heytingLanguage.Formula (Fin 2)` (`ψ.IsQF`) that realizes
  `∃ x : H, p = (q ⊓ x) ⊔ (q ⊓ x)ᶜ` for all `H : Type` with `[HeytingAlgebra H]` and all
  `p, q : H`.
* Quantifying over `H : Type` is equivalent to quantifying over Heyting algebras in all universes
  by the downward Löwenheim-Skolem theorem, since `heytingLanguage` is countable. Also, for an
  existential formula in the universal theory of Heyting algebras, equivalence to a
  quantifier-free formula is equivalent (by Łoś-Tarski) to equivalence to a universal formula
  (a first-order condition involving no existential quantifier).
* What was omitted: the introductory motivation from Intuitionistic Propositional Logic and the
  single-variable fact `∃ q, p = q ⊔ qᶜ ↔ pᶜ = ⊥` are background context; the informal phrasing
  "when can they be written as ...?" is formalized via the explicit quantifier-elimination
  question "Is it possible to eliminate existential quantifiers here too?".
-/

namespace OMA.S_mo_375150

/-- Function symbols of the first-order language of Heyting algebras:
constants `⊥` and `⊤`, unary `¬`, and binary `⊓`, `⊔`, `⇨`. -/
inductive HeytingFunc : ℕ → Type
  | bot : HeytingFunc 0
  | top : HeytingFunc 0
  | compl : HeytingFunc 1
  | inf : HeytingFunc 2
  | sup : HeytingFunc 2
  | himp : HeytingFunc 2

/-- The first-order algebraic language of Heyting algebras. -/
def heytingLanguage : FirstOrder.Language :=
  { Functions := HeytingFunc
    Relations := fun _ => Empty }

/-- The canonical `heytingLanguage`-structure on any `HeytingAlgebra`. -/
instance heytingStructure (H : Type) [HeytingAlgebra H] : heytingLanguage.Structure H where
  funMap
    | .bot, _ => ⊥
    | .top, _ => ⊤
    | .compl, x => (x 0)ᶜ
    | .inf, x => x 0 ⊓ x 1
    | .sup, x => x 0 ⊔ x 1
    | .himp, x => x 0 ⇨ x 1
  RelMap r := Empty.elim r

/-- First question: the existential quantifiers in
`∃ q q', p = q ⊔ qᶜ ∧ p' = q' ⊔ q'ᶜ ∧ q ⊓ q' = ⊥` can be eliminated in the language of Heyting
algebras. -/
def CanEliminatePair : Prop :=
  ∃ φ : heytingLanguage.Formula (Fin 2),
    φ.IsQF ∧
      ∀ (H : Type) [HeytingAlgebra H] (p p' : H),
        φ.Realize ![p, p'] ↔
          ∃ q q' : H, p = q ⊔ qᶜ ∧ p' = q' ⊔ q'ᶜ ∧ q ⊓ q' = ⊥

/-- Second question (update): the existential quantifier in
`∃ x, p = (q ⊓ x) ⊔ (q ⊓ x)ᶜ` can be eliminated in the language of Heyting algebras. -/
def CanEliminateMeet : Prop :=
  ∃ ψ : heytingLanguage.Formula (Fin 2),
    ψ.IsQF ∧
      ∀ (H : Type) [HeytingAlgebra H] (p q : H),
        ψ.Realize ![p, q] ↔
          ∃ x : H, p = (q ⊓ x) ⊔ (q ⊓ x)ᶜ

/-- Both existential formulas admit quantifier elimination in the first-order language of
Heyting algebras. -/
theorem main : CanEliminatePair ∧ CanEliminateMeet := by
  sorry

end OMA.S_mo_375150
