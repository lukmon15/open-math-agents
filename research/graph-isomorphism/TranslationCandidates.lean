import TranslationBlocks
import Mathlib.Data.Finset.Card

/-! Simultaneous block compatibility and candidate shifts for partial domains. -/

namespace GraphIsoResearch.TranslationCandidates

open TranslationBlocks

variable {I : Type*}

def ternary (p q r : Word I) : Word I := xor p (xor q r)

/-- A local block can restrict different coordinates of any common shift vector. -/
theorem simultaneous_ternary
    {B : Type*} {L R V : B → Type*}
    (left : ∀ b, L b → I) (right : ∀ b, R b → I)
    (F G : ∀ b, Word (L b) → Word (R b) → V b) {p q r : Word I}
    (hp : ∀ b, Compatible (F b) (G b) (p ∘ left b, p ∘ right b))
    (hq : ∀ b, Compatible (F b) (G b) (q ∘ left b, q ∘ right b))
    (hr : ∀ b, Compatible (F b) (G b) (r ∘ left b, r ∘ right b)) :
    ∀ b, Compatible (F b) (G b)
      (ternary p q r ∘ left b, ternary p q r ∘ right b) := by
  intro b
  exact compatible_ternary (hp b) (hq b) (hr b)

theorem simultaneous_stabilizer_zero
    {B : Type*} {L R V : B → Type*}
    (left : ∀ b, L b → I) (right : ∀ b, R b → I)
    (G : ∀ b, Word (L b) → Word (R b) → V b) :
    ∀ b, Compatible (G b) (G b)
      ((fun _ => false) ∘ left b, (fun _ => false) ∘ right b) :=
  fun b => stabilizer_zero (G b)

theorem simultaneous_stabilizer_xor
    {B : Type*} {L R V : B → Type*}
    (left : ∀ b, L b → I) (right : ∀ b, R b → I)
    (G : ∀ b, Word (L b) → Word (R b) → V b) {p q : Word I}
    (hp : ∀ b, Compatible (G b) (G b) (p ∘ left b, p ∘ right b))
    (hq : ∀ b, Compatible (G b) (G b) (q ∘ left b, q ∘ right b)) :
    ∀ b, Compatible (G b) (G b) (xor p q ∘ left b, xor p q ∘ right b) :=
  fun b => stabilizer_add (hp b) (hq b)

/-- With one solution fixed, simultaneous compatibility is exactly its translate
of the common stabilizer. Using option-valued blocks includes specified sign
domains whose unknown entries must be preserved as unknown. -/
theorem simultaneous_coset_iff
    {B : Type*} {L R V : B → Type*}
    (left : ∀ b, L b → I) (right : ∀ b, R b → I)
    (F G : ∀ b, Word (L b) → Word (R b) → V b) {p q : Word I}
    (hp : ∀ b, Compatible (F b) (G b) (p ∘ left b, p ∘ right b)) :
    (∀ b, Compatible (F b) (G b) (q ∘ left b, q ∘ right b)) ↔
      (∀ b, Compatible (G b) (G b) (xor q p ∘ left b, xor q p ∘ right b)) := by
  exact forall_congr' fun b => coset_iff (hp b)

/-- Anchor at one source element. Each explicitly listed target gives one shift. -/
def candidates [DecidableEq (Word I)] (anchor : Word I) (T : Finset (Word I)) :
    Finset (Word I) :=
  T.image fun t => xor anchor t

theorem candidates_card [DecidableEq (Word I)] (anchor : Word I)
    (T : Finset (Word I)) : (candidates anchor T).card ≤ T.card :=
  Finset.card_image_le

/-- Enumeration already covers every shift taking the source subset into the target.
In particular it covers every shift mapping the source onto the target. -/
theorem mem_candidates [DecidableEq (Word I)] {anchor p : Word I}
    {S T : Finset (Word I)} (ha : anchor ∈ S)
    (h : ∀ s ∈ S, xor p s ∈ T) :
    p ∈ candidates anchor T := by
  apply Finset.mem_image.mpr
  use xor p anchor, h anchor ha
  funext i
  change (anchor i ^^ (p i ^^ anchor i)) = p i
  cases anchor i <;> cases p i <;> decide

/-- For a nonempty source, filtering the anchor candidates by the exact
translated-set equality enumerates every valid shift. -/
theorem filter_candidates_iff [DecidableEq (Word I)] {anchor p : Word I}
    {S T : Finset (Word I)} (ha : anchor ∈ S) :
    p ∈ (candidates anchor T).filter (fun (s : Word I) => S.image (TranslationBlocks.xor s) = T) ↔
      S.image (TranslationBlocks.xor p) = T := by
  rw [Finset.mem_filter]
  refine ⟨And.right, fun hp => ⟨?_, hp⟩⟩
  apply mem_candidates ha
  intro s hs
  rw [← hp]
  exact Finset.mem_image_of_mem _ hs

theorem filtered_candidates_card [DecidableEq (Word I)] (anchor : Word I)
    (S T : Finset (Word I)) :
    ((candidates anchor T).filter
      (fun (p : Word I) => S.image (TranslationBlocks.xor p) = T)).card ≤ T.card :=
  (Finset.card_filter_le _ _).trans (candidates_card anchor T)

/-- An empty source gives no constraint when the target is empty and is
incompatible with any nonempty target. -/
theorem translate_empty_iff [DecidableEq (Word I)] (p : Word I)
    (T : Finset (Word I)) :
    (∅ : Finset (Word I)).image (TranslationBlocks.xor p) = T ↔ T = ∅ := by
  rw [Finset.image_empty, eq_comm]

end GraphIsoResearch.TranslationCandidates
