import Mathlib.Data.Fintype.Basic

/-! Why the two-candidate 2-SAT construction does not extend directly to a
third possible image. Every existential projection of a 2-CNF is closed under
coordinatewise majority. Three cyclic assignments force an equal pair of bit strings, independently
of the common encoding used for possible images. -/

namespace GraphIsoResearch.MatchingConstraints

def majority (a b c : Bool) : Bool := (a && b) || (b && c) || (c && a)

private theorem majority_cycle (a b c : Bool) : majority a b c = majority b c a := by
  cases a <;> cases b <;> cases c <;> rfl

/-- A literal is a variable and the value making it true. -/
abbrev Literal (I : Type*) := I × Bool
abbrev Clause (I : Type*) := Literal I × Literal I

def holds {I : Type*} (q : Clause I) (x : I → Bool) : Prop :=
  x q.1.1 = q.1.2 ∨ x q.2.1 = q.2.2

private theorem clause_majority {I : Type*} (q : Clause I) (a b c : I → Bool)
    (ha : holds q a) (hb : holds q b) (hc : holds q c) :
    holds q (fun i => majority (a i) (b i) (c i)) := by
  obtain ⟨⟨i,s⟩,j,t⟩ := q
  change a i = s ∨ a j = t at ha
  change b i = s ∨ b j = t at hb
  change c i = s ∨ c j = t at hc
  change majority (a i) (b i) (c i) = s ∨ majority (a j) (b j) (c j) = t
  rcases ha with ha|ha <;> rcases hb with hb|hb <;> rcases hc with hc|hc <;>
    simp [ha, hb, hc, majority] <;> cases s <;> cases t <;> simp_all

def pairInput {I : Type*} (a b : I → Bool) : I ⊕ I → Bool := Sum.elim a b

/-- A representation may use any auxiliary Boolean variables. -/
def represented {I J : Type*} (formula : Set (Clause ((I ⊕ I) ⊕ J)))
    (x : I ⊕ I → Bool) : Prop :=
  ∃ aux : J → Bool, ∀ q ∈ formula, holds q (Sum.elim x aux)

theorem represented_majority {I J : Type*} (formula : Set (Clause ((I ⊕ I) ⊕ J)))
    {a b c : I ⊕ I → Bool} (ha : represented formula a) (hb : represented formula b)
    (hc : represented formula c) :
    represented formula (fun i => majority (a i) (b i) (c i)) := by
  obtain ⟨xa,ha⟩ := ha
  obtain ⟨xb,hb⟩ := hb
  obtain ⟨xc,hc⟩ := hc
  refine ⟨fun j => majority (xa j) (xb j) (xc j), ?_⟩
  intro q hq
  have h := clause_majority q _ _ _ (ha q hq) (hb q hq) (hc q hq)
  convert h using 1
  funext i
  cases i <;> rfl

/-- If the median of three codewords is itself a codeword, a 2-CNF cannot
represent disequality even just on valid codes. For arbitrary encodings the
next theorem handles the stronger specification that also rejects invalid codes. -/
theorem no_disequality_at_valid_median {A I J : Type*} (code : A → I → Bool)
    {u v w m : A} (huv : u ≠ v) (hvw : v ≠ w) (hwu : w ≠ u)
    (hm : ∀ i, majority (code u i) (code v i) (code w i) = code m i)
    (formula : Set (Clause ((I ⊕ I) ⊕ J))) :
    ¬ ∀ x y, represented formula (pairInput (code x) (code y)) ↔ x ≠ y := by
  intro spec
  have h := represented_majority formula ((spec u v).mpr huv) ((spec v w).mpr hvw)
    ((spec w u).mpr hwu)
  have he : (fun i => majority (pairInput (code u) (code v) i)
        (pairInput (code v) (code w) i) (pairInput (code w) (code u) i)) =
      pairInput (code m) (code m) := by
    funext i
    rcases i with i|i
    · exact hm i
    · exact (majority_cycle _ _ _).symm.trans (hm i)
  exact (spec m m).mp (he ▸ h) rfl

/-- An arbitrary bit encoding cannot avoid an accepted diagonal bit string
once three cyclic pairs of distinct labels are accepted. The diagonal string
can be an invalid codeword. -/
theorem cyclic_pairs_force_diagonal {I J : Type*}
    (formula : Set (Clause ((I ⊕ I) ⊕ J))) (a b c : I → Bool)
    (hab : represented formula (pairInput a b)) (hbc : represented formula (pairInput b c))
    (hca : represented formula (pairInput c a)) :
    ∃ d, represented formula (pairInput d d) := by
  refine ⟨fun i => majority (a i) (b i) (c i), ?_⟩
  have h := represented_majority formula hab hbc hca
  convert h using 1
  funext i
  rcases i with i|i
  · rfl
  · exact majority_cycle _ _ _

end GraphIsoResearch.MatchingConstraints
