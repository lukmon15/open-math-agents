import ExtremalCliqueIso
import Mathlib.Combinatorics.SimpleGraph.Maps

/-! Present a graph with a marked clique as two summands. -/

namespace GraphIsoResearch.ExtCliquePresentation

variable {V W : Type*}

abbrev Inside (C : Finset V) := {v : V // v ∈ C}
abbrev Outside (C : Finset V) := {v : V // v ∉ C}

/-- The graph induced on the complement of the marked clique. -/
def outside (G : SimpleGraph V) (C : Finset V) : SimpleGraph (Outside C) :=
  G.comap Subtype.val

variable [DecidableEq V]

def presentation (C : Finset V) : Inside C ⊕ Outside C ≃ V :=
  Equiv.sumCompl (fun v => v ∈ C)

def split (G : SimpleGraph V) (C : Finset V) : SimpleGraph (Inside C ⊕ Outside C) :=
  G.comap (presentation C)

def splitIso (G : SimpleGraph V) (C : Finset V) : split G C ≃g G :=
  SimpleGraph.Iso.comap (presentation C) G

@[simp] theorem split_adj_outside (G : SimpleGraph V) (C : Finset V) (x y : Outside C) :
    (split G C).Adj (.inr x) (.inr y) ↔ (outside G C).Adj x y := Iff.rfl

theorem split_clique (G : SimpleGraph V) (C : Finset V) (clique : G.IsClique C)
    (x y : Inside C) : (split G C).Adj (.inl x) (.inl y) ↔ x ≠ y := by
  change G.Adj x.val y.val ↔ x ≠ y
  exact ⟨fun h eq => h.ne (congrArg Subtype.val eq),
    fun h => clique x.property y.property (fun eq => h (Subtype.ext eq))⟩

theorem split_degree_card (G : SimpleGraph V) (C : Finset V)
    (x : Inside C ⊕ Outside C) :
    Nat.card ((split G C).neighborSet x) =
      Nat.card (G.neighborSet (presentation C x)) :=
  Nat.card_congr ((splitIso G C).mapNeighborSet x)

variable [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

instance splitAdjDecidable (C : Finset V) : DecidableRel (split G C).Adj :=
  fun x y => inferInstanceAs (Decidable (G.Adj (presentation C x) (presentation C y)))

instance outsideAdjDecidable (C : Finset V) : DecidableRel (outside G C).Adj :=
  fun x y => inferInstanceAs (Decidable (G.Adj x.val y.val))

theorem split_degree (C : Finset V) (x : Inside C ⊕ Outside C) :
    (split G C).degree x = G.degree (presentation C x) := by
  rw [← SimpleGraph.card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card,
    split_degree_card, Nat.card_eq_fintype_card, SimpleGraph.card_neighborSet_eq_degree]

theorem split_unique_external (C : Finset V) (clique : G.IsClique C)
    (degree : ∀ c : Inside C, G.degree c.val = C.card) (c : Inside C) :
    ∃! x : Outside C, (split G C).Adj (.inl c) (.inr x) := by
  obtain ⟨x, hx, huniq⟩ := NearClique.unique_external G C clique c.property (degree c)
  exact ⟨⟨x, hx.1⟩, hx.2, fun y hy => Subtype.ext (huniq y.val ⟨y.property, hy⟩)⟩

variable [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj]

/-- For two cliques of size the common degree, extend the specific exterior
isomorphism to the full graphs. -/
theorem lift_extends (C : Finset V) (D : Finset W) {d : ℕ}
    (cc : G.IsClique C) (cd : H.IsClique D) (nc : C.card = d) (nd : D.card = d)
    (rg : ∀ x, G.degree x = d) (rh : ∀ x, H.degree x = d)
    (e : outside G C ≃g outside H D) :
    ∃ f : G ≃g H, ∀ x : Outside C, f x.val = (e x).val := by
  let es : ExtremalCliqueIso.outside (split G C) ≃g
      ExtremalCliqueIso.outside (split H D) := e
  obtain ⟨f, iso, hiso⟩ := ExtremalCliqueIso.extends_of_outside_iso (split G C) (split H D)
    (split_clique G C cc) (split_clique H D cd)
    (by simpa [Inside] using nc) (by simpa [Inside] using nd)
    (fun x => (split_degree G C x).trans (rg _))
    (fun x => (split_degree H D x).trans (rh _)) es
  refine ⟨(splitIso G C).symm.trans (iso.trans (splitIso H D)), fun x => ?_⟩
  have eq : iso (.inr x) = .inr (e x) := congrFun (congrArg Equiv.toFun hiso) (.inr x)
  have onOutside : ((splitIso G C).symm) x.val = .inr x :=
    (splitIso G C).symm_apply_eq.mpr rfl
  change (splitIso H D) (iso ((splitIso G C).symm x.val)) = _
  rw [onOutside, eq]
  rfl

theorem lift (C : Finset V) (D : Finset W) {d : ℕ}
    (cc : G.IsClique C) (cd : H.IsClique D) (nc : C.card = d) (nd : D.card = d)
    (rg : ∀ x, G.degree x = d) (rh : ∀ x, H.degree x = d)
    (e : Nonempty (outside G C ≃g outside H D)) :
    Nonempty (G ≃g H) := by
  obtain ⟨e⟩ := e
  obtain ⟨f, _⟩ := lift_extends G H C D cc cd nc nd rg rh e
  exact ⟨f⟩

end GraphIsoResearch.ExtCliquePresentation
