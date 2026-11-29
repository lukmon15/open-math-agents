import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fintype.Prod

/-! Common-neighbor counts recover the two sheets of a complete-graph lift
when the graph of sign-changing edges has sufficiently small maximum degree. -/

namespace GraphIsoResearch.LiftOverlap

variable {N : ℕ}

/-- The signed complete-graph lift. A sign edge crosses sheets and every
other distinct pair in the base stays within each sheet. -/
def lift (G : SimpleGraph (Fin N)) : SimpleGraph (Fin N × Bool) where
  Adj u v := u.1 ≠ v.1 ∧ (u.2 ≠ v.2 ↔ G.Adj u.1 v.1)
  symm.symm := by
    intro u v h
    exact ⟨h.1.symm, (ne_comm.trans h.2).trans (G.adj_comm u.1 v.1)⟩
  loopless.irrefl := fun _ h => h.1 rfl

instance (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] : DecidableRel (lift G).Adj :=
  fun u v => inferInstanceAs (Decidable (u.1 ≠ v.1 ∧ (u.2 ≠ v.2 ↔ G.Adj u.1 v.1)))

/-- The common neighbors of two vertices, as a finset. -/
def overlap {V : Type*} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj] (u v : V) :
    Finset V := Finset.univ.filter fun w => H.Adj u w ∧ H.Adj v w

@[simp] theorem mem_overlap {V : Type*} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]
    {u v w : V} : w ∈ overlap H u v ↔ H.Adj u w ∧ H.Adj v w := by
  simp [overlap]

theorem overlap_card_congr {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) (u v : V) :
    (overlap H (e u) (e v)).card = (overlap G u v).card := by
  have h : (overlap G u v).map e.toEquiv.toEmbedding = overlap H (e u) (e v) := by
    ext w
    constructor
    · intro hw
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hw
      change e x ∈ overlap H (e u) (e v)
      simpa only [mem_overlap, e.map_rel_iff] using hx
    · intro hw
      refine Finset.mem_map.mpr ⟨e.symm w, ?_, e.apply_symm_apply w⟩
      have hx : e.symm w ∈ overlap G u v ↔ e (e.symm w) ∈ overlap H (e u) (e v) := by
        simp only [mem_overlap, e.map_rel_iff]
      exact hx.mpr (by simpa using hw)
  rw [← h, Finset.card_map]

theorem opposite_sheet_bound (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] {d : ℕ}
    (bound : ∀ w, G.degree w ≤ d) (u v : Fin N) {a b : Bool} (distinct : a ≠ b) :
    (overlap (lift G) (u, a) (v, b)).card ≤ 2 * d := by
  let A := (G.neighborFinset v).image (fun j => (j, a))
  let B := (G.neighborFinset u).image (fun j => (j, b))
  have sub : overlap (lift G) (u, a) (v, b) ⊆ A ∪ B := by
    rintro ⟨j, c⟩ hw
    obtain ⟨hu, hv⟩ := (mem_overlap _).1 hw
    change u ≠ j ∧ (a ≠ c ↔ G.Adj u j) at hu
    change v ≠ j ∧ (b ≠ c ↔ G.Adj v j) at hv
    by_cases h : c = a
    · subst c
      exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j, by simpa using hv.2.mp distinct.symm, rfl⟩)
    · have he : c = b := by
        cases a <;> cases b <;> cases c <;> simp_all
      subst c
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, by simpa using hu.2.mp distinct, rfl⟩)
  have ha : A.card ≤ d := Finset.card_image_le.trans (by simpa using bound v)
  have hb : B.card ≤ d := Finset.card_image_le.trans (by simpa using bound u)
  have hc := (Finset.card_le_card sub).trans (Finset.card_union_le A B)
  omega

theorem same_sheet_bound (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] {d : ℕ}
    (bound : ∀ w, G.degree w ≤ d) (u v : Fin N) (a : Bool) :
    N ≤ (overlap (lift G) (u, a) (v, a)).card + 2 * d + 2 := by
  let bad : Finset (Fin N) := ({u, v} ∪ G.neighborFinset u) ∪ G.neighborFinset v
  let clean := Finset.univ \ bad
  have endpoints : ({u, v} : Finset (Fin N)).card ≤ 2 := by
    exact Finset.card_insert_le _ _ |>.trans (by simp)
  have bad_bound : bad.card ≤ 2 * d + 2 := by
    have first := Finset.card_union_le ({u, v} : Finset (Fin N)) (G.neighborFinset u)
    have second := Finset.card_union_le ({u, v} ∪ G.neighborFinset u) (G.neighborFinset v)
    have hu : (G.neighborFinset u).card ≤ d := by simpa using bound u
    have hv : (G.neighborFinset v).card ≤ d := by simpa using bound v
    change (({u, v} ∪ G.neighborFinset u) ∪ G.neighborFinset v).card ≤ 2 * d + 2
    omega
  have sub : clean.image (fun j => (j, a)) ⊆ overlap (lift G) (u, a) (v, a) := by
    intro w hw
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hw
    have h : j ≠ u ∧ j ≠ v ∧ ¬G.Adj u j ∧ ¬G.Adj v j := by
      simpa [clean, bad, not_or, and_assoc] using hj
    apply (mem_overlap _).2
    change (u ≠ j ∧ (a ≠ a ↔ G.Adj u j)) ∧ (v ≠ j ∧ (a ≠ a ↔ G.Adj v j))
    simp [h.1.symm, h.2.1.symm, h.2.2.1, h.2.2.2]
  have image_card : (clean.image (fun j => (j, a))).card = clean.card :=
    Finset.card_image_of_injective _ (fun x y h => congrArg Prod.fst h)
  have hc := Finset.card_le_card sub
  rw [image_card] at hc
  have eq : clean.card + bad.card = N := by
    simpa [clean] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ bad)
  omega

/-- Equality of the two sheet bits can be read from the uncolored lift. -/
theorem same_sheet_iff (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] {d : ℕ}
    (bound : ∀ w, G.degree w ≤ d) (large : 4 * d + 2 < N) (u v : Fin N × Bool) :
    u.2 = v.2 ↔ u = v ∨ 2 * d < (overlap (lift G) u v).card := by
  obtain ⟨u, a⟩ := u
  obtain ⟨v, b⟩ := v
  change a = b ↔ (u, a) = (v, b) ∨ 2 * d < (overlap (lift G) (u, a) (v, b)).card
  constructor
  · rintro rfl
    have h := same_sheet_bound G bound u v a
    exact Or.inr (by omega)
  · rintro (h | h)
    · exact congrArg Prod.snd h
    · by_contra ne
      have h' := opposite_sheet_bound G bound u v ne
      omega

end GraphIsoResearch.LiftOverlap
