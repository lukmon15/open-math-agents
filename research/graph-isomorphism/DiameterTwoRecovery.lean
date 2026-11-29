import DiameterTwoSheet

/-! A common-neighbor gap recovers the sheets of the switched complete lift. -/

namespace GraphIsoResearch.DiameterTwoRecovery

open DiameterTwoSwitch LiftOverlap

variable {n m : ℕ}

private def crossCandidates (S : SimpleGraph (Fin n)) [DecidableRel S.Adj]
    (x : Clone n) (b : Bool) : Finset (Vertex n) :=
  insert (x, b) (((S.neighborFinset x.1).product Finset.univ).image (fun y => (y, b)))

private theorem mem_crossCandidates (S : SimpleGraph (Fin n)) [DecidableRel S.Adj]
    {x y : Clone n} {a b : Bool} (different : a ≠ b)
    (h : (switched S).Adj (x, a) (y, b)) : (y, b) ∈ crossCandidates S x b := by
  rcases h with ⟨eq, _⟩ | ⟨_, sign, _⟩
  · change x = y at eq
    subst y
    exact Finset.mem_insert_self _ _
  · apply Finset.mem_insert_of_mem
    exact Finset.mem_image.mpr
      ⟨y, Finset.mem_product.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr (sign.mp different),
        Finset.mem_univ _⟩, rfl⟩

private theorem crossCandidates_card (S : SimpleGraph (Fin n)) [DecidableRel S.Adj] {d : ℕ}
    (bound : ∀ u, S.degree u ≤ d) (x : Clone n) (b : Bool) :
    (crossCandidates S x b).card ≤ 4 * d + 1 := by
  let t : Finset (Clone n) := (S.neighborFinset x.1).product Finset.univ
  have ht : t.card ≤ 4 * d := by
    dsimp [t]
    rw [Finset.card_product, SimpleGraph.card_neighborFinset_eq_degree]
    have count : (Finset.univ : Finset Tag).card = 4 := by decide
    rw [count]
    have hx := bound x.1
    omega
  change (insert (x, b) (t.image fun y => (y, b))).card ≤ 4 * d + 1
  exact (Finset.card_insert_le _ _).trans
    (Nat.add_le_add_right (Finset.card_image_le.trans ht) _)

/-- A common neighbor of vertices in opposite sheets must be a cross-sheet
neighbor of at least one of them. -/
theorem opposite_sheet_bound (S : SimpleGraph (Fin n)) [DecidableRel S.Adj] {d : ℕ}
    (bound : ∀ u, S.degree u ≤ d) (x y : Clone n) {a b : Bool} (different : a ≠ b) :
    (overlap (switched S) (x, a) (y, b)).card ≤ 8 * d + 2 := by
  have sub : overlap (switched S) (x, a) (y, b) ⊆ crossCandidates S x b ∪ crossCandidates S y a := by
    rintro ⟨w, c⟩ hw
    obtain ⟨hu, hv⟩ := (mem_overlap _).mp hw
    by_cases hc : c = a
    · subst c
      exact Finset.mem_union_right _ (mem_crossCandidates S (fun h => different h.symm) hv)
    · have eq : c = b := by cases a <;> cases b <;> cases c <;> simp_all
      subst c
      exact Finset.mem_union_left _ (mem_crossCandidates S different hu)
  have h := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  have hu := crossCandidates_card S bound x b
  have hv := crossCandidates_card S bound y a
  omega

/-- Below the overlap threshold the sheets are different, and above it they
are the same. This includes a vertex paired with itself. -/
theorem same_sheet_iff (S : SimpleGraph (Fin n)) [DecidableRel S.Adj] {d : ℕ}
    (bound : ∀ u, S.degree u ≤ d) (large : 16 * d + 6 < 4 * n)
    (u v : Vertex n) :
    u.2 = v.2 ↔ 8 * d + 2 < (overlap (switched S) u v).card := by
  obtain ⟨x, a⟩ := u
  obtain ⟨y, b⟩ := v
  change a = b ↔ _
  constructor
  · rintro rfl
    have h := DiameterTwoSwitch.same_sheet_bound S bound x y a
    omega
  · intro h
    by_contra different
    have h' := opposite_sheet_bound S bound x y different
    omega

/-- Every isomorphism preserves the sheet equivalence relation. -/
theorem iso_preserves_sheets {S : SimpleGraph (Fin n)} {T : SimpleGraph (Fin m)}
    [DecidableRel S.Adj] [DecidableRel T.Adj] {d : ℕ}
    (bs : ∀ u, S.degree u ≤ d) (bt : ∀ v, T.degree v ≤ d)
    (ns : 16 * d + 6 < 4 * n) (nt : 16 * d + 6 < 4 * m)
    (f : switched S ≃g switched T) (u v : Vertex n) :
    (f u).2 = (f v).2 ↔ u.2 = v.2 := by
  rw [same_sheet_iff T bt nt, same_sheet_iff S bs ns, overlap_card_congr f]

open DiameterTwoSheet (sheet)

/-- An isomorphism preserving the sheet relation restricts to an isomorphism
between the sheet of a specified vertex and its image sheet. -/
def restrictSheet {S : SimpleGraph (Fin n)} {T : SimpleGraph (Fin m)}
    (f : switched S ≃g switched T)
    (same : ∀ u v, (f u).2 = (f v).2 ↔ u.2 = v.2) (u : Vertex n) :
    sheet S u.2 ≃g sheet T (f u).2 := by
  have forward (x : Clone n) : ((f (x, u.2)).1, (f u).2) = f (x, u.2) :=
    Prod.ext rfl (((same (x, u.2) u).mpr rfl).symm)
  have backward (y : Clone m) : ((f.symm (y, (f u).2)).1, u.2) = f.symm (y, (f u).2) := by
    apply Prod.ext
    · rfl
    · symm
      apply (same (f.symm (y, (f u).2)) u).mp
      simp
  refine ⟨{
    toFun := fun x => (f (x, u.2)).1
    invFun := fun y => (f.symm (y, (f u).2)).1
    left_inv := fun x => ?_
    right_inv := fun y => ?_ }, ?_⟩
  · change (f.symm ((f (x, u.2)).1, (f u).2)).1 = x
    rw [forward]
    simp
  · change (f ((f.symm (y, (f u).2)).1, u.2)).1 = y
    rw [backward]
    simp
  · intro x y
    change (switched T).Adj ((f (x, u.2)).1, (f u).2) ((f (y, u.2)).1, (f u).2) ↔
      (switched S).Adj (x, u.2) (y, u.2)
    rw [forward, forward]
    exact f.map_rel_iff

/-- An arbitrary isomorphism of switched lifts yields an isomorphism of the
original sign graphs under the overlap hypotheses. -/
theorem reflects_iso {S : SimpleGraph (Fin n)} {T : SimpleGraph (Fin m)}
    [DecidableRel S.Adj] [DecidableRel T.Adj] {d : ℕ}
    (bs : ∀ u, S.degree u ≤ d) (bt : ∀ v, T.degree v ≤ d)
    (ns : 16 * d + 6 < 4 * n) (nt : 16 * d + 6 < 4 * m)
    (f : switched S ≃g switched T) : Nonempty (S ≃g T) := by
  let u : Vertex n := ((⟨0, by omega⟩, false, false), false)
  exact DiameterTwoSheet.recover (restrictSheet f (iso_preserves_sheets bs bt ns nt f) u)

end GraphIsoResearch.DiameterTwoRecovery
