import LiftOverlap
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

/-! A scalable sparse sign graph with no coincident open neighborhoods. -/

namespace GraphIsoResearch.RobustTwinBlocks

open SimpleGraph

abbrev Leaf := Fin 3 × Fin 4
abbrev Block := Fin 4 ⊕ Leaf

/-- Each leaf sees a cyclic interval of one, two, or three consecutive centers. -/
def incident (c : Fin 4) (l : Leaf) : Prop :=
  (c.val + 4 - l.2.val) % 4 < l.1.val + 1

instance incidentDecidable (c : Fin 4) (l : Leaf) : Decidable (incident c l) :=
  inferInstanceAs (Decidable ((c.val + 4 - l.2.val) % 4 < l.1.val + 1))

def block : SimpleGraph Block where
  Adj u v := match u, v with
    | .inl c, .inr l => incident c l
    | .inr l, .inl c => incident c l
    | _, _ => False
  symm := ⟨by intro u v; cases u <;> cases v <;> exact id⟩
  loopless := ⟨by intro u; cases u <;> exact id⟩

instance blockDecidable : DecidableRel block.Adj
  | .inl c, .inr l => incidentDecidable c l
  | .inr l, .inl c => incidentDecidable c l
  | .inl _, .inl _ | .inr _, .inr _ => inferInstanceAs (Decidable False)

set_option maxRecDepth 4000 in
theorem block_degree_le : ∀ v : Block, block.degree v ≤ 6 := by decide

set_option maxRecDepth 4000 in
theorem block_no_isolates : ∀ v : Block, ∃ w, block.Adj v w := by decide

set_option maxRecDepth 4000 in
theorem block_rows_distinct :
    ∀ u v : Block, u ≠ v → ∃ w, ¬ (block.Adj u w ↔ block.Adj v w) := by decide

theorem block_edge : block.Adj (.inl 0) (.inr (0,0)) := by decide

/-- All edges stay inside a block. -/
def copies (t : ℕ) : SimpleGraph (Fin t × Block) where
  Adj u v := u.1 = v.1 ∧ block.Adj u.2 v.2
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.2.ne rfl⟩

instance copiesDecidable (t : ℕ) : DecidableRel (copies t).Adj :=
  fun u v => inferInstanceAs (Decidable (u.1 = v.1 ∧ block.Adj u.2 v.2))

private def leafEquiv : Fin 12 ≃ Leaf := (@finProdFinEquiv 3 4).symm

def blockNumber : Fin 16 ≃ Block :=
  (@finSumFinEquiv 4 12).symm.trans (Equiv.sumCongr (Equiv.refl _) leafEquiv)

def numbering (t : ℕ) : Fin (16*t) ≃ Fin t × Block :=
  (finCongr (Nat.mul_comm 16 t)).trans
    (finProdFinEquiv.symm.trans ((Equiv.refl _).prodCongr blockNumber))

def sign (t : ℕ) : SimpleGraph (Fin (16*t)) := (copies t).comap (numbering t)

instance signDecidable (t : ℕ) : DecidableRel (sign t).Adj :=
  fun u v => inferInstanceAs (Decidable ((copies t).Adj (numbering t u) (numbering t v)))

def numbered (t : ℕ) : sign t ≃g copies t := SimpleGraph.Iso.comap (numbering t) (copies t)

private def neighbors (t : ℕ) (u : Fin t × Block) :
    (copies t).neighborSet u ≃ block.neighborSet u.2 where
  toFun x := ⟨x.val.2, x.property.2⟩
  invFun x := ⟨(u.1, x.val), rfl, x.property⟩
  left_inv x := by
    apply Subtype.ext
    exact Prod.ext x.property.1 rfl
  right_inv _ := rfl

theorem sign_degree_le (t : ℕ) (u : Fin (16*t)) : (sign t).degree u ≤ 6 := by
  rw [← SimpleGraph.card_neighborSet_eq_degree,
    Fintype.card_congr ((numbered t).mapNeighborSet u)]
  change Fintype.card ((copies t).neighborSet (numbering t u)) ≤ 6
  rw [Fintype.card_congr (neighbors t (numbering t u)), SimpleGraph.card_neighborSet_eq_degree]
  exact block_degree_le (numbering t u).2

theorem sign_no_isolates (t : ℕ) (u : Fin (16*t)) : ∃ v, (sign t).Adj u v := by
  obtain ⟨v, hv⟩ := block_no_isolates (numbering t u).2
  refine ⟨(numbering t).symm ((numbering t u).1,v), ?_⟩
  change (copies t).Adj (numbering t u) (numbering t ((numbering t).symm _))
  rw [Equiv.apply_symm_apply]
  exact ⟨rfl,hv⟩

private theorem copies_rows_distinct (t : ℕ) (u v : Fin t × Block) (different : u ≠ v) :
    ∃ w, ¬ ((copies t).Adj u w ↔ (copies t).Adj v w) := by
  by_cases same : u.1 = v.1
  · obtain ⟨w, hw⟩ := block_rows_distinct u.2 v.2 (fun eq => different (Prod.ext same eq))
    exact ⟨(u.1,w), by simpa [copies,same] using hw⟩
  · obtain ⟨w, hw⟩ := block_no_isolates u.2
    exact ⟨(u.1,w), fun rows => same ((rows.mp ⟨rfl,hw⟩).1.symm)⟩

theorem sign_rows_distinct (t : ℕ) (u v : Fin (16*t)) (different : u ≠ v) :
    ∃ w, ¬ ((sign t).Adj u w ↔ (sign t).Adj v w) := by
  obtain ⟨w, hw⟩ := copies_rows_distinct t (numbering t u) (numbering t v)
    ((numbering t).injective.ne different)
  refine ⟨(numbering t).symm w, ?_⟩
  change ¬ ((copies t).Adj (numbering t u) (numbering t ((numbering t).symm w)) ↔
    (copies t).Adj (numbering t v) (numbering t ((numbering t).symm w)))
  rwa [Equiv.apply_symm_apply]

theorem sign_openDistinct (t : ℕ) (u v : Fin (16*t))
    (rows : ∀ w, (sign t).Adj u w ↔ (sign t).Adj v w) : u = v := by
  by_contra different
  obtain ⟨w, hw⟩ := sign_rows_distinct t u v different
  exact hw (rows w)

/-- Explicit pairwise disjoint sign edges, one in every block. -/
def matching (t : ℕ) : Fin t × Bool ↪ Fin (16*t) where
  toFun x := (numbering t).symm (x.1, if x.2 then .inr (0,0) else .inl 0)
  inj' := by
    intro x y e
    have he := (numbering t).symm.injective e
    refine Prod.ext (congrArg (fun z : Fin t × Block => z.1) he) ?_
    have hv := congrArg (fun z : Fin t × Block => z.2) he
    rcases x with ⟨i,b⟩
    rcases y with ⟨j,c⟩
    cases b <;> cases c <;> simp_all

theorem matching_edge (t : ℕ) (i : Fin t) :
    (sign t).Adj (matching t (i,false)) (matching t (i,true)) := by
  change (copies t).Adj (numbering t ((numbering t).symm (i,.inl 0)))
    (numbering t ((numbering t).symm (i,.inr (0,0))))
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact ⟨rfl,block_edge⟩

private def leafNumber (t : ℕ) : Fin (12*t) ≃ Fin t × Leaf :=
  (finCongr (Nat.mul_comm 12 t)).trans
    (finProdFinEquiv.symm.trans ((Equiv.refl _).prodCongr leafEquiv))

/-- Every leaf in every block can be placed on the same sheet, giving a
clique on 12 vertices per block. -/
def liftClique (t : ℕ) :
    (⊤ : SimpleGraph (Fin (12*t))) ↪g LiftOverlap.lift (sign t) where
  toEmbedding := {
    toFun i := ((numbering t).symm ((leafNumber t i).1,.inr (leafNumber t i).2),false)
    inj' := by
      intro i j eq
      have he := (numbering t).symm.injective (congrArg Prod.fst eq)
      apply (leafNumber t).injective
      refine Prod.ext (congrArg (fun z : Fin t × Block => z.1) he) ?_
      exact Sum.inr.inj (congrArg (fun z : Fin t × Block => z.2) he) }
  map_rel_iff' := by
    intro i j
    let v (q : Fin (12*t)) : Fin t × Block := ((leafNumber t q).1, Sum.inr (leafNumber t q).2)
    have inj : Function.Injective v := by
      intro x y h
      apply (leafNumber t).injective
      refine Prod.ext (congrArg (fun z : Fin t × Block => z.1) h) ?_
      exact Sum.inr.inj (congrArg (fun z : Fin t × Block => z.2) h)
    change ((numbering t).symm (v i) ≠ (numbering t).symm (v j) ∧
      (false ≠ false ↔ (copies t).Adj (numbering t ((numbering t).symm (v i)))
        (numbering t ((numbering t).symm (v j))))) ↔ i ≠ j
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    have hn : ¬ (copies t).Adj (v i) (v j) := fun h => h.2
    simp [hn, (numbering t).symm.injective.eq_iff, inj.eq_iff]

theorem lift_order (t : ℕ) : Fintype.card (Fin (16*t) × Bool) = 32*t := by
  simp
  omega

end GraphIsoResearch.RobustTwinBlocks
