import LiftAntipodes
import Mathlib.Data.Finset.Sort

/-! Recognize signed complete lifts through complementary closed rows. -/

namespace GraphIsoResearch.LiftRecognition

open SimpleGraph LiftAntipodes LiftOverlap

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem opposite_symm {u v : V} (h : Opposite G u v) : Opposite G v u := by
  classical
  intro w
  exact not_not.symm.trans (not_congr (h w)).symm

theorem opposite_ne {u v : V} (h : Opposite G u v) : u ≠ v := by
  rintro rfl
  have self := (mem_closedNeighbors G u u).mpr (Or.inl rfl)
  exact (h u).mp self self

theorem opposite_not_adj {u v : V} (h : Opposite G u v) : ¬ G.Adj u v := by
  intro uv
  exact (h v).mp ((mem_closedNeighbors G u v).mpr (Or.inr uv))
    ((mem_closedNeighbors G v v).mpr (Or.inl rfl))

variable {N : ℕ}

/-- Choose one representative from each antipodal pair and read the sign
graph as the complement of its induced sheet. -/
def reconstructed (e : Fin N × Bool ≃ V) : SimpleGraph (Fin N) :=
  (G.comap (fun i => e (i,false)))ᶜ

instance reconstructedDec (e : Fin N × Bool ≃ V) : DecidableRel (reconstructed G e).Adj :=
  fun i j => inferInstanceAs (Decidable (i ≠ j ∧ ¬ G.Adj (e (i,false)) (e (j,false))))

/-- An opposite pair at every base index is sufficient to reconstruct the
entire graph as a signed complete lift, for any orientation of the pairs. -/
def reconstruct (e : Fin N × Bool ≃ V)
    (paired : ∀ i, Opposite G (e (i,false)) (e (i,true))) :
    lift (reconstructed G e) ≃g G where
  toEquiv := e
  map_rel_iff' := by
    rintro ⟨i,a⟩ ⟨j,b⟩
    change G.Adj (e (i,a)) (e (j,b)) ↔
      i ≠ j ∧ (a ≠ b ↔ (reconstructed G e).Adj i j)
    by_cases same : i = j
    · subst j
      cases a <;> cases b
      · simp
      · simp [opposite_not_adj G (paired i)]
      · simp [opposite_not_adj G (opposite_symm G (paired i))]
      · simp
    have toAdj (a b : Bool) : e (j,b) ∈ closedNeighbors G (e (i,a)) ↔
        G.Adj (e (i,a)) (e (j,b)) := by
      rw [mem_closedNeighbors, or_iff_right_iff_imp]
      intro eq
      exact (same (congrArg Prod.fst (e.injective eq)).symm).elim
    obtain ⟨both, row, col⟩ := opposite_block G (paired i) (paired j)
    rw [toAdj, toAdj] at both
    rw [toAdj, toAdj] at row
    rw [toAdj, toAdj] at col
    have sign : (reconstructed G e).Adj i j ↔ ¬ G.Adj (e (i,false)) (e (j,false)) := by
      simp [reconstructed, SimpleGraph.compl_adj, same]
    classical
    cases a <;> cases b
    · simp [same, sign]
    · simpa [same, sign] using (not_congr col).symm
    · simpa [same, sign] using (not_congr row).symm
    · simpa [same, sign] using both.symm

/-- A signed complete lift has the two copies of each base vertex as opposites. -/
theorem lift_opposite (S : SimpleGraph (Fin N)) [DecidableRel S.Adj] (i : Fin N) :
    Opposite (lift S) (i,false) (i,true) := by
  rintro ⟨j,b⟩
  simp only [mem_closedNeighbors]
  change ((j,b) = (i,false) ∨ (i ≠ j ∧ (false ≠ b ↔ S.Adj i j))) ↔
    ¬ ((j,b) = (i,true) ∨ (i ≠ j ∧ (true ≠ b ↔ S.Adj i j)))
  by_cases eq : i = j
  · subst j
    cases b <;> simp
  · have ne : j ≠ i := Ne.symm eq
    cases b <;> simp [eq, ne]

/-- Oppositeness survives any graph isomorphism. -/
theorem opposite_map {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (e : G ≃g H) {u v : V}
    (h : Opposite G u v) : Opposite H (e u) (e v) := by
  intro w
  obtain ⟨w,rfl⟩ := e.surjective w
  simpa only [mem_closedNeighbors, e.injective.eq_iff, e.map_rel_iff] using h w

theorem lift_iff_pairing :
    (∃ S : SimpleGraph (Fin N), Nonempty (lift S ≃g G)) ↔
      ∃ e : Fin N × Bool ≃ V, ∀ i, Opposite G (e (i,false)) (e (i,true)) := by
  constructor
  · rintro ⟨S,⟨e⟩⟩
    classical
    exact ⟨e.toEquiv, fun i => opposite_map (lift S) G e (lift_opposite S i)⟩
  · rintro ⟨e, h⟩
    exact ⟨reconstructed G e, ⟨reconstruct G e h⟩⟩

section Automatic

variable {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]

def oppositeCheck (u v : Fin n) : Bool :=
  decide (closedNeighbors H u = (closedNeighbors H v)ᶜ)

theorem oppositeCheck_true (u v : Fin n) :
    oppositeCheck H u v = true ↔ Opposite H u v := by
  simp [oppositeCheck, LiftAntipodes.Opposite, Finset.ext_iff]

/-- Select the first vertex with the complementary closed row. -/
def mate (u : Fin n) : Fin n :=
  ((List.finRange n).find? (oppositeCheck H u)).getD u

theorem mate_opposite (u : Fin n) (existsOpp : ∃ v, Opposite H u v) :
    Opposite H u (mate H u) := by
  obtain ⟨v, hv⟩ := existsOpp
  unfold mate
  cases hf : (List.finRange n).find? (oppositeCheck H u) with
  | none => exact ((List.find?_eq_none.mp hf) v (List.mem_finRange v)
      ((oppositeCheck_true H u v).mpr hv)).elim
  | some w => exact (oppositeCheck_true H u w).mp (List.find?_some (p := oppositeCheck H u) hf)

/-- Check that the chosen opposites form a fixed-point-free involution. -/
def check : Bool :=
  decide (∀ u : Fin n, oppositeCheck H u (mate H u) = true ∧ mate H (mate H u) = u)

theorem check_eq_true :
    check H = true ↔ ∀ u : Fin n, Opposite H u (mate H u) ∧ mate H (mate H u) = u := by
  simp [check, oppositeCheck_true]

/-- When closed rows are distinct, any choice of an opposite is unique. -/
theorem check_of_opposites (distinct : Function.Injective (closedNeighbors H))
    (every : ∀ u, ∃ v, Opposite H u v) :
    check H = true := by
  apply (check_eq_true H).mpr
  intro u
  have h := mate_opposite H u (every u)
  refine ⟨h, distinct ?_⟩
  exact partners_twins H (mate_opposite H (mate H u) (every _)) (opposite_symm H h)

def representativesFrom (next : Fin n → Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun u => u < next u

private theorem mem_representativesFrom (next : Fin n → Fin n) (x : Fin n) :
    x ∈ representativesFrom next ↔ x < next x := by
  simp [representativesFrom]

/-- Use the smaller label in each matched pair as its representative. -/
def numberingFrom (next : Fin n → Fin n) (inv : Function.Involutive next)
    (ne : ∀ v, v ≠ next v) : Fin (representativesFrom next).card × Bool ≃ Fin n := by
  let rep : Fin (representativesFrom next).card ≃ {v // v ∈ representativesFrom next} :=
    ((representativesFrom next).orderIsoOfFin rfl).toEquiv
  let split : {v // v ∈ representativesFrom next} × Bool ≃ Fin n :=
    { toFun := fun p => if p.2 then next p.1.val else p.1.val
      invFun := fun v => if hv : v < next v then
        (⟨v, (mem_representativesFrom next v).mpr hv⟩,false)
        else (⟨next v,(mem_representativesFrom next _).mpr
          (by rw [inv]; exact lt_of_le_of_ne (le_of_not_gt hv) (ne v).symm)⟩,true)
      left_inv := by
        rintro ⟨⟨v,hv⟩,b⟩
        have before := (mem_representativesFrom next v).mp hv
        cases b
        · simp [before]
        · have after : ¬ next v < v := not_lt_of_gt before
          simp [after, inv v]
      right_inv := by
        intro v
        by_cases hv : v < next v
        · simp [hv]
        · simp [hv, inv v] }
  exact (rep.prodCongr (Equiv.refl Bool)).trans split

def representatives : Finset (Fin n) := representativesFrom (mate H)

def automaticNumbering (ok : check H = true) :
    Fin (representatives H).card × Bool ≃ Fin n :=
  numberingFrom (mate H) (fun v => ((check_eq_true H).mp ok v).2)
    (fun v => opposite_ne H ((check_eq_true H).mp ok v).1)

/-- On acceptance, the automatic pairing produces a checkable signed-lift representation. -/
def recover (ok : check H = true) :
    lift (reconstructed H (automaticNumbering H ok)) ≃g H := by
  apply reconstruct
  intro i
  let r := ((representatives H).orderIsoOfFin rfl i).val
  change Opposite H r (mate H r)
  exact ((check_eq_true H).mp ok r).1

theorem representatives_card (ok : check H = true) :
    2 * (representatives H).card = n := by
  have h := Fintype.card_congr (automaticNumbering H ok)
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at h
  omega

/-- The deterministic check is complete whenever closed rows are distinct. -/
theorem check_iff_isLift (distinct : Function.Injective (closedNeighbors H)) :
    check H = true ↔ ∃ (k : ℕ) (S : SimpleGraph (Fin k)), Nonempty (lift S ≃g H) := by
  constructor
  · intro ok
    exact ⟨_, _, ⟨recover H ok⟩⟩
  · rintro ⟨k, S, iso⟩
    obtain ⟨e, h⟩ := (lift_iff_pairing H).mp ⟨S, iso⟩
    apply check_of_opposites H distinct
    intro u
    obtain ⟨⟨i,b⟩,rfl⟩ := e.surjective u
    cases b
    · exact ⟨e (i,true), h i⟩
    · exact ⟨e (i,false), opposite_symm H (h i)⟩

/-- Vertices with the same closed row. -/
def sameRow (u : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun v => closedNeighbors H v = closedNeighbors H u

/-- Vertices with the complementary closed row. -/
def oppositeRow (u : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun v => oppositeCheck H u v)

@[simp] theorem mem_sameRow (u v : Fin n) :
    v ∈ sameRow H u ↔ closedNeighbors H v = closedNeighbors H u := by simp [sameRow]

@[simp] theorem mem_oppositeRow (u v : Fin n) :
    v ∈ oppositeRow H u ↔ Opposite H u v := by simp [oppositeRow, oppositeCheck_true]

def balancedCheck : Bool :=
  decide (∀ u : Fin n, (sameRow H u).card = (oppositeRow H u).card)

theorem balancedCheck_true :
    balancedCheck H = true ↔ ∀ u : Fin n, (sameRow H u).card = (oppositeRow H u).card := by
  simp [balancedCheck]

private def orderedMatch (A B : Finset (Fin n)) (same : A.card = B.card) :
    {x // x ∈ A} ≃ {x // x ∈ B} :=
  (A.orderIsoOfFin rfl).toEquiv.symm.trans
    ((finCongr same).trans (B.orderIsoOfFin rfl).toEquiv)

private theorem orderedMatch_inverse (A B : Finset (Fin n)) (same : A.card = B.card)
    (u : {x // x ∈ A}) :
    orderedMatch B A same.symm (orderedMatch A B same u) = u := by
  unfold orderedMatch
  simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
  have h (i : Fin A.card) : finCongr same.symm (finCongr same i) = i := by
    exact Fin.ext rfl
  rw [h, Equiv.apply_symm_apply]

/-- Match equal-rank labels within complementary rows, including repeated
rows. If the two multiplicities differ, return the original vertex. -/
def rankMate (u : Fin n) : Fin n :=
  if h : (sameRow H u).card = (oppositeRow H u).card then
    (orderedMatch (sameRow H u) (oppositeRow H u) h ⟨u,(mem_sameRow H u u).mpr rfl⟩).val
  else u

theorem paired_rows {u v : Fin n} (opp : Opposite H u v) :
    sameRow H v = oppositeRow H u ∧ oppositeRow H v = sameRow H u := by
  have eq {a b : Fin n} (h : Opposite H a b) :
      sameRow H b = oppositeRow H a := by
    ext w
    rw [mem_sameRow, mem_oppositeRow]
    constructor
    · intro same x
      simpa only [same] using h x
    · intro other
      exact partners_twins H other h
  exact ⟨eq opp,(eq (opposite_symm H opp)).symm⟩

theorem rankMate_opposite_of_balance (u : Fin n)
    (balance : (sameRow H u).card = (oppositeRow H u).card) :
    Opposite H u (rankMate H u) := by
  unfold rankMate
  rw [dif_pos balance]
  exact (mem_oppositeRow H _ _).mp (Subtype.property _)

theorem rankMate_opposite (ok : balancedCheck H = true) (u : Fin n) :
    Opposite H u (rankMate H u) :=
  rankMate_opposite_of_balance H u ((balancedCheck_true H).mp ok u)

theorem rankMate_balance_of_balance (u : Fin n)
    (balance : (sameRow H u).card = (oppositeRow H u).card) :
    (sameRow H (rankMate H u)).card = (oppositeRow H (rankMate H u)).card := by
  obtain ⟨a,b⟩ := paired_rows H (rankMate_opposite_of_balance H u balance)
  rw [a,b]
  exact balance.symm

theorem rankMate_of_imbalance (u : Fin n)
    (imbalance : (sameRow H u).card ≠ (oppositeRow H u).card) :
    rankMate H u = u := by
  rw [rankMate, dif_neg imbalance]

theorem rankMate_twice_of_balance (u : Fin n)
    (balance : (sameRow H u).card = (oppositeRow H u).card) :
    rankMate H (rankMate H u) = u := by
  let A := sameRow H u
  let B := oppositeRow H u
  let x : {w // w ∈ A} := ⟨u,(mem_sameRow H u u).mpr rfl⟩
  let y := orderedMatch A B balance x
  have uv : rankMate H u = y.val := by
    unfold rankMate
    rw [dif_pos balance]
  have paired : Opposite H u y.val := uv ▸ rankMate_opposite_of_balance H u balance
  have rows := paired_rows H paired
  have step (A' B' : Finset (Fin n)) (a : A' = B) (b : B' = A)
      (h : A'.card = B'.card) (w : {z // z ∈ A'}) (hw : w.val = y.val) :
      (orderedMatch A' B' h w).val = u := by
    subst A'
    subst B'
    have eq : w = y := Subtype.ext hw
    subst w
    exact congrArg Subtype.val (orderedMatch_inverse A B balance x)
  have yBalance : (sameRow H y.val).card = (oppositeRow H y.val).card := by
    rw [rows.1, rows.2]
    exact balance.symm
  rw [uv]
  unfold rankMate
  rw [dif_pos yBalance]
  exact step _ _ rows.1 rows.2 _ _ rfl

/-- Rank matching is an involution even for unbalanced graphs. Exceptional
vertices are mapped to themselves. -/
theorem rankMate_global_involutive : Function.Involutive (rankMate H) := by
  intro u
  by_cases balance : (sameRow H u).card = (oppositeRow H u).card
  · exact rankMate_twice_of_balance H u balance
  · rw [rankMate_of_imbalance H u balance, rankMate_of_imbalance H u balance]

theorem rankMate_involutive (ok : balancedCheck H = true) :
    Function.Involutive (rankMate H) :=
  fun u => rankMate_twice_of_balance H u ((balancedCheck_true H).mp ok u)

def balancedNumbering (ok : balancedCheck H = true) :
    Fin (representativesFrom (rankMate H)).card × Bool ≃ Fin n :=
  numberingFrom (rankMate H) (rankMate_involutive H ok)
    (fun u => opposite_ne H (rankMate_opposite H ok u))

def recoverBalanced (ok : balancedCheck H = true) :
    lift (reconstructed H (balancedNumbering H ok)) ≃g H := by
  apply reconstruct
  intro i
  let r := ((representativesFrom (rankMate H)).orderIsoOfFin rfl i).val
  change Opposite H r (rankMate H r)
  exact rankMate_opposite H ok r

theorem balanced_of_involution (mate : Fin n → Fin n) (inv : Function.Involutive mate)
    (paired : ∀ u, Opposite H u (mate u)) : balancedCheck H = true := by
  apply (balancedCheck_true H).mpr
  intro u
  have mem (v : Fin n) : v ∈ sameRow H u ↔ mate v ∈ oppositeRow H u := by
    rw [mem_sameRow,mem_oppositeRow]
    constructor
    · intro eq w
      simpa only [eq] using paired v w
    · intro h
      exact partners_twins H (opposite_symm H (paired v)) (opposite_symm H h)
  exact Fintype.card_coe (sameRow H u) |>.symm.trans
    ((Fintype.card_congr ((Function.Involutive.toPerm mate inv).subtypeEquiv mem)).trans
      (Fintype.card_coe (oppositeRow H u)))

/-- The balanced recognizer is exact on arbitrary finite graphs, including
those with true twins. -/
theorem balancedCheck_iff_isLift :
    balancedCheck H = true ↔ ∃ (k : ℕ) (S : SimpleGraph (Fin k)), Nonempty (lift S ≃g H) := by
  constructor
  · intro ok
    exact ⟨_, _, ⟨recoverBalanced H ok⟩⟩
  · rintro ⟨k, S, iso⟩
    obtain ⟨e, h⟩ := (lift_iff_pairing H).mp ⟨S, iso⟩
    let flipMate (v : Fin n) : Fin n := e ((e.symm v).1, !(e.symm v).2)
    have on (i : Fin k) (b : Bool) : flipMate (e (i,b)) = e (i,!b) := by
      simp [flipMate]
    apply balanced_of_involution H flipMate
    · intro u
      obtain ⟨⟨i,b⟩,rfl⟩ := e.surjective u
      simp [flipMate]
    · intro u
      obtain ⟨⟨i,b⟩,rfl⟩ := e.surjective u
      rw [on]
      cases b
      · exact h i
      · exact opposite_symm H (h i)

end Automatic

end GraphIsoResearch.LiftRecognition
