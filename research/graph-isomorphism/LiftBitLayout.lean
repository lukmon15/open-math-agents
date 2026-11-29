import CompleteLift
import Mathlib.Data.List.OfFn

/-! The bitstream formula for the two-cone signed complete lift. -/
namespace GraphIsoResearch.LiftBitLayout

open GraphIsoResearch.CompleteLift LiftCancellation LiftOverlap
open OMA.S_wpc_graph_isomorphism_in_p
open scoped Classical

private theorem ofFn_row_major {n : ℕ} (f : Fin n → Fin n → Bool) :
    List.ofFn (fun k : Fin (n*n) =>
      f (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2) =
      (List.finRange n).flatMap (fun i => (List.finRange n).map (f i)) := by
  rw [List.ofFn_mul, List.flatMap_def]
  simp only [List.finRange, List.map_ofFn]
  congr 1
  apply congrArg List.ofFn
  funext i
  apply congrArg List.ofFn
  funext j
  have h : (⟨(i : ℕ) * n + (j : ℕ), by
      calc
        (i : ℕ) * n + (j : ℕ) < ((i : ℕ) + 1) * n := by
          rw [Nat.add_mul, Nat.one_mul]
          exact Nat.add_lt_add_left j.isLt _
        _ ≤ n * n := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt i.isLt)⟩ : Fin (n*n)) =
      finProdFinEquiv (i, j) := by
    apply Fin.ext
    change (i : ℕ) * n + (j : ℕ) = (j : ℕ) + n * (i : ℕ)
    ac_rfl
  simp only [h, Equiv.symm_apply_apply, Function.comp_apply]

/-- Reading a valid row-major bit offset gives the corresponding adjacency. -/
theorem source_bit (g : FiniteGraph) (i j : Fin g.n) :
    (adjBits g)[(i : ℕ) * g.n + (j : ℕ)]? = some (decide (g.graph.Adj i j)) := by
  classical
  unfold adjBits
  rw [← ofFn_row_major, List.getElem?_ofFn]
  have h : (i : ℕ) * g.n + (j : ℕ) = (finProdFinEquiv (i, j) : Fin (g.n*g.n)).val := by
    change _ = (j : ℕ) + g.n * (i : ℕ)
    ac_rfl
  rw [h, dif_pos (finProdFinEquiv (i, j) : Fin (g.n*g.n)).isLt]
  simp only [Fin.eta, Equiv.symm_apply_apply]

/-- Sign on the base index pair: first the two cone vertices, then the source
vertices, followed by isolated padding. -/
def signBit (n : ℕ) (bits : List Bool) (u v : ℕ) : Bool :=
  if n + 2 ≤ u ∨ n + 2 ≤ v then false
  else if u < 2 ∨ v < 2 then decide (u ≠ v)
  else (bits[(u - 2) * n + (v - 2)]?).getD false

/-- A bit of the output adjacency matrix in flattened numeric order. -/
def liftBit (n : ℕ) (bits : List Bool) (r c : ℕ) : Bool :=
  decide (r / 2 ≠ c / 2) &&
    (decide (r % 2 ≠ c % 2) == signBit n bits (r / 2) (c / 2))

private abbrev Base (n : ℕ) := Fin (4*(n+1)+3)
private abbrev CorePadding (n : ℕ) := Option (Fin (n+1)) ⊕ Fin (3*(n+1)+2)

private def outer (n : ℕ) : Base n := indexEquiv n (.inl none)
private def inner (n : ℕ) : Base n := indexEquiv n (.inl (some ((finSuccEquiv n).symm none)))
private def old {n : ℕ} (i : Fin n) : Base n :=
  indexEquiv n (.inl (some ((finSuccEquiv n).symm (some i))))
private def padding {n : ℕ} (j : Fin (3*(n+1)+2)) : Base n := indexEquiv n (.inr j)

private theorem cast_fin_val {a b : ℕ} (h : a = b) (i : Fin a) :
    (cast (congrArg Fin h) i).val = i.val := by
  subst b
  rfl

private theorem left_val (n : ℕ) (v : Option (Fin (n+1))) :
    (indexEquiv n (.inl v)).val = ((finSuccEquiv (n+1)).symm v).val := by
  have h : n + 1 + 1 + (3*(n+1)+2) = 4*(n+1)+3 := by omega
  simpa [indexEquiv] using
    cast_fin_val h (Fin.castAdd (3*(n+1)+2) ((finSuccEquiv (n+1)).symm v))

private theorem outer_val (n : ℕ) : (outer n).val = 0 := by
  simp [outer, left_val]

private theorem inner_val (n : ℕ) : (inner n).val = 1 := by
  simp [inner, left_val]

private theorem old_val {n : ℕ} (i : Fin n) : (old i).val = i.val + 2 := by
  simp [old, left_val, Nat.add_assoc]

private theorem padding_val {n : ℕ} (i : Fin (3*(n+1)+2)) :
    (padding i).val = n + 2 + i.val := by
  have h : n + 1 + 1 + (3*(n+1)+2) = 4*(n+1)+3 := by omega
  simpa [padding, indexEquiv, Nat.add_assoc] using
    cast_fin_val h (Fin.natAdd (n+1+1) i)

private theorem all_base {n : ℕ} {P : Base n → Prop}
    (h₀ : P (outer n)) (h₁ : P (inner n)) (hOld : ∀ i, P (old i))
    (hPad : ∀ i, P (padding i)) (u : Base n) : P u := by
  obtain ⟨v, rfl⟩ := (indexEquiv n).surjective u
  rcases v with (a | j)
  · cases a with
    | none => exact h₀
    | some i =>
      obtain ⟨op, rfl⟩ := (finSuccEquiv n).symm.surjective i
      rcases op with (_ | v)
      · exact h₁
      · exact hOld v
  · exact hPad j

private theorem sign_comap (g : FiniteGraph) (u v : CorePadding g.n) :
    (signGraph (inputCone g.graph)).Adj (indexEquiv g.n u) (indexEquiv g.n v) ↔
      (paddedCone (inputCone g.graph) (3*(g.n+1)+2)).Adj u v := by
  simp [signGraph, SimpleGraph.comap_adj]

theorem sign_bit (g : FiniteGraph) (u v : Base g.n) :
    signBit g.n (adjBits g) u.val v.val =
      decide ((signGraph (inputCone g.graph)).Adj u v) := by
  classical
  have old_lt : ∀ i : Fin g.n, ¬ g.n ≤ i.val := fun i => Nat.not_le.mpr i.isLt
  induction u using all_base <;> induction v using all_base <;>
    simp only [outer_val, inner_val, old_val, padding_val] <;>
    simp only [outer, inner, old, padding, sign_comap] <;>
    simp [signBit, source_bit, paddedCone, inputCone, GraphCone.cone, old_lt]

private theorem enumerate_val (n : ℕ) (u : Base n) (b : Bool) :
    ((enumerate n) (u, b)).val = 2 * u.val + b.toNat := by
  cases b <;> simp [enumerate, finProdFinEquiv, finTwoEquiv, Nat.add_comm]

private theorem enumerate_div (n : ℕ) (u : Base n) (b : Bool) :
    ((enumerate n) (u, b)).val / 2 = u.val := by
  rw [enumerate_val]
  cases b with
  | false =>
    change (2 * u.val + 0) / 2 = u.val
    omega
  | true =>
    change (2 * u.val + 1) / 2 = u.val
    omega

private theorem enumerate_mod (n : ℕ) (u : Base n) (b : Bool) :
    ((enumerate n) (u, b)).val % 2 = b.toNat := by
  rw [enumerate_val]
  cases b <;> simp

/-- The numeric formula computes the adjacency bit of the checked lift. -/
theorem query_bit (g : FiniteGraph) (r c : Fin (query g).n) :
    liftBit g.n (adjBits g) r.val c.val = decide ((query g).graph.Adj r c) := by
  classical
  obtain ⟨⟨u, b⟩, rfl⟩ := (enumerate g.n).surjective r
  obtain ⟨⟨v, e⟩, rfl⟩ := (enumerate g.n).surjective c
  unfold liftBit
  rw [enumerate_div, enumerate_div, enumerate_mod, enumerate_mod, sign_bit]
  have he : (query g).graph.Adj (enumerate g.n (u, b)) (enumerate g.n (v, e)) ↔
      u ≠ v ∧ (b ≠ e ↔ (signGraph (inputCone g.graph)).Adj u v) := by
    simp [query, embed, encode, lift, SimpleGraph.comap_adj]
  have hb : decide ((query g).graph.Adj (enumerate g.n (u, b)) (enumerate g.n (v, e))) =
      decide (u ≠ v ∧ (b ≠ e ↔ (signGraph (inputCone g.graph)).Adj u v)) :=
    decide_eq_decide.mpr he
  rw [hb, Bool.decide_and]
  have hne : decide (u.val ≠ v.val) = decide (u ≠ v) :=
    decide_eq_decide.mpr (not_congr Fin.val_inj)
  rw [hne]
  cases b <;> cases e <;> simp

/-- At order zero the only sign edge joins the two cone vertices. -/
theorem zero_signBit (bits : List Bool) (u v : ℕ) :
    signBit 0 bits u v = decide (u < 2 ∧ v < 2 ∧ u ≠ v) := by
  by_cases hu : u < 2 <;> by_cases hv : v < 2 <;>
    simp [signBit, hu, hv, not_le.mpr, le_of_not_gt]

theorem zero_query_order (g : FiniteGraph) (h : g.n = 0) : (query g).n = 14 := by
  simp [query, h]

end GraphIsoResearch.LiftBitLayout
