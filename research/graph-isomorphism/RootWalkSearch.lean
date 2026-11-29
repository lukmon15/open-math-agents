import VertexSignature
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic

namespace GraphIsoResearch.RootWalkSearch

open GraphIsomorphismResearch

variable {n : ℕ} (G H : SimpleGraph (Fin n)) [DecidableRel G.Adj] [DecidableRel H.Adj]

/-- Store each column before evaluating the next walk length. Each entry counts
walks from one root to the indexed vertex. -/
def column (r : Fin n) : ℕ → List.Vector ℕ n
  | 0 => List.Vector.ofFn fun u => if u = r then 1 else 0
  | k+1 =>
    let prev := column r k
    List.Vector.ofFn fun u => ∑ v : Fin n, if G.Adj u v then prev.get v else 0

theorem column_iso (e : G ≃g H) (r u : Fin n) (k : ℕ) :
    (column H (e r) k).get (e u) = (column G r k).get u := by
  induction k generalizing u with
  | zero => simp [column, e.injective.eq_iff]
  | succ k ih =>
    simp only [column, List.Vector.get_ofFn]
    rw [← e.toEquiv.sum_comp]
    apply Finset.sum_congr rfl
    intro v _
    change (if H.Adj (e u) (e v) then (column H (e r) k).get (e v) else 0) = _
    simp only [e.map_rel_iff, ih]

/-- Stop after n columns; injectivity alone suffices for reconstruction. -/
def profile (r u : Fin n) : List ℕ :=
  (List.range n).map fun k => (column G r k).get u

theorem profile_iso (e : G ≃g H) (r u : Fin n) :
    profile H (e r) (e u) = profile G r u := by
  simp [profile, column_iso G H e]

def search (r : Fin n) : Bool :=
  (List.finRange n).any fun s => signatureSearch G H (profile G r) (profile H s)

theorem search_correct (r : Fin n) (separates : Function.Injective (profile G r)) :
    search G H r = true ↔ Nonempty (G ≃g H) := by
  rw [search, List.any_eq_true]
  constructor
  · rintro ⟨s,_,ok⟩
    exact signatureSearch_sound G H _ _ ok
  · rintro ⟨e⟩
    refine ⟨e r, List.mem_finRange _, ?_⟩
    have unique : Function.Injective (profile H (e r)) := by
      intro x y h
      obtain ⟨x,rfl⟩ := e.surjective x
      obtain ⟨y,rfl⟩ := e.surjective y
      rw [profile_iso G H e, profile_iso G H e] at h
      exact congrArg e (separates h)
    have matchAt (u) : signatureCandidate (profile G r) (profile H (e r)) u = e u :=
      signatureCandidate_eq unique (profile_iso G H e r u)
    rw [signatureSearch, decide_eq_true_eq]
    simp only [matchAt]
    exact ⟨profile_iso G H e r, fun _ _ h => e.injective h, fun _ _ => e.map_rel_iff.symm⟩

/-- The integral walk matrix has one row per vertex and one column per length. -/
def walkMatrix (r : Fin n) : Matrix (Fin n) (Fin n) ℤ :=
  fun u k => (column G r k.val).get u

theorem separates_of_det_ne_zero (r : Fin n) (hdet : (walkMatrix G r).det ≠ 0) :
    Function.Injective (profile G r) := by
  intro u v eq
  by_contra different
  apply hdet (Matrix.det_zero_of_row_eq different ?_)
  funext k
  have entry := congrArg (fun xs : List ℕ => xs[k.val]?) eq
  simpa [profile, walkMatrix, k.isLt] using entry

theorem search_correct_of_det_ne_zero (r : Fin n) (hdet : (walkMatrix G r).det ≠ 0) :
    search G H r = true ↔ Nonempty (G ≃g H) :=
  search_correct G H r (separates_of_det_ne_zero G r hdet)

theorem column_bound (r : Fin n) (k : ℕ) (u : Fin n) : (column G r k).get u ≤ n^k := by
  induction k generalizing u with
  | zero => simp [column]; split <;> omega
  | succ k ih =>
    simp only [column, List.Vector.get_ofFn]
    calc
      _ ≤ ∑ _ : Fin n, n^k := Finset.sum_le_sum fun v _ => by split <;> simp [ih]
      _ = _ := by simp [pow_succ, Nat.mul_comm]

/-- A cubic eight-vertex instance with the same degree at every vertex whose
walk profiles from vertex zero distinguish all eight vertices. -/
private def edges8 : List (Fin 8 × Fin 8) :=
  [(0,3),(0,5),(0,6),(1,2),(1,4),(1,7),(2,4),(2,6),(3,4),(3,7),(5,6),(5,7)]

def example8 : SimpleGraph (Fin 8) where
  Adj u v := (min u v, max u v) ∈ edges8
  symm := ⟨by intro u v h; rwa [min_comm, max_comm]⟩
  loopless := ⟨by
    have h : ∀ u : Fin 8, (u,u) ∉ edges8 := by decide
    simpa using h⟩

instance : DecidableRel example8.Adj := fun u v =>
  inferInstanceAs (Decidable ((min u v,max u v) ∈ edges8))

theorem example8_regular (v : Fin 8) : example8.degree v = 3 := by
  have h : ∀ w : Fin 8, (example8.neighborFinset w).card = 3 := by decide
  exact (example8.card_neighborFinset_eq_degree v).symm.trans (h v)

theorem example8_connected : example8.Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨0, fun v => ?_⟩
  have h03 : example8.Adj 0 3 := by decide
  have h05 : example8.Adj 0 5 := by decide
  have h06 : example8.Adj 0 6 := by decide
  have h34 : example8.Adj 3 4 := by decide
  have h37 : example8.Adj 3 7 := by decide
  have h41 : example8.Adj 4 1 := by decide
  have h62 : example8.Adj 6 2 := by decide
  fin_cases v
  · exact ⟨.nil⟩
  · exact ⟨.cons h03 (.cons h34 h41.toWalk)⟩
  · exact ⟨.cons h06 h62.toWalk⟩
  · exact ⟨h03.toWalk⟩
  · exact ⟨.cons h03 h34.toWalk⟩
  · exact ⟨h05.toWalk⟩
  · exact ⟨h06.toWalk⟩
  · exact ⟨.cons h03 h37.toWalk⟩

theorem example8_separates : Function.Injective (profile example8 0) := by
  have h : ∀ u v : Fin 8, profile example8 0 u = profile example8 0 v → u=v := by decide
  exact fun {_ _} eq => h _ _ eq

end GraphIsoResearch.RootWalkSearch
