import RootWalkSearch
import BoundedSignPromise
import PromiseDiameter
import Mathlib.Tactic

namespace GraphIsoResearch.RobustNonLift
open OMA.S_wpc_graph_isomorphism_in_p
open RootWalkSearch LiftOverlap LiftGeometry BoundedSignPromise

def counterexample : FiniteGraph := ⟨8, example8⟩

def triangleVertices : Fin 3 → Fin 8 := ![0,5,6]

theorem triangle_injective : Function.Injective triangleVertices := by
  intro a b h
  fin_cases a <;> fin_cases b <;> simp_all [triangleVertices]

def triangleEmbedding : (⊤ : SimpleGraph (Fin 3)) ↪g example8 where
  toFun := triangleVertices
  inj' := triangle_injective
  map_rel_iff' := by
    intro a b
    fin_cases a <;> fin_cases b <;> decide

theorem robust : Robust counterexample := by
  classical
  refine ⟨?_,?_,?_,?_⟩
  · intro u
    change Fin 8 at u
    change 2 * (Nat.card (example8.neighborSet u) + 1) = 8
    rw [Nat.card_eq_fintype_card, example8.card_neighborSet_eq_degree, example8_regular]
  · intro u v
    apply PromiseDiameter.walk_le_three example8 example8_connected
    intro w
    rw [Nat.card_eq_fintype_card, example8.card_neighborSet_eq_degree, example8_regular]
    rfl
  · change Nonempty ((⊤ : SimpleGraph (Fin 3)) ↪g example8)
    exact ⟨triangleEmbedding⟩
  · intro D h
    change D.card < 0 at h
    omega

/-- Vertex 2 reaches every vertex in at most two edges. -/
theorem radius_two_at_two : ∀ v : Fin 8,
    v = 2 ∨ example8.Adj 2 v ∨ ∃ w, example8.Adj 2 w ∧ example8.Adj w v := by
  decide

/-- Every two-sheet lift has an antipodal pair with no common neighbor;
the robust example has a vertex that has no such antipode. -/
theorem not_signed_lift {N : ℕ} (S : SimpleGraph (Fin N)) :
    ¬ Nonempty (example8 ≃g lift S) := by
  rintro ⟨e⟩
  let u := (e 2).1
  let b := (e 2).2
  let v := e.symm (u,!b)
  have ev : e v = (u,!b) := e.apply_symm_apply _
  have e2 : e 2 = (u,b) := (Prod.eta (e 2)).symm
  have different : b ≠ !b := by cases b <;> decide
  rcases radius_two_at_two v with eq | edge | ⟨w,hw1,hw2⟩
  · have h : (u,!b) = (u,b) := by simpa [eq,e2] using ev.symm
    exact different ((congrArg Prod.snd h).symm)
  · have h := e.map_rel_iff.mpr edge
    rw [e2,ev] at h
    exact h.1 rfl
  · have h1 := e.map_rel_iff.mpr hw1
    have h2 := e.map_rel_iff.mpr hw2
    rw [e2] at h1
    rw [ev] at h2
    exact mates_no_common_neighbor S u different (e w) ⟨h1,h2.symm⟩

end GraphIsoResearch.RobustNonLift
