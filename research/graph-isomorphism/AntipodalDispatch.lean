import AntipodalHalfOracle
import LiftRecognition

namespace GraphIsoResearch.AntipodalDispatch

open OMA.S_wpc_graph_isomorphism_in_p AntipodalHalfQuery LiftRecognition

variable {n m : ℕ}
variable (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
variable (H : SimpleGraph (Fin m)) [DecidableRel H.Adj]

def pairing (ok : balancedCheck G = true) : Pairing G where
  mate := rankMate G
  twice := rankMate_involutive G ok
  opposite := rankMate_opposite G ok

theorem check_invariant (e : G ≃g H) : balancedCheck G = balancedCheck H := by
  apply Bool.eq_iff_iff.mpr
  rw [balancedCheck_iff_isLift,balancedCheck_iff_isLift]
  exact ⟨fun ⟨k,S,⟨f⟩⟩ => ⟨k,S,⟨f.trans e⟩⟩,
    fun ⟨k,S,⟨f⟩⟩ => ⟨k,S,⟨f.trans e.symm⟩⟩⟩

/-- Query the half-size instances when both graphs admit antipodal matchings.
A pair with only one matching is rejected directly. -/
def run (small : List Bool → Bool) (residual : Unit → Bool) : Bool :=
  if balancedCheck G then
    if balancedCheck H then AntipodalHalfOracle.test G H small else false
  else if balancedCheck H then false else residual ()

theorem correct (small : List Bool → Bool) (residual : Unit → Bool)
    (small_ok : ∀ r s, small (AntipodalHalfOracle.word G H r s) =
      isIsomorphic (AntipodalHalfOracle.query G r,AntipodalHalfOracle.query H s))
    (residual_ok : balancedCheck G = false → balancedCheck H = false →
      residual () = isIsomorphic (⟨n,G⟩,⟨m,H⟩)) :
    run G H small residual = isIsomorphic (⟨n,G⟩,⟨m,H⟩) := by
  have mismatch (ne : balancedCheck G ≠ balancedCheck H) :
      isIsomorphic (⟨n,G⟩,⟨m,H⟩) = false := by
    classical
    apply decide_eq_false_iff_not.mpr
    rintro ⟨e⟩
    exact ne (check_invariant G H e)
  cases g : balancedCheck G <;> cases h : balancedCheck H
  · simpa only [run,g,h,Bool.false_eq_true,ite_false] using residual_ok g h
  · simp [run,g,h,mismatch (by simp [g,h])]
  · simp [run,g,h,mismatch (by simp [g,h])]
  · simpa only [run,g,h,ite_true] using
      AntipodalHalfOracle.correct G H (pairing G g) (pairing H h) small small_ok

/-- A universal vertex has no opposite: its row contains even its proposed partner. -/
theorem universal_rejected (x : Fin n) (h : G.IsUniversal x) : balancedCheck G = false := by
  cases ok : balancedCheck G with
  | false => rfl
  | true =>
    let p := pairing G ok
    have hm : p.mate x ∈ LiftAntipodes.closedNeighbors G x := by
      rw [LiftAntipodes.mem_closedNeighbors]
      by_cases eq : x = p.mate x
      · exact Or.inl eq.symm
      · exact Or.inr (h eq)
    have no := (p.opposite x (p.mate x)).mp hm
    exact False.elim (no ((LiftAntipodes.mem_closedNeighbors _ _ _).mpr (Or.inl rfl)))

theorem query_rejected (r : Fin n) :
    balancedCheck (AntipodalHalfOracle.numbered G r) = false := by
  let x : Half G r := ⟨r,(LiftAntipodes.mem_closedNeighbors _ _ _).mpr (Or.inl rfl)⟩
  have h : (subgraph G r).IsUniversal x := by
    intro y ne
    rcases (LiftAntipodes.mem_closedNeighbors G _ _).mp y.property with eq | edge
    · exact (ne (Subtype.ext eq.symm)).elim
    · exact edge
  let e := AntipodalHalfOracle.iso G r
  exact universal_rejected _ (e.symm x) (GraphCone.universal_image e.symm h)

/-- An oracle correct only when **both** inputs lack an antipodal pairing is
enough for the entire dispatch, including its smaller queries. -/
theorem solve_of_nonlifts (oracle : List Bool → Bool)
    (good : ∀ {a b : ℕ} (A : SimpleGraph (Fin a)) [DecidableRel A.Adj]
      (B : SimpleGraph (Fin b)) [DecidableRel B.Adj],
      balancedCheck A = false → balancedCheck B = false →
      oracle (encodeGraphPair (⟨a,A⟩,⟨b,B⟩)) = isIsomorphic (⟨a,A⟩,⟨b,B⟩)) :
    run G H oracle (fun _ => oracle (encodeGraphPair (⟨n,G⟩,⟨m,H⟩))) =
      isIsomorphic (⟨n,G⟩,⟨m,H⟩) := by
  apply correct
  · intro r s
    rw [AntipodalHalfOracle.word_correct]
    exact good _ _ (query_rejected G r) (query_rejected H s)
  · exact good G H

end GraphIsoResearch.AntipodalDispatch
