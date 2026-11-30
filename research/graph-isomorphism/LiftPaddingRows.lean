import LiftAntipodes
import Mathlib.Tactic

/-! Padding row classes are intrinsically recognizable in the complete lift. -/
namespace GraphIsoResearch.LiftPaddingRows
open LiftCancellation LiftAntipodes LiftOverlap

variable {n : ℕ}
abbrev Base (n : ℕ) := Fin (4*(n+1)+3)
abbrev Vertex (n : ℕ) := Base n × Bool
abbrev PadIndex (n : ℕ) := Fin (3*(n+1)+2)

private def pad (j : PadIndex n) : Base n := indexEquiv n (.inr j)

theorem sign_isolated_iff (G : SimpleGraph (Fin (n+1))) (u : Base n) :
    (signGraph G).IsIsolated u ↔ ∃ j : PadIndex n, u = pad j := by
  constructor
  · intro isolated
    obtain ⟨z,rfl⟩ := (indexEquiv n).surjective u
    cases z with
    | inr j => exact ⟨j,rfl⟩
    | inl x =>
      obtain ⟨y,hy⟩ := cone_has_neighbor G x
      have h : (signGraph G).Adj (indexEquiv n (.inl x)) (indexEquiv n (.inl y)) := by
        change (paddedCone G (3*(n+1)+2)).Adj ((indexEquiv n).symm (indexEquiv n (.inl x)))
          ((indexEquiv n).symm (indexEquiv n (.inl y)))
        simpa [paddedCone] using hy
      exact (isolated _ h).elim
  · rintro ⟨j,rfl⟩ v h
    change (paddedCone G (3*(n+1)+2)).Adj ((indexEquiv n).symm (pad j))
      ((indexEquiv n).symm v) at h
    rw [pad, Equiv.symm_apply_apply] at h
    cases hv : (indexEquiv n).symm v <;> simp [paddedCone, hv] at h

open scoped Classical in
/-- Equaling a padding row is equivalent to being an isolated sign vertex on
that sheet; this also covers n=0. -/
theorem row_eq_padding_iff (G : SimpleGraph (Fin (n+1))) (b : Bool) (u : Vertex n) :
    closedNeighbors (lift (signGraph G)) u =
      closedNeighbors (lift (signGraph G)) (padRoot n,b) ↔
      u.2 = b ∧ (signGraph G).IsIsolated u.1 := by
  classical
  obtain ⟨u,a⟩ := u
  constructor
  · intro eq
    have inself : (u,a) ∈ closedNeighbors (lift (signGraph G)) (u,a) := by
      simp [mem_closedNeighbors]
    rw [eq] at inself
    have same : a = b := (closed_isolated_sheet (signGraph G) (padRoot n)
      (padRoot_isolated G) b (u,a)).mp inself
    subst a
    refine ⟨rfl,?_⟩
    have rows := (same_sheet_twins_iff (signGraph G) u (padRoot n) b).mp eq
    intro v h
    exact (padRoot_isolated G v) ((rows v).mp h)
  · rintro ⟨h,isolated⟩
    change a = b at h
    subst a
    apply (same_sheet_twins_iff (signGraph G) u (padRoot n) b).mpr
    intro v
    exact iff_of_false (isolated v) (padRoot_isolated G v)

open scoped Classical in
/-- The true-twin class of a vertex, computed from its closed row. -/
noncomputable def rowFiber (G : SimpleGraph (Fin (n+1))) (u : Vertex n) : Finset (Vertex n) :=
  Finset.univ.filter (fun v => closedNeighbors (lift (signGraph G)) v =
    closedNeighbors (lift (signGraph G)) u)

open scoped Classical in
theorem padding_fiber_card (G : SimpleGraph (Fin (n+1))) (b : Bool) :
    (rowFiber G (padRoot n,b)).card = 3*(n+1)+2 := by
  classical
  have hc : (Finset.univ : Finset (PadIndex n)).card = (rowFiber G (padRoot n,b)).card := by
    apply Finset.card_bij (fun j _ => (pad j,b))
    · intro j hj
      simp only [rowFiber, Finset.mem_filter, Finset.mem_univ, true_and]
      apply (row_eq_padding_iff G b (pad j,b)).mpr
      exact ⟨rfl, (sign_isolated_iff G (pad j)).mpr ⟨j,rfl⟩⟩
    · intro a ha b' hb h
      have h' : pad a = pad b' := congrArg Prod.fst h
      exact Sum.inr.inj ((indexEquiv n).injective h')
    · intro z hz
      simp only [rowFiber, Finset.mem_filter, Finset.mem_univ, true_and] at hz
      obtain ⟨hbit,hi⟩ := (row_eq_padding_iff G b z).mp hz
      obtain ⟨j,hj⟩ := (sign_isolated_iff G z.1).mp hi
      refine ⟨j,Finset.mem_univ _,?_⟩
      exact Prod.ext hj.symm hbit.symm
  simpa using hc.symm

/-- All vertices over the nonpadding part of the sign graph. -/
def coreVertices : Finset (Vertex n) :=
  Finset.univ.image (fun p : Option (Fin (n+1)) × Bool => (indexEquiv n (.inl p.1),p.2))

theorem core_card : (coreVertices (n := n)).card = 2*(n+2) := by
  classical
  rw [coreVertices, Finset.card_image_of_injective]
  · simp [Fintype.card_prod]
    omega
  · intro x y h
    apply Prod.ext
    · exact Sum.inl.inj ((indexEquiv n).injective (congrArg Prod.fst h))
    · exact congrArg (fun z : Vertex n => z.2) h

open scoped Classical in
theorem nonpadding_fiber_bound (G : SimpleGraph (Fin (n+1))) (u : Vertex n)
    (different : ∀ b, closedNeighbors (lift (signGraph G)) u ≠
      closedNeighbors (lift (signGraph G)) (padRoot n,b)) :
    (rowFiber G u).card ≤ 2*(n+2) := by
  classical
  have subset : rowFiber G u ⊆ coreVertices := by
    intro z hz
    have roweq : closedNeighbors (lift (signGraph G)) z =
        closedNeighbors (lift (signGraph G)) u := by simpa [rowFiber] using hz
    obtain ⟨base,bit⟩ := z
    obtain ⟨x,hx⟩ := (indexEquiv n).surjective base
    cases x with
    | inl x =>
      apply Finset.mem_image.mpr
      exact ⟨(x,bit),Finset.mem_univ _,by simp [hx]⟩
    | inr j =>
      have hiso : (signGraph G).IsIsolated base := by
        apply (sign_isolated_iff G base).mpr
        exact ⟨j,hx.symm⟩
      have hp : closedNeighbors (lift (signGraph G)) (base,bit) =
          closedNeighbors (lift (signGraph G)) (padRoot n,bit) :=
        (row_eq_padding_iff G bit (base,bit)).mpr ⟨rfl,hiso⟩
      exact (different bit (roweq.symm.trans hp)).elim
  exact (Finset.card_le_card subset).trans_eq core_card

open scoped Classical in
/-- Exactly the two padding rows have more than 2(n+2) occurrences. -/
theorem large_fiber_iff_padding (G : SimpleGraph (Fin (n+1))) (u : Vertex n) :
    2*(n+2) < (rowFiber G u).card ↔
      ∃ b, closedNeighbors (lift (signGraph G)) u =
        closedNeighbors (lift (signGraph G)) (padRoot n,b) := by
  classical
  constructor
  · intro large
    by_contra no
    push Not at no
    have h := nonpadding_fiber_bound G u no
    omega
  · rintro ⟨b,h⟩
    have eq : rowFiber G u = rowFiber G (padRoot n,b) := by
      ext z
      simp only [rowFiber, Finset.mem_filter, Finset.mem_univ, true_and, h]
    rw [eq, padding_fiber_card]
    omega

end GraphIsoResearch.LiftPaddingRows
