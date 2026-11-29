import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Tactic

namespace GraphIsoResearch.BlowupCancel

variable {V W : Type*} [Fintype V] [Fintype W]

def blowup (G : SimpleGraph V) (k : ℕ) : SimpleGraph (V × Fin k) where
  Adj x y := G.Adj x.1 y.1
  symm.symm := by
    intro x y h
    exact G.symm.symm _ _ h
  loopless.irrefl := fun x => G.loopless.irrefl x.1

/-- Any bijection between equal-sized fibers projects to a system of distinct representatives. -/
theorem projected_matching {k : ℕ} (hk : 0 < k) (e : V × Fin k ≃ W × Fin k) :
    ∃ f : V → W, Function.Bijective f ∧ ∀ x, ∃ i, (e (x, i)).1 = f x := by
  classical
  let R : V → W → Prop := fun x y => ∃ i, (e (x, i)).1 = y
  have hall : ∀ A : Finset V, A.card ≤ (Finset.univ.filter fun b => ∃ a ∈ A, R a b).card := by
    intro A
    let B : Finset W := Finset.univ.filter fun b => ∃ a ∈ A, R a b
    have h : (A.product (Finset.univ : Finset (Fin k))).card ≤ (B.product (Finset.univ : Finset (Fin k))).card := by
      apply Finset.card_le_card_of_injOn e
      · intro p hp
        simp only [Finset.mem_coe, Finset.product_eq_sprod, Finset.mem_product] at hp ⊢
        refine ⟨?_, Finset.mem_univ _⟩
        simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨p.1, hp.1, p.2, rfl⟩
      · intro x hx y hy hxy
        exact e.injective hxy
    simp only [Finset.product_eq_sprod, Finset.card_product, Finset.card_univ, Fintype.card_fin] at h
    exact Nat.le_of_mul_le_mul_right h hk
  obtain ⟨f, hf, hr⟩ := (Fintype.all_card_le_filter_rel_iff_exists_injective R).mp hall
  have hc : Fintype.card V = Fintype.card W := by
    have he := Fintype.card_congr e
    simp only [Fintype.card_prod, Fintype.card_fin] at he
    exact Nat.eq_of_mul_eq_mul_right hk he
  exact ⟨f, (Fintype.bijective_iff_injective_and_card f).2 ⟨hf, hc⟩, hr⟩

theorem cancel {G : SimpleGraph V} {H : SimpleGraph W} {k : ℕ} (hk : 0 < k)
    (e : blowup G k ≃g blowup H k) : Nonempty (G ≃g H) := by
  classical
  obtain ⟨f, hf, hr⟩ := projected_matching hk e.toEquiv
  refine ⟨{ toEquiv := Equiv.ofBijective f hf, map_rel_iff' := ?_ }⟩
  intro x y
  obtain ⟨i, hi⟩ := hr x
  obtain ⟨j, hj⟩ := hr y
  change (e (x, i)).1 = f x at hi
  change (e (y, j)).1 = f y at hj
  have h : H.Adj (e (x, i)).1 (e (y, j)).1 ↔ G.Adj x y := e.map_rel_iff
  change H.Adj (f x) (f y) ↔ G.Adj x y
  simpa only [hi, hj] using h

/-- Cancellation for any nonempty finite tag type. -/
theorem cancel_tag {I : Type*} [Fintype I] [Nonempty I]
    {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G.comap (Prod.fst : V × I → V) ≃g H.comap (Prod.fst : W × I → W)) :
    Nonempty (G ≃g H) := by
  classical
  let q : I ≃ Fin (Fintype.card I) := Fintype.equivFin I
  let left : blowup G (Fintype.card I) ≃g G.comap (Prod.fst : V × I → V) :=
    { toEquiv := Equiv.prodCongr (Equiv.refl V) q.symm
      map_rel_iff' := by intro x y; rfl }
  let right : H.comap (Prod.fst : W × I → W) ≃g blowup H (Fintype.card I) :=
    { toEquiv := Equiv.prodCongr (Equiv.refl W) q
      map_rel_iff' := by intro x y; rfl }
  exact cancel Fintype.card_pos (left.trans (e.trans right))

end GraphIsoResearch.BlowupCancel
