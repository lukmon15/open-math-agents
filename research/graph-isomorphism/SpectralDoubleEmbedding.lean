import SpectralEmbedding
import SpectralGadget
import SpectralJoin

/-! A complement between two gadget joins preserves and reflects graph isomorphism. -/

namespace GraphIsoResearch.SpectralDoubleEmbedding

open GraphIsoResearch.SpectralEmbedding (embed embed_vertex_count embed_iso_iff gadget_degree_bound)
open GraphIsoResearch.SpectralJoin
open GraphIsomorphismResearch.SpectralGadget (Vertex gadget)

private def complIso {A B : Type*} {G : SimpleGraph A} {H : SimpleGraph B}
    (f : G ≃g H) : Gᶜ ≃g Hᶜ where
  toEquiv := f.toEquiv
  map_rel_iff' := by
    intro a b
    change Hᶜ.Adj (f a) (f b) ↔ Gᶜ.Adj a b
    rw [SimpleGraph.compl_adj, SimpleGraph.compl_adj, f.injective.ne_iff, f.map_rel_iff]

private theorem outer_degree_gap {A : Type*} [Fintype A] (G : SimpleGraph A)
    [DecidableRel G.Adj] {t : ℕ} [NeZero t] (size : t = Fintype.card A + 2) :
    DegreeGap G (gadget t) := by
  intro a b
  rw [degree_inl, degree_inr]
  have bound := gadget_degree_bound b
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  omega

/-- Add a second gadget, this time to the complement of the first join. -/
def doubleEmbed {n : ℕ} (G : SimpleGraph (Fin n)) :
    SimpleGraph ((Fin n ⊕ Vertex (n + 2)) ⊕ Vertex (8 * n + 18)) :=
  join (embed G)ᶜ (gadget (8 * n + 18))

instance {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    DecidableRel ((embed G)ᶜ).Adj :=
  letI : DecidableRel (embed G).Adj :=
    inferInstanceAs (DecidableRel (join G (gadget (n + 2))).Adj)
  fun a b => inferInstanceAs (Decidable (a ≠ b ∧ ¬ (embed G).Adj a b))

instance {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    DecidableRel (doubleEmbed G).Adj :=
  inferInstanceAs (DecidableRel (join (embed G)ᶜ (gadget (8 * n + 18))).Adj)

theorem doubleEmbed_connected {n : ℕ} (G : SimpleGraph (Fin n)) :
    (doubleEmbed G).Connected := by
  let a : Fin n ⊕ Vertex (n + 2) := .inr (.inr 0)
  let b : Vertex (8 * n + 18) := .inr 0
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨.inl a, fun v => ?_⟩
  have h₁ : (doubleEmbed G).Adj (.inl a) (.inr b) := trivial
  cases v with
  | inl v =>
    have h₂ : (doubleEmbed G).Adj (.inr b) (.inl v) := trivial
    exact h₁.reachable.trans h₂.reachable
  | inr v =>
    have h : (doubleEmbed G).Adj (.inl a) (.inr v) := trivial
    exact h.reachable

theorem doubleEmbed_vertex_count (n : ℕ) :
    Fintype.card ((Fin n ⊕ Vertex (n + 2)) ⊕ Vertex (8 * n + 18)) = 64 * n + 144 := by
  rw [Fintype.card_sum, embed_vertex_count]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  omega

private theorem degree_gap {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel ((embed G)ᶜ).Adj] :
    DegreeGap (embed G)ᶜ (gadget (8 * n + 18)) :=
  outer_degree_gap (embed G)ᶜ (by rw [embed_vertex_count])

theorem doubleEmbed_iso_iff {n m : ℕ} (G : SimpleGraph (Fin n)) (H : SimpleGraph (Fin m)) :
    Nonempty (doubleEmbed G ≃g doubleEmbed H) ↔ Nonempty (G ≃g H) := by
  classical
  constructor
  · rintro ⟨f⟩
    have hn := Fintype.card_congr f.toEquiv
    rw [doubleEmbed_vertex_count, doubleEmbed_vertex_count] at hn
    obtain rfl : n = m := by omega
    have f' := leftIso f rfl (degree_gap G) (degree_gap H)
    have fromInner : embed G ≃g embed H := by
      simpa only [compl_compl] using complIso f'
    exact (embed_iso_iff G H).1 ⟨fromInner⟩
  · rintro ⟨f⟩
    have hn := Fintype.card_congr f.toEquiv
    simp only [Fintype.card_fin] at hn
    subst m
    obtain ⟨inner⟩ := (embed_iso_iff G H).2 ⟨f⟩
    exact ⟨joinIso (complIso inner) SimpleGraph.Iso.refl⟩

end GraphIsoResearch.SpectralDoubleEmbedding
