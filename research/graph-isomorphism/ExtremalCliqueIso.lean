import CliqueIncidence
import NearClique

namespace GraphIsoResearch.ExtremalCliqueIso

variable {C R : Type*} [Fintype C] [Fintype R]
variable (G : SimpleGraph (C ⊕ R)) [DecidableRel G.Adj]

/-- The graph induced on vertices outside the marked clique. -/
def outside : SimpleGraph R := G.comap Sum.inr

instance : DecidableRel (outside G).Adj := fun r s =>
  inferInstanceAs (Decidable (G.Adj (.inr r) (.inr s)))

private theorem unique_attachment
    (clique : ∀ c c' : C, G.Adj (.inl c) (.inl c') ↔ c ≠ c')
    (degree : ∀ c : C, G.degree (.inl c) = Fintype.card C) (c : C) :
    ∃! r : R, G.Adj (.inl c) (.inr r) := by
  classical
  let mark : Finset (C ⊕ R) := (Finset.univ : Finset C).map Function.Embedding.inl
  have mem_mark (x : C ⊕ R) : x ∈ mark ↔ ∃ c' : C, x = .inl c' := by
    cases x <;> simp [mark]
  have hclique : G.IsClique (mark : Set (C ⊕ R)) := by
    intro x hx y hy hxy
    obtain ⟨x',rfl⟩ := (mem_mark x).mp hx
    obtain ⟨y',rfl⟩ := (mem_mark y).mp hy
    exact (clique _ _).mpr (fun e => hxy (congrArg Sum.inl e))
  have hc : Sum.inl c ∈ mark := (mem_mark _).mpr ⟨c,rfl⟩
  have hcard : G.degree (.inl c) = mark.card := by simp [degree c, mark]
  obtain ⟨x, ⟨hx, hcx⟩, huniq⟩ := NearClique.unique_external G mark hclique hc hcard
  cases x with
  | inl x => exact (hx ((mem_mark _).mpr ⟨x,rfl⟩)).elim
  | inr x =>
    refine ⟨x, hcx, fun y hy => Sum.inr.inj (huniq (.inr y) ⟨?_,hy⟩)⟩
    simp [mem_mark]

/-- Each extremal clique vertex attaches to precisely one outside vertex. -/
noncomputable def attachment
    (clique : ∀ c c' : C, G.Adj (.inl c) (.inl c') ↔ c ≠ c')
    (degree : ∀ c : C, G.degree (.inl c) = Fintype.card C) (c : C) : R :=
  (unique_attachment G clique degree c).choose

theorem adj_iff_attachment
    (clique : ∀ c c' : C, G.Adj (.inl c) (.inl c') ↔ c ≠ c')
    (degree : ∀ c : C, G.degree (.inl c) = Fintype.card C) (c : C) (r : R) :
    G.Adj (.inl c) (.inr r) ↔ attachment G clique degree c = r := by
  have h := (unique_attachment G clique degree c).choose_spec
  exact ⟨fun hr => (h.2 r hr).symm, fun hr => hr ▸ h.1⟩

/-- At an outside vertex, the number of attachments is its lost degree. -/
theorem attachment_card_add_degree
    (clique : ∀ c c' : C, G.Adj (.inl c) (.inl c') ↔ c ≠ c')
    (degree : ∀ c : C, G.degree (.inl c) = Fintype.card C) (r : R) :
    Nat.card {c // attachment G clique degree c = r} + (outside G).degree r =
      G.degree (.inr r) := by
  have h := Nat.card_congr
    (Equiv.subtypeSum (p := fun x => G.Adj (.inr r) x))
  rw [Nat.card_sum] at h
  have hc : Nat.card {c // G.Adj (.inr r) (.inl c)} =
      Nat.card {c // attachment G clique degree c = r} :=
    Nat.card_congr (Equiv.subtypeEquivRight (fun c =>
      (G.adj_comm _ _).trans (adj_iff_attachment G clique degree c r)))
  rw [hc] at h
  have hin : Nat.card {b // G.Adj (.inr r) (.inr b)} = (outside G).degree r := by
    change Nat.card ((outside G).neighborSet r) = _
    rw [Nat.card_eq_fintype_card, SimpleGraph.card_neighborSet_eq_degree]
  have hall : Nat.card {b // G.Adj (.inr r) b} = G.degree (.inr r) := by
    change Nat.card (G.neighborSet (.inr r)) = _
    rw [Nat.card_eq_fintype_card, SimpleGraph.card_neighborSet_eq_degree]
  rw [hin, hall] at h
  exact h.symm

variable {D S : Type*} [Fintype D] [Fintype S]
variable (H : SimpleGraph (D ⊕ S)) [DecidableRel H.Adj]

/-- For regular graphs with marked cliques of size the common degree,
every isomorphism between the outside induced graphs extends to the full graphs. -/
theorem extends_of_outside_iso {d : ℕ}
    (gc : ∀ c c' : C, G.Adj (.inl c) (.inl c') ↔ c ≠ c')
    (hc : ∀ c c' : D, H.Adj (.inl c) (.inl c') ↔ c ≠ c')
    (ng : Fintype.card C = d) (nh : Fintype.card D = d)
    (rg : ∀ x, G.degree x = d) (rh : ∀ x, H.degree x = d)
    (e : outside G ≃g outside H) : CliqueIncidence.Extends G H e.toEquiv := by
  classical
  let dg (c : C) := (rg (.inl c)).trans ng.symm
  let dh (c : D) := (rh (.inl c)).trans nh.symm
  let g := attachment G gc dg
  let h := attachment H hc dh
  have external_degree (r : R) : (outside G).degree r = (outside H).degree (e r) := by
    rw [← SimpleGraph.card_neighborSet_eq_degree, ← SimpleGraph.card_neighborSet_eq_degree]
    exact Fintype.card_congr (e.toEquiv.subtypeEquiv (fun _ => e.map_rel_iff.symm))
  have count (r : R) : Nat.card {c // g c = r} = Nat.card {c // h c = e r} := by
    have hg := attachment_card_add_degree G gc dg r
    have hh := attachment_card_add_degree H hc dh (e r)
    change Nat.card {c // g c = r} + (outside G).degree r = G.degree (.inr r) at hg
    change Nat.card {c // h c = e r} + (outside H).degree (e r) = H.degree (.inr (e r)) at hh
    rw [rg, external_degree] at hg
    rw [rh] at hh
    omega
  let fiber (r : R) : {c // g c = r} ≃ {c // e.symm (h c) = r} := by
    letI := Fintype.ofFinite {c // g c = r}
    letI := Fintype.ofFinite {c // h c = e r}
    let first : {c // g c = r} ≃ {c // h c = e r} :=
      Fintype.equivOfCardEq (by simpa only [Nat.card_eq_fintype_card] using count r)
    exact first.trans (Equiv.subtypeEquivRight (fun _ => (Equiv.symm_apply_eq e.toEquiv).symm))
  let f := Equiv.ofFiberEquiv fiber
  have fc (c : C) : h (f c) = e (g c) := by
    have he := Equiv.ofFiberEquiv_map fiber c
    exact (Equiv.symm_apply_eq e.toEquiv).mp he
  have cross (c : C) (r : R) : H.Adj (.inl (f c)) (.inr (e r)) ↔
      G.Adj (.inl c) (.inr r) := by
    rw [adj_iff_attachment H hc dh, adj_iff_attachment G gc dg]
    change h (f c) = e r ↔ g c = r
    rw [fc, e.injective.eq_iff]
  refine ⟨f, ⟨f.sumCongr e.toEquiv, ?_⟩, rfl⟩
  rintro (c | r) (c' | r')
  · change H.Adj (.inl (f c)) (.inl (f c')) ↔ G.Adj (.inl c) (.inl c')
    rw [hc, gc, f.injective.ne_iff]
  · exact cross c r'
  · exact (H.adj_comm _ _).trans ((cross c' r).trans (G.adj_comm _ _))
  · exact e.map_rel_iff

end GraphIsoResearch.ExtremalCliqueIso
