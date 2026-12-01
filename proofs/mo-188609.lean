import OMAStatements.S_mo_188609

open OMA.S_mo_188609

theorem OMA.solution : type_of% @OMA.S_mo_188609.main := by
  let K : Gr ℕ := ⟨Set.univ, ⊤⟩
  let K' : Gr ℕ :=
    ⟨Set.univ,
      { Adj := fun a b => a.1 ≠ b.1 ∧ a.1 ≠ 0 ∧ b.1 ≠ 0
        symm := ⟨fun _ _ ⟨hne, ha, hb⟩ => ⟨hne.symm, hb, ha⟩⟩
        loopless := ⟨fun _ ⟨hne, _, _⟩ => hne rfl⟩ }⟩
  have hcard : ∀ D : Gr ℕ, Nonempty (K.G →g D.G) → Cardinal.mk K.V ≤ Cardinal.mk D.V := by
    intro D ⟨f⟩
    apply Cardinal.mk_le_of_injective (f := f)
    intro a b hab
    by_contra hne
    exact D.G.irrefl (hab ▸ f.map_rel hne)
  have hK_small : IsSmallest K K :=
    ⟨⟨⟨SimpleGraph.Hom.id⟩, ⟨SimpleGraph.Hom.id⟩⟩, fun D hD => hcard D hD.2⟩
  constructor
  · intro h1
    obtain ⟨C, _, huniq⟩ := h1 ℕ K
    have hK_to_K' : K.G →g K'.G :=
      ⟨fun a => ⟨a.1 + 1, trivial⟩, fun {a b} hab =>
        ⟨fun h => hab (Subtype.ext (Nat.succ.inj h)), Nat.succ_ne_zero a.1, Nat.succ_ne_zero b.1⟩⟩
    have hK'_to_K : K'.G →g K.G :=
      ⟨fun a => a, fun {_ _} ⟨hne, _, _⟩ h => hne (congrArg Subtype.val h)⟩
    have hK'_small : IsSmallest K' K :=
      ⟨⟨⟨hK'_to_K⟩, ⟨hK_to_K'⟩⟩, fun D hD => hcard D hD.2⟩
    obtain ⟨e₁⟩ := huniq K hK_small
    obtain ⟨e₂⟩ := huniq K' hK'_small
    let e : K'.G ≃g K.G := e₂.trans e₁.symm
    let z : K'.V := ⟨0, trivial⟩
    let w : K.V := ⟨(e z).1 + 1, trivial⟩
    have hne : K.G.Adj (e z) w := fun h => by
      have hv := congrArg Subtype.val h
      dsimp only [w] at hv
      omega
    exact (e.rel_symm_apply.mpr hne).2.1 rfl
  · intro h2
    let f : K.G →g K.G :=
      ⟨fun a => ⟨a.1 + 1, trivial⟩, fun {a b} hab h =>
        hab (Subtype.ext (Nat.succ.inj (congrArg Subtype.val h)))⟩
    obtain ⟨a, ha⟩ := (h2 ℕ K hK_small f).2 ⟨0, trivial⟩
    exact Nat.succ_ne_zero a.1 (congrArg Subtype.val ha)
