import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FinCases

/-! Seven-vertex ordinary-graph encoding of a two-colored graph. -/

namespace GraphIsoResearch.PaletteEncoding

/-- The fixed seven-vertex palette: supports 0 and 1, color marker 2,
    their leaves 3 and 4, and the two marker leaves 5 and 6. -/
def paletteEdge (i j : Fin 7) : Prop :=
  ((i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 3) ∨ (i = 1 ∧ j = 4) ∨
   (i = 2 ∧ j = 5) ∨ (i = 2 ∧ j = 6)) ∨
  ((j = 0 ∧ i = 1) ∨ (j = 0 ∧ i = 3) ∨ (j = 1 ∧ i = 4) ∨
   (j = 2 ∧ i = 5) ∨ (j = 2 ∧ i = 6))

instance (i j : Fin 7) : Decidable (paletteEdge i j) := inferInstanceAs (Decidable (_ ∨ _))

def coloredEdge {V : Type*} (c : V → Bool) (v : V) (i : Fin 7) : Prop :=
  i = 0 ∨ i = 1 ∨ (i = 2 ∧ c v = true)

instance {V : Type*} (c : V → Bool) (v : V) (i : Fin 7) : Decidable (coloredEdge c v i) :=
  inferInstanceAs (Decidable (_ ∨ _))

/-- Two-color ordinary-graph encoding with seven new vertices. -/
def palette {V : Type*} (G : SimpleGraph V) (c : V → Bool) : SimpleGraph (V ⊕ Fin 7) where
  Adj x y := match x, y with
    | .inl u, .inl v => G.Adj u v
    | .inl u, .inr i => coloredEdge c u i
    | .inr i, .inl u => coloredEdge c u i
    | .inr i, .inr j => paletteEdge i j
  symm.symm := by
    rintro (u | u) (v | v) h
    · exact h.symm
    · exact h
    · exact h
    · exact h.elim Or.inr Or.inl
  loopless.irrefl := by
    rintro (u | i)
    · exact G.irrefl
    · fin_cases i <;> simp [paletteEdge]

instance {V : Type*} (G : SimpleGraph V) (c : V → Bool) [DecidableRel G.Adj] :
    DecidableRel (palette G c).Adj
  | .inl u, .inl v => inferInstanceAs (Decidable (G.Adj u v))
  | .inl u, .inr i => inferInstanceAs (Decidable (coloredEdge c u i))
  | .inr i, .inl u => inferInstanceAs (Decidable (coloredEdge c u i))
  | .inr i, .inr j => inferInstanceAs (Decidable (paletteEdge i j))

/-- Color-preserving graph isomorphisms lift without changing palette labels. -/
def paletteLift {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {c : V → Bool} {d : W → Bool} (e : G ≃g H)
    (hc : ∀ v, c v = d (e v)) : palette G c ≃g palette H d where
  toEquiv := e.toEquiv.sumCongr (Equiv.refl _)
  map_rel_iff' := by
    rintro (u | i) (v | j)
    · exact e.map_rel_iff
    · simp [palette, coloredEdge, hc]
    · simp [palette, coloredEdge, hc]
    · rfl

theorem palette_card {V : Type*} [Fintype V] :
    Fintype.card (V ⊕ Fin 7) = Fintype.card V + 7 := by simp

private def Leaf {V : Type*} (G : SimpleGraph V) (v : V) : Prop :=
  Subsingleton (G.neighborSet v)

private theorem not_leaf {V : Type*} {G : SimpleGraph V} {u a b : V}
    (ha : G.Adj u a) (hb : G.Adj u b) (hne : a ≠ b) : ¬ Leaf G u := by
  intro h
  exact hne (congrArg Subtype.val (h.elim ⟨a, ha⟩ ⟨b, hb⟩))

private theorem original_nonleaf {V : Type*} (G : SimpleGraph V) (c : V → Bool) (v : V) :
    ¬ Leaf (palette G c) (.inl v) := by
  apply not_leaf (a := .inr 0) (b := .inr 1)
  · simp [palette, coloredEdge]
  · simp [palette, coloredEdge]
  · simp

private theorem center_nonleaf {V : Type*} (G : SimpleGraph V) (c : V → Bool)
    (i : Fin 7) (hi : i = 0 ∨ i = 1 ∨ i = 2) : ¬ Leaf (palette G c) (.inr i) := by
  rcases hi with rfl | rfl | rfl
  · apply not_leaf (a := .inr 1) (b := .inr 3) <;> simp [palette, paletteEdge]
  · apply not_leaf (a := .inr 0) (b := .inr 4) <;> simp [palette, paletteEdge]
  · apply not_leaf (a := .inr 5) (b := .inr 6) <;> simp [palette, paletteEdge]

private def parent (i : Fin 7) : Fin 7 := if i = 3 then 0 else if i = 4 then 1 else 2

private theorem leaf_parent {V : Type*} (G : SimpleGraph V) (c : V → Bool)
    (i : Fin 7) (hi : i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6)
    (x : V ⊕ Fin 7) (h : (palette G c).Adj (.inr i) x) : x = .inr (parent i) := by
  rcases hi with rfl | rfl | rfl | rfl <;> rcases x with v | j
  all_goals try simp [palette, coloredEdge] at h
  all_goals fin_cases j <;> simp_all [paletteEdge, parent]

private theorem palette_leaf {V : Type*} (G : SimpleGraph V) (c : V → Bool)
    (i : Fin 7) (hi : i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6) : Leaf (palette G c) (.inr i) := by
  constructor
  rintro ⟨a, ha⟩ ⟨b, hb⟩
  apply Subtype.ext
  exact (leaf_parent G c i hi a ha).trans (leaf_parent G c i hi b hb).symm

private theorem leaf_index {V : Type*} (G : SimpleGraph V) (c : V → Bool)
    (x : V ⊕ Fin 7) (h : Leaf (palette G c) x) :
    ∃ i : Fin 7, x = .inr i ∧ (i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6) := by
  rcases x with v | i
  · exact (original_nonleaf G c v h).elim
  · fin_cases i
    · exact (center_nonleaf G c _ (by simp) h).elim
    · exact (center_nonleaf G c _ (by simp) h).elim
    · exact (center_nonleaf G c _ (by simp) h).elim
    · exact ⟨_, rfl, by simp⟩
    · exact ⟨_, rfl, by simp⟩
    · exact ⟨_, rfl, by simp⟩
    · exact ⟨_, rfl, by simp⟩

private def Original {V : Type*} (G : SimpleGraph V) (x : V) : Prop :=
  ¬ Leaf G x ∧ ∀ y, G.Adj x y → ¬ Leaf G y

private theorem original_iff {V : Type*} (G : SimpleGraph V) (c : V → Bool)
    (x : V ⊕ Fin 7) : Original (palette G c) x ↔ ∃ v, x = .inl v := by
  constructor
  · intro hx
    rcases x with v | i
    · exact ⟨v, rfl⟩
    · fin_cases i
      · exact False.elim (hx.2 (.inr 3) (by simp [palette, paletteEdge]) (palette_leaf G c _ (by simp)))
      · exact False.elim (hx.2 (.inr 4) (by simp [palette, paletteEdge]) (palette_leaf G c _ (by simp)))
      · exact False.elim (hx.2 (.inr 5) (by simp [palette, paletteEdge]) (palette_leaf G c _ (by simp)))
      · exact False.elim (hx.1 (palette_leaf G c _ (by simp)))
      · exact False.elim (hx.1 (palette_leaf G c _ (by simp)))
      · exact False.elim (hx.1 (palette_leaf G c _ (by simp)))
      · exact False.elim (hx.1 (palette_leaf G c _ (by simp)))
  · rintro ⟨v, rfl⟩
    refine ⟨original_nonleaf G c v, ?_⟩
    intro y hy hl
    obtain ⟨i, rfl, hi⟩ := leaf_index G c y hl
    rcases hi with rfl | rfl | rfl | rfl <;> simp [palette, coloredEdge] at hy

private theorem leaf_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ≃g H) (v : V) : Leaf G v ↔ Leaf H (f v) :=
  (f.mapNeighborSet v).subsingleton_congr

private theorem original_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ≃g H) (v : V) : Original G v ↔ Original H (f v) := by
  unfold Original
  refine and_congr (not_congr (leaf_iso f v)) ?_
  constructor
  · intro h y hy hl
    apply h (f.symm y)
    · apply f.map_rel_iff.mp
      simpa using hy
    · apply (leaf_iso f (f.symm y)).mpr
      simpa using hl
  · intro h y hy hl
    exact h (f y) (f.map_rel_iff.mpr hy) ((leaf_iso f y).mp hl)

private def originals {V : Type*} (G : SimpleGraph V) (c : V → Bool) :
    V ≃ {x // Original (palette G c) x} where
  toFun v := ⟨.inl v, (original_iff G c _).mpr ⟨v, rfl⟩⟩
  invFun x := match h : x.val with
    | .inl v => v
    | .inr i => False.elim (by obtain ⟨v, hv⟩ := (original_iff G c _).mp x.property; simp [h] at hv)
  left_inv _ := rfl
  right_inv := by
    rintro ⟨x,hx⟩
    obtain ⟨v,rfl⟩ := (original_iff G c x).mp hx
    rfl

private def Marker {V : Type*} (G : SimpleGraph V) (x : V) : Prop :=
  ∃ a b, G.Adj x a ∧ G.Adj x b ∧ a ≠ b ∧ Leaf G a ∧ Leaf G b

private theorem marker_iff {V : Type*} (G : SimpleGraph V) (c : V → Bool)
    (x : V ⊕ Fin 7) : Marker (palette G c) x ↔ x = .inr 2 := by
  constructor
  · rintro ⟨a,b,ha,hb,hab,hla,hlb⟩
    obtain ⟨i,rfl,hi⟩ := leaf_index G c a hla
    obtain ⟨j,rfl,hj⟩ := leaf_index G c b hlb
    rcases x with v | x
    · rcases hi with rfl | rfl | rfl | rfl <;> simp [palette, coloredEdge] at ha
    · fin_cases x <;> rcases hi with rfl | rfl | rfl | rfl <;>
        rcases hj with rfl | rfl | rfl | rfl <;> simp_all [palette, paletteEdge]
  · rintro rfl
    exact ⟨.inr 5, .inr 6, by simp [palette, paletteEdge],
      by simp [palette, paletteEdge], by simp, palette_leaf G c _ (by simp),
      palette_leaf G c _ (by simp)⟩

private theorem marker_map {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ≃g H) {v : V} (h : Marker G v) : Marker H (f v) := by
  obtain ⟨a,b,ha,hb,hab,hla,hlb⟩ := h
  exact ⟨f a, f b, f.map_rel_iff.mpr ha, f.map_rel_iff.mpr hb,
    fun e => hab (f.injective e), (leaf_iso f a).mp hla, (leaf_iso f b).mp hlb⟩

private def restrictVertices {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {c : V → Bool} {d : W → Bool} (f : palette G c ≃g palette H d) : V ≃ W :=
  (originals G c).trans <|
    (f.toEquiv.subtypeEquiv (original_iso f)).trans (originals H d).symm

private theorem restrict_apply {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {c : V → Bool} {d : W → Bool} (f : palette G c ≃g palette H d) (v : V) :
    f (.inl v) = .inl (restrictVertices f v) := by
  have h := (originals H d).apply_symm_apply
    (f.toEquiv.subtypeEquiv (original_iso f) (originals G c v))
  exact (congrArg Subtype.val h).symm

/-- The seven-vertex palette exactly reduces two-colored graph isomorphism to ordinary GI. -/
theorem palette_iff {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W)
    (c : V → Bool) (d : W → Bool) :
    Nonempty (palette G c ≃g palette H d) ↔
      ∃ f : G ≃g H, ∀ x, c x = d (f x) := by
  constructor
  · rintro ⟨f⟩
    let e : G ≃g H :=
      { toEquiv := restrictVertices f
        map_rel_iff' := by
          intro u v
          have h := f.map_rel_iff (a := Sum.inl u) (b := Sum.inl v)
          rw [restrict_apply f u, restrict_apply f v] at h
          exact h }
    refine ⟨e, fun v => ?_⟩
    have hm : f (.inr 2) = .inr 2 :=
      (marker_iff H d _).mp (marker_map f ((marker_iff G c _).mpr rfl))
    have he := f.map_rel_iff (a := Sum.inl v) (b := Sum.inr 2)
    rw [restrict_apply f v, hm] at he
    have hb : (d (e v) = true) ↔ (c v = true) := by
      change (d (restrictVertices f v) = true) ↔ (c v = true)
      simpa [palette, coloredEdge] using he
    cases hc : c v <;> cases hd : d (e v) <;> simp_all
  · rintro ⟨e, he⟩
    exact ⟨paletteLift e he⟩

end GraphIsoResearch.PaletteEncoding
