import ExteriorInflation
import ExteriorUniqueness

/-! The inflated clique is intrinsic under sparse-exterior hypotheses. -/

namespace GraphIsoResearch.InflationCancellation

open ExteriorInflation

variable {V : Type*} [Fintype V]
variable (R : SimpleGraph V) [DecidableRel R.Adj]

def inside : Finset (Copies R ⊕ V) :=
  (Finset.univ : Finset (Copies R)).map Function.Embedding.inl

@[simp] theorem mem_inside_left (c : Copies R) : Sum.inl c ∈ inside R := by
  simp [inside]

@[simp] theorem not_mem_inside_right (v : V) : Sum.inr v ∉ inside R := by
  simp [inside]

@[simp] theorem inside_card : (inside R).card = Fintype.card (Copies R) := by
  simp [inside]

theorem inside_clique : (inflate R).IsClique (inside R) := by
  intro x hx y hy h
  cases x with
  | inr x => exact (not_mem_inside_right R x hx).elim
  | inl x =>
    cases y with
    | inr y => exact (not_mem_inside_right R y hy).elim
    | inl y => exact fun eq => h (congrArg Sum.inl eq)

private def attached (x : V) : Fin (R.degree x - 1) ↪ (Copies R ⊕ V) where
  toFun j := .inl ⟨x, j⟩
  inj' := by
    intro a b h
    have eq := Sum.inl.inj h
    cases eq
    rfl

variable [DecidableEq V]

theorem inside_neighbor_card (x : V) :
    ((inflate R).neighborFinset (.inr x) ∩ inside R).card = R.degree x - 1 := by
  have he : (inflate R).neighborFinset (.inr x) ∩ inside R =
      (Finset.univ : Finset (Fin (R.degree x - 1))).map (attached R x) := by
    ext w
    cases w with
    | inr w =>
      simp [attached]
    | inl w =>
      obtain ⟨v, j⟩ := w
      simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, mem_inside_left, and_true,
        Finset.mem_map, Finset.mem_univ, true_and]
      change v = x ↔ ∃ a, Sum.inl (⟨x,a⟩ : Copies R) = Sum.inl ⟨v,j⟩
      constructor
      · intro eq
        subst v
        exact ⟨j,rfl⟩
      · rintro ⟨a,h⟩
        exact (congrArg Sigma.fst (Sum.inl.inj h)).symm
  rw [he, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- With three disjoint missing exterior edges, the full inside set is the
only clique at least as large as the inside set. -/
theorem unique_large (pairs : Fin 3 × Bool ↪ V)
    (edges : ∀ i, R.Adj (pairs (i,false)) (pairs (i,true)))
    (bound : ∀ v, R.degree v < Fintype.card (Copies R))
    (positive : ∀ v, 0 < R.degree v)
    (treeCount : R.edgeFinset.card + 1 = Fintype.card V)
    (T : Finset (Copies R ⊕ V)) (clique : (inflate R).IsClique T)
    (size : Fintype.card (Copies R) ≤ T.card) :
    T = inside R := by
  apply ExteriorUniqueness.only_large (inflate R) (inside R) _ _ _ T clique
  · simpa using size
  · intro c hc x hx y hy hcx hcy
    cases c with
    | inr c => exact (not_mem_inside_right R c hc).elim
    | inl c =>
      cases x with
      | inl x => exact (hx (mem_inside_left R x)).elim
      | inr x =>
        cases y with
        | inl y => exact (hy (mem_inside_left R y)).elim
        | inr y =>
          have eqx : c.1 = x := hcx
          have eqy : c.1 = y := hcy
          exact congrArg Sum.inr (eqx.symm.trans eqy)
  · intro U sub hu
    let F := Finset.univ.filter (fun v : V => Sum.inr v ∈ U)
    have hf : F.map Function.Embedding.inr = U := by
      ext u
      cases u with
      | inl c =>
        have hc : Sum.inl c ∉ U := fun h => (Finset.mem_compl.mp (sub h)) (mem_inside_left R c)
        simp [hc]
      | inr v => simp [F]
    have fc : Rᶜ.IsClique F := by
      intro u hu' v hv' h
      have get (w : V) (hw : w ∈ F) : Sum.inr w ∈ U := (Finset.mem_filter.mp hw).2
      exact hu (get u hu') (get v hv') (fun eq => h (Sum.inr.inj eq))
    have low := ExteriorUniqueness.three_missing Rᶜ pairs
      (fun i h => h.2 (edges i)) F fc
    have equal : F.card = U.card := by rw [← hf, Finset.card_map]
    rw [inside_card, copies_card R positive treeCount]
    omega
  · intro x hx
    cases x with
    | inl c => exact (hx (mem_inside_left R c)).elim
    | inr v =>
      rw [inside_neighbor_card, inside_card]
      have hb := bound v
      have hp := positive v
      omega

variable {W : Type*} [Fintype W] [DecidableEq W]
variable (S : SimpleGraph W) [DecidableRel S.Adj]

omit [DecidableEq V] in
theorem map_inside (f : inflate R ≃g inflate S)
    (equal : Fintype.card (Copies R) = Fintype.card (Copies S))
    (pairs : Fin 3 × Bool ↪ W)
    (edges : ∀ i, S.Adj (pairs (i,false)) (pairs (i,true)))
    (bound : ∀ v, S.degree v < Fintype.card (Copies S))
    (positive : ∀ v, 0 < S.degree v)
    (treeCount : S.edgeFinset.card + 1 = Fintype.card W) :
    (inside R).map f.toEquiv.toEmbedding = inside S := by
  apply unique_large S pairs edges bound positive treeCount
  · intro x hx y hy hne
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hy
    exact f.map_rel_iff.mpr (inside_clique R hu hv (fun eq => hne (congrArg f eq)))
  · simp [equal]

private def exteriorEquiv : V ≃ {x : Copies R ⊕ V // x ∉ inside R} where
  toFun v := ⟨.inr v, not_mem_inside_right R v⟩
  invFun x := match x with
    | ⟨.inr v, _⟩ => v
    | ⟨.inl c, h⟩ => (h (mem_inside_left R c)).elim
  left_inv _ := rfl
  right_inv := by
    rintro ⟨c | v, hc⟩
    · exact (hc (mem_inside_left R c)).elim
    · rfl

/-- An arbitrary inflation isomorphism reflects the original graph when the
clique is forced by the target and its cardinal agrees on the source. -/
def restrictIso (f : inflate R ≃g inflate S)
    (mapped : (inside R).map f.toEquiv.toEmbedding = inside S) : R ≃g S := by
  have mem (x : Copies R ⊕ V) : x ∈ inside R ↔ f x ∈ inside S := by
    rw [← mapped]
    constructor
    · exact fun hx => Finset.mem_map.mpr ⟨x, hx, rfl⟩
    · intro hx
      obtain ⟨y, hy, he⟩ := Finset.mem_map.mp hx
      have h : y = x := f.injective he
      exact h ▸ hy
  let g := f.toEquiv.subtypeEquiv (p := fun x => x ∉ inside R)
    (q := fun x => x ∉ inside S) (fun x => not_congr (mem x))
  let e := (exteriorEquiv R).trans (g.trans (exteriorEquiv S).symm)
  have on_exterior (x : V) : f (.inr x) = .inr (e x) := by
    have h : exteriorEquiv S (e x) = g (exteriorEquiv R x) :=
      (exteriorEquiv S).apply_symm_apply _
    exact (congrArg Subtype.val h).symm
  refine ⟨e, fun {u v} => ?_⟩
  have hc := f.map_rel_iff (a := Sum.inr u) (b := Sum.inr v)
  rw [on_exterior, on_exterior] at hc
  change Sᶜ.Adj (e u) (e v) ↔ Rᶜ.Adj u v at hc
  by_cases h : u = v
  · subst v
    simp
  · have he : e u ≠ e v := fun eq => h (e.injective eq)
    rw [SimpleGraph.compl_adj, SimpleGraph.compl_adj] at hc
    exact not_iff_not.mp ⟨fun hn => (hc.mp ⟨he, hn⟩).2, fun hn => (hc.mpr ⟨h, hn⟩).2⟩

/-- Under the sparse-exterior hypotheses, the unmarked inflation preserves
and reflects isomorphism. -/
theorem inflate_iso_iff
    (pR : ∀ v, 0 < R.degree v) (pS : ∀ v, 0 < S.degree v)
    (tR : R.edgeFinset.card + 1 = Fintype.card V)
    (tS : S.edgeFinset.card + 1 = Fintype.card W)
    (pairsR : Fin 3 × Bool ↪ V) (pairsS : Fin 3 × Bool ↪ W)
    (edgesS : ∀ i, S.Adj (pairsS (i,false)) (pairsS (i,true)))
    (boundS : ∀ v, S.degree v < Fintype.card (Copies S)) :
    Nonempty (inflate R ≃g inflate S) ↔ Nonempty (R ≃g S) := by
  constructor
  · rintro ⟨f⟩
    have card := f.card_eq
    rw [order R pR tR, order S pS tS] at card
    have hR := Fintype.card_pos_iff.mpr (show Nonempty V from ⟨pairsR (0, false)⟩)
    have hS := Fintype.card_pos_iff.mpr (show Nonempty W from ⟨pairsS (0, false)⟩)
    have copies : Fintype.card (Copies R) = Fintype.card (Copies S) := by
      rw [copies_card R pR tR, copies_card S pS tS]
      omega
    exact ⟨restrictIso R S f (map_inside R S f copies pairsS edgesS boundS pS tS)⟩
  · rintro ⟨e⟩
    exact ⟨mapIso R S e⟩

end GraphIsoResearch.InflationCancellation
