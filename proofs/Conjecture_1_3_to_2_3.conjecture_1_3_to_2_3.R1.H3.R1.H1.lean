import OMAReductions.R_Conjecture_1_3_to_2_3_conjecture_1_3_to_2_3_R1_H3_R1

-- Pouzet's automorphism argument is also formalized for bijective ranks in
-- wp-1-3-2-3-conjecture.R1 by @wispiANt, whose finite-order rigidity lemma
-- is reused here. The finite, nonempty extension
-- construction follows the original target's width-two proof by @sobrien032.
-- The second case counts orientations on the subset closed under exchange.

namespace OneThirdTwoThirds.AutoCount

variable {P : Type} [Finite P] [PartialOrder P]

/-- The exact range condition used by a one-based linear-extension encoding. -/
def IsExtension (f : P →o ℕ) : Prop :=
  Set.range f = Set.Icc 1 (Nat.card P)

/-- Every family defined by the exact range condition is finite. -/
theorem extension_finite (E : Set (P →o ℕ))
    (hE : ∀ f, f ∈ E ↔ IsExtension f) : E.Finite := by
  have bounded : (Set.pi Set.univ (fun _ : P => Set.Icc 1 (Nat.card P))).Finite :=
    Set.Finite.pi fun _ => Set.finite_Icc _ _
  refine (bounded.preimage DFunLike.coe_injective.injOn).subset ?_
  intro f hf p _
  show f p ∈ Set.Icc 1 (Nat.card P)
  rw [← (hE f).1 hf]
  exact Set.mem_range_self p

/-- A rank map with the prescribed one-based image exists for every finite poset. -/
theorem extension_exists (P : Type) [Finite P] [PartialOrder P] :
    ∃ f : P →o ℕ, IsExtension f := by
  classical
  have hfin : Finite (LinearExtension P) := ‹Finite P›
  let inst : Fintype (LinearExtension P) := Fintype.ofFinite (LinearExtension P)
  have hc : Fintype.card (LinearExtension P) = Nat.card P :=
    (Nat.card_eq_fintype_card (α := LinearExtension P)).symm
  let e : Fin (Nat.card P) ≃o LinearExtension P :=
    Fintype.orderIsoFinOfCardEq (LinearExtension P) hc
  refine ⟨⟨fun p => (e.symm (toLinearExtension p)).val + 1, ?_⟩, ?_⟩
  · intro a b hab
    have h : e.symm (toLinearExtension a) ≤ e.symm (toLinearExtension b) :=
      e.symm.monotone (toLinearExtension.monotone hab)
    have h' : (e.symm (toLinearExtension a)).val ≤
        (e.symm (toLinearExtension b)).val := h
    exact Nat.succ_le_succ h'
  · ext k
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨Nat.succ_le_succ (Nat.zero_le _),
        Nat.succ_le_of_lt (e.symm (toLinearExtension p)).isLt⟩
    · rintro ⟨h1, h2⟩
      have hk : k - 1 < Nat.card P := by omega
      refine ⟨e ⟨k - 1, hk⟩, ?_⟩
      show (e.symm (e ⟨k - 1, hk⟩)).val + 1 = k
      rw [OrderIso.symm_apply_apply]
      show k - 1 + 1 = k
      omega

/-- Any exact-range family contains a rank map. -/
theorem extension_nonempty (E : Set (P →o ℕ))
    (hE : ∀ f, f ∈ E ↔ IsExtension f) : E.Nonempty := by
  obtain ⟨f, hf⟩ := extension_exists P
  exact ⟨f, (hE f).2 hf⟩

/-- The exact-range family has positive finite cardinality. -/
theorem extension_ncard_pos (E : Set (P →o ℕ))
    (hE : ∀ f, f ∈ E ↔ IsExtension f) : 0 < E.ncard :=
  (Set.ncard_pos (extension_finite E hE)).2 (extension_nonempty E hE)

/-- Every exact-range rank map is injective. -/
theorem extension_injective (E : Set (P →o ℕ))
    (hE : ∀ f, f ∈ E ↔ IsExtension f) {f : P →o ℕ} (hf : f ∈ E) :
    Function.Injective f := by
  have hc : (f '' Set.univ).ncard = (Set.univ : Set P).ncard := by
    rw [Set.image_univ, (hE f).1 hf, Set.ncard_univ, ← Finset.coe_Icc,
      Set.ncard_coe_finset, Nat.card_Icc]
    omega
  exact Set.injOn_univ.1 (Set.injOn_of_ncard_image_eq hc)

/-- Precomposing a rank map by an order automorphism's inverse relabels it. -/
noncomputable def relabel (E : Set (P →o ℕ))
    (hE : ∀ f, f ∈ E ↔ IsExtension f) (e : P ≃o P) : E ≃ E where
  toFun f := by
    refine ⟨⟨fun x => f.1 (e.symm x), fun a b hab =>
      f.1.monotone (OrderIso.monotone (e.symm : P ≃o P) hab)⟩, (hE _).2 ?_⟩
    change Set.range ((f.1 : P → ℕ) ∘ e.symm) = Set.Icc 1 (Nat.card P)
    rw [e.symm.surjective.range_comp, (hE _).1 f.2]
  invFun f := by
    refine ⟨⟨fun x => f.1 (e x), fun a b hab =>
      f.1.monotone (OrderIso.monotone e hab)⟩, (hE _).2 ?_⟩
    change Set.range ((f.1 : P → ℕ) ∘ e) = Set.Icc 1 (Nat.card P)
    rw [e.surjective.range_comp, (hE _).1 f.2]
  left_inv f := by
    apply Subtype.ext
    ext x
    change f.1 (e.symm (e x)) = f.1 x
    rw [e.symm_apply_apply]
  right_inv f := by
    apply Subtype.ext
    ext x
    change f.1 (e (e.symm x)) = f.1 x
    rw [e.apply_symm_apply]

/-- Exact invariance of the number of extensions placing `x` before `y`. -/
theorem before_ncard_invariant (E : Set (P →o ℕ))
    (hE : ∀ f, f ∈ E ↔ IsExtension f) (e : P ≃o P) (x y : P) :
    ({f ∈ E | f x < f y} : Set (P →o ℕ)).ncard =
      ({f ∈ E | f (e x) < f (e y)} : Set (P →o ℕ)).ncard := by
  classical
  let r := relabel E hE e
  let transport : {f : E // f.val x < f.val y} ≃
      {f : E // f.val (e x) < f.val (e y)} :=
    r.subtypeEquiv fun f => by
      change f.1 x < f.1 y ↔
        f.1 (e.symm (e x)) < f.1 (e.symm (e y))
      simp
  exact Set.ncard_congr'
    ((Equiv.subtypeSubtypeEquivSubtypeInter (· ∈ E)
      (fun f : P →o ℕ => f x < f y)).symm.trans
      (transport.trans (Equiv.subtypeSubtypeEquivSubtypeInter (· ∈ E)
        (fun f : P →o ℕ => f (e x) < f (e y)))) )

end OneThirdTwoThirds.AutoCount

namespace OneThirdTwoThirds

variable {ι α β : Type*}

/-- Number of rankings putting `x` strictly before `y`. -/
def pairCount [Fintype ι] [LinearOrder β] (rank : ι → α → β) (x y : α) : ℕ :=
  (Finset.univ.filter fun i => rank i x < rank i y).card

/-- `x` is before `y` in strictly more than two thirds of the rankings. -/
def Strong [Fintype ι] [LinearOrder β] (rank : ι → α → β) (x y : α) : Prop :=
  2 * Fintype.card ι < 3 * pairCount rank x y

/-- The pair `(x,y)` has frequency between one and two thirds, inclusively. -/
def Balanced [Fintype ι] [LinearOrder β] (rank : ι → α → β) (x y : α) : Prop :=
  Fintype.card ι ≤ 3 * pairCount rank x y ∧
    3 * pairCount rank x y ≤ 2 * Fintype.card ι

section Majority

variable [Fintype ι] [LinearOrder β]

lemma pairCount_self (rank : ι → α → β) (x : α) : pairCount rank x x = 0 := by
  simp [pairCount]

lemma pairCount_swap_add (rank : ι → α → β)
    (hinj : ∀ i, Function.Injective (rank i)) {x y : α} (hxy : x ≠ y) :
    pairCount rank x y + pairCount rank y x = Fintype.card ι := by
  classical
  let A : Finset ι := Finset.univ.filter fun i => rank i x < rank i y
  let B : Finset ι := Finset.univ.filter fun i => rank i y < rank i x
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro i hi hj
    exact (not_lt_of_ge (le_of_lt ((Finset.mem_filter.mp hj).2)))
      ((Finset.mem_filter.mp hi).2)
  have hcover : A ∪ B = Finset.univ := by
    ext i
    constructor
    · intro _
      exact Finset.mem_univ _
    · intro _
      have hne : rank i x ≠ rank i y := by
        intro h
        exact hxy (hinj i h)
      rcases lt_or_gt_of_ne hne with h | h
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
  change A.card + B.card = Finset.univ.card
  rw [← Finset.card_union_of_disjoint hdisj, hcover]

lemma strong_irrefl (rank : ι → α → β) (x : α) : ¬ Strong rank x x := by
  simp [Strong, pairCount_self]

lemma strong_total (rank : ι → α → β)
    (hinj : ∀ i, Function.Injective (rank i))
    (hno : ∀ x y : α, x ≠ y → ¬ Balanced rank x y)
    {x y : α} (hxy : x ≠ y) : Strong rank x y ∨ Strong rank y x := by
  by_cases hstrong : Strong rank x y
  · exact Or.inl hstrong
  · right
    have hsum := pairCount_swap_add rank hinj hxy
    have hupper : 3 * pairCount rank x y ≤ 2 * Fintype.card ι := by
      exact Nat.le_of_not_gt hstrong
    have hsmall : 3 * pairCount rank x y < Fintype.card ι := by
      by_contra hnot
      exact hno x y hxy ⟨Nat.le_of_not_gt hnot, hupper⟩
    unfold Strong
    omega

lemma strong_trans [Nonempty ι] (rank : ι → α → β)
    (hno : ∀ x y : α, x ≠ y → ¬ Balanced rank x y)
    {x y z : α} : Strong rank x y → Strong rank y z → Strong rank x z := by
  classical
  intro hxy hyz
  let A : Finset ι := Finset.univ.filter fun i => rank i x < rank i y
  let B : Finset ι := Finset.univ.filter fun i => rank i y < rank i z
  let C : Finset ι := Finset.univ.filter fun i => rank i x < rank i z
  have hinter : A ∩ B ⊆ C := by
    intro i hi
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    exact lt_trans (Finset.mem_filter.mp (Finset.mem_inter.mp hi).1).2
      (Finset.mem_filter.mp (Finset.mem_inter.mp hi).2).2
  have hunion : A ∪ B ⊆ Finset.univ := by
    intro i _
    exact Finset.mem_univ _
  have hcard : A.card + B.card ≤ Fintype.card ι + C.card := by
    have hinter_card : (A ∩ B).card ≤ C.card := Finset.card_le_card hinter
    have hunion_card : (A ∪ B).card ≤ Fintype.card ι := by
      simpa only [Fintype.card] using Finset.card_le_card hunion
    have hformula := Finset.card_inter_add_card_union A B
    omega
  have hxys : 2 * Fintype.card ι < 3 * A.card := by
    simpa [Strong, pairCount, A] using hxy
  have hyzs : 2 * Fintype.card ι < 3 * B.card := by
    simpa [Strong, pairCount, B] using hyz
  have hsmall : Fintype.card ι < 3 * C.card := by
    omega
  have hpos : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr inferInstance
  have hxz : x ≠ z := by
    intro hxz
    subst z
    have hzero : C.card = 0 := by simp [C]
    omega
  change 2 * Fintype.card ι < 3 * C.card
  by_contra hnot
  have hupper : 3 * C.card ≤ 2 * Fintype.card ι := Nat.le_of_not_gt hnot
  exact hno x z hxz ⟨Nat.le_of_lt hsmall, hupper⟩

end Majority

section Rigidity

/-- A finite strict total relation has no nontrivial order-preserving
permutation: each point is characterized by the number of predecessors. -/
lemma fixed_of_preserves_total [Fintype α] (R : α → α → Prop)
    (irrefl : ∀ x, ¬ R x x) (transitive : ∀ {x y z}, R x y → R y z → R x z)
    (total : ∀ x y, x ≠ y → R x y ∨ R y x) (e : α ≃ α)
    (preserves : ∀ x y, R x y ↔ R (e x) (e y)) : ∀ x, e x = x := by
  classical
  let pred (x : α) := Finset.univ.filter (fun z => R z x)
  have increases {x y : α} (h : R x y) : (pred x).card < (pred y).card := by
    have sub : pred x ⊆ pred y := by
      intro z hz
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, transitive (Finset.mem_filter.mp hz).2 h⟩
    apply Finset.card_lt_card ((Finset.ssubset_iff_of_subset sub).2 ?_)
    exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩,
      fun hx => irrefl x (Finset.mem_filter.mp hx).2⟩
  intro x
  have same : (pred x).card = (pred (e x)).card := Finset.card_equiv e (by
    intro z
    simpa only [pred, Finset.mem_filter, Finset.mem_univ, true_and] using preserves z x)
  by_contra ne
  rcases total (e x) x ne with h | h
  · exact (increases h).ne same.symm
  · exact (increases h).ne same

end Rigidity

theorem strong_equiv_eq_id [Fintype ι] [Nonempty ι] [LinearOrder β] [Fintype α]
    (rank : ι → α → β) (hinj : ∀ i, Function.Injective (rank i))
    (hno : ∀ x y : α, x ≠ y → ¬ Balanced rank x y)
    (e : Equiv.Perm α)
    (hpres : ∀ x y, Strong rank (e x) (e y) ↔ Strong rank x y) :
    e = Equiv.refl α := by
  apply Equiv.ext
  intro x
  apply fixed_of_preserves_total (Strong rank) (strong_irrefl rank)
    (strong_trans rank hno) (fun a b hab => strong_total rank hinj hno hab) e _ x
  intro a b
  exact (hpres a b).symm

end OneThirdTwoThirds

namespace PosetCountingBridge

theorem filter_card {P : Type} [PartialOrder P] (E : Set (P →o ℕ)) [Fintype E] (x y : P) :
    (Finset.univ.filter (fun f : E => f.val x < f.val y)).card =
      {f ∈ E | f x < f y}.ncard := by
  classical
  rw [← Fintype.card_subtype]
  rw [← Nat.card_eq_fintype_card]
  exact Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter (· ∈ E)
    (fun f : P →o ℕ => f x < f y))

theorem ratio_of_counts {n k : ℕ} (hn : 0 < n) (lo : n ≤ 3*k) (hi : 3*k ≤ 2*n) :
    (k / n : ℚ) ∈ Set.Icc (1/3) (2/3) := by
  have pos : (0 : ℚ) < n := by exact_mod_cast hn
  constructor
  · rw [le_div_iff₀ pos]
    linarith [show (n : ℚ) ≤ 3*k by exact_mod_cast lo]
  · rw [div_le_iff₀ pos]
    linarith [show (3 : ℚ)*k ≤ 2*n by exact_mod_cast hi]

end PosetCountingBridge

namespace OneThirdTwoThirds

variable {P : Type} [Finite P] [PartialOrder P]

/-- The label exchange always preserves the range. Monotonicity is the only
condition that can fail. -/
def swappable [DecidableEq P] (E : Set (P →o ℕ)) (x y : P) : Set (P →o ℕ) :=
  {f ∈ E | Monotone (f ∘ Equiv.swap x y)}

theorem balanced_of_swappable [DecidableEq P] (E : Set (P →o ℕ))
    (hE : ∀ f, f ∈ E ↔ Set.range f = Set.Icc 1 (Nat.card P))
    {x y : P} (hne : x ≠ y)
    (hmass : 2 * E.ncard ≤ 3 * (swappable E x y).ncard)
    (hpos : 0 < E.ncard) :
    (({f ∈ E | f x < f y}.ncard : ℚ) / E.ncard) ∈ Set.Icc (1/3) (2/3) := by
  classical
  have efin := AutoCount.extension_finite E hE
  have distinct (f : P →o ℕ) (hf : f ∈ E) : f x ≠ f y :=
    (AutoCount.extension_injective E hE hf).ne hne
  let S := swappable E x y
  let flip (f : S) : P →o ℕ := ⟨f.val ∘ Equiv.swap x y, f.property.2⟩
  have flip_mem (f : S) : flip f ∈ S := by
    constructor
    · apply (hE _).2
      change Set.range ((f.val : P → ℕ) ∘ Equiv.swap x y) = _
      rw [(Equiv.swap x y).surjective.range_comp, (hE _).1 f.property.1]
    · change Monotone (((f.val : P → ℕ) ∘ Equiv.swap x y) ∘ Equiv.swap x y)
      intro a b hab
      simpa [Function.comp_apply] using f.val.monotone hab
  let exchange : S ≃ S :=
    { toFun := fun f => ⟨flip f, flip_mem f⟩
      invFun := fun f => ⟨flip f, flip_mem f⟩
      left_inv := by intro f; ext p; simp [flip]
      right_inv := by intro f; ext p; simp [flip] }
  have symmetric : {f ∈ S | f x < f y}.ncard = {f ∈ S | f y < f x}.ncard := by
    let e : {f : S // f.val x < f.val y} ≃ {f : S // f.val y < f.val x} :=
      exchange.subtypeEquiv fun f => by simp [exchange, flip]
    exact Nat.card_congr ((Equiv.subtypeSubtypeEquivSubtypeInter (· ∈ S)
      (fun f : P →o ℕ => f x < f y)).symm.trans
      (e.trans (Equiv.subtypeSubtypeEquivSubtypeInter (· ∈ S) (fun f : P →o ℕ => f y < f x))))
  have partition (U : Set (P →o ℕ)) (hu : U ⊆ E) :
      {f ∈ U | f x < f y}.ncard + {f ∈ U | f y < f x}.ncard = U.ncard := by
    have heq : {f ∈ U | f x < f y} ∪ {f ∈ U | f y < f x} = U := by
      ext f
      exact ⟨fun h => h.elim And.left And.left, fun h =>
        ((distinct f (hu h)).lt_or_gt).elim (fun hlt => Or.inl ⟨h, hlt⟩)
          (fun hgt => Or.inr ⟨h, hgt⟩)⟩
    have hd : Disjoint {f ∈ U | f x < f y} {f ∈ U | f y < f x} := by
      rw [Set.disjoint_left]
      exact fun _ h k => (not_lt_of_gt h.2) k.2
    exact (Set.ncard_union_eq hd ((efin.subset hu).subset fun _ h => h.1)
      ((efin.subset hu).subset fun _ h => h.1)).symm.trans (congrArg Set.ncard heq)
  have sub : S ⊆ E := fun _ h => h.1
  have le_count (a b : P) :
      {f ∈ S | f a < f b}.ncard ≤ {f ∈ E | f a < f b}.ncard :=
    Set.ncard_le_ncard (fun _ h => ⟨sub h.1, h.2⟩) (efin.subset fun _ h => h.1)
  have hs := partition S sub
  have he := partition E (fun _ h => h)
  have hf := le_count x y
  have hr := le_count y x
  change 2 * E.ncard ≤ 3 * S.ncard at hmass
  have lower : E.ncard ≤ 3 * {f ∈ E | f x < f y}.ncard := by omega
  have upper : 3 * {f ∈ E | f x < f y}.ncard ≤ 2 * E.ncard := by omega
  have den : (0 : ℚ) < E.ncard := by exact_mod_cast hpos
  constructor
  · rw [le_div_iff₀ den]
    linarith [show (E.ncard : ℚ) ≤ 3 * {f ∈ E | f x < f y}.ncard by exact_mod_cast lower]
  · rw [div_le_iff₀ den]
    linarith [show (3 : ℚ) * {f ∈ E | f x < f y}.ncard ≤ 2 * E.ncard by exact_mod_cast upper]

end OneThirdTwoThirds

open OneThirdTwoThirds OneThirdTwoThirds.AutoCount

theorem OMA.solution : OMA.R_Conjecture_1_3_to_2_3_conjecture_1_3_to_2_3_R1_H3_R1.H1 := by
  intro P _ _ _ E hE cases
  classical
  have hn := extension_ncard_pos E hE
  rcases cases with ⟨e, x, moved⟩ | ⟨x, y, hxy, hswap⟩
  · letI : Fintype P := Fintype.ofFinite P
    letI : Fintype E := (extension_finite E hE).fintype
    haveI : Nonempty E := (extension_nonempty E hE).to_subtype
    let rank (f : E) (a : P) := f.val a
    have count (a b : P) : pairCount rank a b = {f ∈ E | f a < f b}.ncard :=
      PosetCountingBridge.filter_card E a b
    by_contra noPair
    have noBalanced (a b : P) (_ : a ≠ b) : ¬ Balanced rank a b := by
      intro h
      obtain ⟨lo, hi⟩ := h
      rw [count, Set.fintypeCard_eq_ncard] at lo hi
      exact noPair ⟨a, b, PosetCountingBridge.ratio_of_counts hn lo hi⟩
    have invariant (a b : P) : Strong rank (e a) (e b) ↔ Strong rank a b := by
      unfold Strong
      rw [count, count, before_ncard_invariant E hE e a b]
    have fixed := strong_equiv_eq_id rank (fun f => extension_injective E hE f.property)
      noBalanced e.toEquiv invariant
    exact moved (congrArg (fun k : P ≃ P => k x) fixed)
  · exact ⟨x, y, balanced_of_swappable E hE hxy hswap hn⟩
