import OMAStatements.S_mo_324744

namespace OMA.P_mo_324744

open OMA.S_mo_324744
open scoped Matrix BigOperators

private def zbinom (a b : ℤ) : ℤ :=
  if 0 ≤ a ∧ 0 ≤ b then (a.toNat.choose b.toNat : ℤ) else 0

private def staircasePartitions (n : ℕ) : Finset (Fin n → Fin n) :=
  Finset.univ.filter fun lam =>
    (∀ i j : Fin n, i ≤ j → (lam j : ℕ) ≤ (lam i : ℕ)) ∧
    (∀ j : Fin n, (lam j : ℕ) ≤ n - 1 - j.val)

private def innerMat (n : ℕ) (lam : Fin n → Fin n) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => zbinom ((n - 1 - i.val : ℕ) : ℤ) ((lam j : ℤ) - (j.val : ℤ) + (i.val : ℤ))

private def matQ1 (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j =>
    zbinom ((i.val : ℤ) + (j.val : ℤ) + 1) (2 * (j.val : ℤ) - (i.val : ℤ)) +
    zbinom ((i.val : ℤ) + (j.val : ℤ)) (2 * (j.val : ℤ) - (i.val : ℤ) - 1)

private def matQ2 (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j =>
    zbinom ((i.val : ℤ) + (j.val : ℤ)) (2 * (j.val : ℤ) - (i.val : ℤ))

/-! ### Part 1: Binomial identities for `zbinom` -/

private lemma zbinom_eq_zero_of_lt {a b : ℤ} (hb : b < 0) : zbinom a b = 0 := by
  unfold zbinom
  have : ¬ (0 ≤ a ∧ 0 ≤ b) := by omega
  simp [this]

private lemma zbinom_eq_zero_of_gt {a b : ℤ} (ha : 0 ≤ a) (hab : a < b) : zbinom a b = 0 := by
  unfold zbinom
  have hb : 0 ≤ b := by omega
  simp only [ha, hb, and_self, ↓reduceIte]
  exact_mod_cast Nat.choose_eq_zero_of_lt (by omega)

private lemma zbinom_of_nat (a b : ℕ) : zbinom (a : ℤ) (b : ℤ) = (a.choose b : ℤ) := by
  unfold zbinom
  simp

private lemma zbinom_symm {a : ℕ} (b : ℤ) : zbinom (a : ℤ) b = zbinom (a : ℤ) ((a : ℤ) - b) := by
  by_cases hb0 : b < 0
  · rw [zbinom_eq_zero_of_lt hb0, zbinom_eq_zero_of_gt (by omega) (by omega)]
  · by_cases hba : (a : ℤ) < b
    · rw [zbinom_eq_zero_of_gt (by omega) hba, zbinom_eq_zero_of_lt (by omega)]
    · have hb_nn : 0 ≤ b := by omega
      have hsub_nn : 0 ≤ (a : ℤ) - b := by omega
      unfold zbinom
      simp only [Nat.cast_nonneg, hb_nn, hsub_nn, and_self, ↓reduceIte, Int.toNat_natCast]
      have hle : b.toNat ≤ a := by omega
      have hsub : ((a : ℤ) - b).toNat = a - b.toNat := by omega
      rw [hsub, Nat.choose_symm hle]

private lemma zbinom_succ (a : ℕ) (b : ℤ) :
    zbinom ((a + 1 : ℕ) : ℤ) (b + 1) = zbinom (a : ℤ) b + zbinom (a : ℤ) (b + 1) := by
  by_cases hb : b < -1
  · rw [zbinom_eq_zero_of_lt (by omega), zbinom_eq_zero_of_lt (by omega),
      zbinom_eq_zero_of_lt (by omega), add_zero]
  · by_cases hb1 : b = -1
    · subst hb1
      simp only [neg_add_cancel, zbinom_eq_zero_of_lt (show (-1 : ℤ) < 0 by omega), zero_add]
      rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, zbinom_of_nat, zbinom_of_nat]
      simp
    · have hb0 : 0 ≤ b := by omega
      have hb_eq : b = (b.toNat : ℤ) := by omega
      rw [hb_eq]
      have h1 : ((b.toNat : ℤ) + 1) = ((b.toNat + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [h1, zbinom_of_nat, zbinom_of_nat, zbinom_of_nat, Nat.choose_succ_succ]
      push_cast
      ring

private lemma fin_mk_ne {n a b : ℕ} {ha : a < n} {hb : b < n} (h : a ≠ b) :
    (⟨a, ha⟩ : Fin n) ≠ ⟨b, hb⟩ :=
  fun heq => h (congrArg Fin.val heq)

private lemma zbinom_vandermonde (a b : ℕ) (s : ℤ) :
    ∑ k ∈ Finset.range (a + 1), zbinom (a : ℤ) (k : ℤ) * zbinom (b : ℤ) (s - (k : ℤ)) =
      zbinom ((a + b : ℕ) : ℤ) s := by
  have hz0 : ∀ m : ℕ, zbinom (m : ℤ) 0 = 1 := fun m => by
    rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, zbinom_of_nat]; simp
  induction a generalizing s with
  | zero =>
    simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, sub_zero, zero_add]
    have h00 : zbinom 0 0 = 1 := by simpa using hz0 0
    rw [h00, one_mul]
  | succ a ih =>
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, sub_zero, hz0, one_mul]
    have hsplit :
        ∑ k ∈ Finset.range (a + 1),
          zbinom ((a + 1 : ℕ) : ℤ) ((k + 1 : ℕ) : ℤ) * zbinom (b : ℤ) (s - ((k + 1 : ℕ) : ℤ)) =
        (∑ k ∈ Finset.range (a + 1),
          zbinom (a : ℤ) (k : ℤ) * zbinom (b : ℤ) ((s - 1) - (k : ℤ))) +
        (∑ k ∈ Finset.range (a + 1),
          zbinom (a : ℤ) ((k + 1 : ℕ) : ℤ) * zbinom (b : ℤ) (s - ((k + 1 : ℕ) : ℤ))) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro k _
      have hcast : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by push_cast; ring
      rw [hcast, zbinom_succ a (k : ℤ)]
      have hs : s - ((k : ℤ) + 1) = (s - 1) - (k : ℤ) := by ring
      rw [hs]
      ring
    rw [hsplit, ih (s - 1)]
    have hshift :
        (∑ k ∈ Finset.range (a + 1),
          zbinom (a : ℤ) ((k + 1 : ℕ) : ℤ) * zbinom (b : ℤ) (s - ((k + 1 : ℕ) : ℤ))) +
        zbinom (b : ℤ) s =
        ∑ k ∈ Finset.range (a + 1), zbinom (a : ℤ) (k : ℤ) * zbinom (b : ℤ) (s - (k : ℤ)) := by
      have h1 :
          ∑ k ∈ Finset.range (a + 1), zbinom (a : ℤ) (k : ℤ) * zbinom (b : ℤ) (s - (k : ℤ)) =
          (∑ k ∈ Finset.range a,
            zbinom (a : ℤ) ((k + 1 : ℕ) : ℤ) * zbinom (b : ℤ) (s - ((k + 1 : ℕ) : ℤ))) +
          zbinom (a : ℤ) 0 * zbinom (b : ℤ) (s - 0) :=
        Finset.sum_range_succ' _ a
      rw [h1, Finset.sum_range_succ, hz0, sub_zero, one_mul]
      have hz : zbinom (a : ℤ) ((a + 1 : ℕ) : ℤ) = 0 :=
        zbinom_eq_zero_of_gt (by omega) (by omega)
      rw [hz, zero_mul, add_zero]
    rw [add_assoc, hshift, ih s]
    have hcast : ((a + 1 + b : ℕ) : ℤ) = ((a + b + 1 : ℕ) : ℤ) := by push_cast; ring
    have hs1 : s = (s - 1) + 1 := by ring
    rw [hcast]
    conv_rhs => rw [hs1, zbinom_succ (a + b) (s - 1)]
    simp [← hs1]

private lemma zbinom_fin_sum {n : ℕ} (a : ℕ) (ha : 2 * a < 2 * n - 1) (f : Fin (2 * n - 1) → ℤ) :
    ∑ c : Fin (2 * n - 1), zbinom (a : ℤ) ((c.val : ℤ) - (a : ℤ)) * f c =
      ∑ k ∈ Finset.range (a + 1), zbinom (a : ℤ) (k : ℤ) *
        f ⟨min (a + k) (2 * n - 2), by omega⟩ := by
  let S : Finset (Fin (2 * n - 1)) :=
    (Finset.range (a + 1)).image fun k => ⟨min (a + k) (2 * n - 2), by omega⟩
  rw [← Finset.sum_subset (Finset.subset_univ S)]
  · rw [Finset.sum_image]
    · apply Finset.sum_congr rfl
      intro k hk
      have hk' := Finset.mem_range.mp hk
      have hmin : min (a + k) (2 * n - 2) = a + k := by omega
      have hsub : ((min (a + k) (2 * n - 2) : ℕ) : ℤ) - (a : ℤ) = (k : ℤ) := by
        rw [hmin]; push_cast; ring
      rw [hsub]
    · intro k₁ h1 k₂ h2 heq
      have h1' := Finset.mem_range.mp h1
      have h2' := Finset.mem_range.mp h2
      have hv := congrArg Fin.val heq
      simp only at hv
      omega
  · intro c _ hnot
    have hout : c.val < a ∨ 2 * a < c.val := by
      by_contra h
      apply hnot
      rw [Finset.mem_image]
      refine ⟨c.val - a, Finset.mem_range.mpr (by omega), Fin.ext (by simp; omega)⟩
    rcases hout with hlt | hgt
    · rw [zbinom_eq_zero_of_lt (by omega), zero_mul]
    · rw [zbinom_eq_zero_of_gt (by omega) (by omega), zero_mul]

private lemma zbinom_row_sum {n : ℕ} (a : ℕ) (ha : 2 * a < 2 * n - 1) :
    ∑ c : Fin (2 * n - 1), zbinom (a : ℤ) ((c.val : ℤ) - (a : ℤ)) = (2 : ℤ) ^ a := by
  have h := zbinom_fin_sum a ha (fun _ => (1 : ℤ))
  simp only [mul_one] at h
  rw [h]
  simp_rw [zbinom_of_nat]
  exact_mod_cast Nat.sum_range_choose a

/-! ### Part 2: The rectangular binomial matrix `R` and reduction from `staircasePartitions` -/

private def R (n : ℕ) : Matrix (Fin n) (Fin (2 * n - 1)) ℤ :=
  Matrix.of fun i c => zbinom (i.val : ℤ) ((c.val : ℤ) - (i.val : ℤ))

private def strictInc (n m : ℕ) : Finset (Fin n → Fin m) :=
  Finset.univ.filter StrictMono

private lemma strictMono_le_val {n m : ℕ} {c : Fin n → Fin m} (hc : StrictMono c) (i : Fin n) :
    i.val ≤ (c i).val := by
  rcases n with _ | n
  · exact Fin.elim0 i
  · induction i using Fin.induction with
    | zero => exact Nat.zero_le _
    | succ i ih =>
      have hlt : (c i.castSucc).val < (c i.succ).val := hc (Fin.lt_def.mpr (by simp))
      have hcs : i.castSucc.val = i.val := rfl
      simp only [Fin.val_succ]
      omega

private lemma det_R_submatrix_zero_of_gt {n : ℕ} (c : Fin n → Fin (2 * n - 1)) (hc : StrictMono c)
    {r : Fin n} (hr : 2 * r.val < (c r).val) :
    ((R n).submatrix id c).det = 0 := by
  rw [Matrix.det_apply]
  apply Finset.sum_eq_zero
  intro σ _
  have hex : ∃ j : Fin n, (σ j).val ≤ r.val ∧ r.val ≤ j.val := by
    by_contra hall
    have hsub : (Finset.univ.filter fun j : Fin n => r.val ≤ j.val).image σ ⊆
        Finset.univ.filter fun i : Fin n => r.val < i.val := by
      intro i hi
      rcases Finset.mem_image.mp hi with ⟨j, hj, rfl⟩
      rw [Finset.mem_filter] at hj ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      by_contra hle
      exact hall ⟨j, by omega, hj.2⟩
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ σ.injective] at hcard
    have hunion : (Finset.univ.filter fun j : Fin n => r.val ≤ j.val) =
        insert r (Finset.univ.filter fun i : Fin n => r.val < i.val) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    rw [hunion, Finset.card_insert_of_notMem] at hcard
    · omega
    · rw [Finset.mem_filter]; omega
  rcases hex with ⟨j, hσj, hj⟩
  have h0 : ((R n).submatrix id c) (σ j) j = 0 := by
    simp only [Matrix.submatrix_apply, id_eq, R, Matrix.of_apply]
    have hcr : (c r).val ≤ (c j).val := by
      by_cases heq : r = j
      · rw [heq]
      · exact le_of_lt (hc (Fin.lt_def.mpr (by omega)))
    exact zbinom_eq_zero_of_gt (by omega) (by omega)
  have hprod0 : ∏ i : Fin n, ((R n).submatrix id c) (σ i) i = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ j) h0
  rw [hprod0, smul_zero]

private lemma sum_staircase_eq_sum_strictInc {n : ℕ} (hn : 1 ≤ n) (g : ℤ → ℤ) (hg0 : g 0 = 0) :
    ∑ lam ∈ staircasePartitions n, g (innerMat n lam).det =
      ∑ c ∈ strictInc n (2 * n - 1), g ((R n).submatrix id c).det := by
  let φ : (Fin n → Fin n) → (Fin n → Fin (2 * n - 1)) := fun lam j =>
    ⟨min ((lam (Fin.rev j)).val + j.val) (2 * n - 2), by omega⟩
  have hmem : ∀ lam ∈ staircasePartitions n, φ lam ∈ strictInc n (2 * n - 1) := by
    intro lam hlam
    rw [staircasePartitions, Finset.mem_filter] at hlam
    rcases hlam with ⟨_, hanti, hbd⟩
    rw [strictInc, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    intro j₁ j₂ hj
    have hrev : Fin.rev j₂ ≤ Fin.rev j₁ := Fin.rev_le_rev.mpr (le_of_lt hj)
    have hle := hanti (Fin.rev j₂) (Fin.rev j₁) hrev
    have hb1 := hbd (Fin.rev j₁)
    have hb2 := hbd (Fin.rev j₂)
    simp only [Fin.val_rev] at hb1 hb2
    show (φ lam j₁).val < (φ lam j₂).val
    simp only [φ]
    have : j₁.val < j₂.val := hj
    omega
  have hdet : ∀ lam ∈ staircasePartitions n,
      (innerMat n lam).det = ((R n).submatrix id (φ lam)).det := by
    intro lam hlam
    rw [staircasePartitions, Finset.mem_filter] at hlam
    rcases hlam with ⟨_, _, hbd⟩
    have hrev_det : (innerMat n lam).det =
        ((innerMat n lam).submatrix Fin.revPerm Fin.revPerm).det :=
      (Matrix.det_submatrix_equiv_self Fin.revPerm (innerMat n lam)).symm
    rw [hrev_det]
    congr 1
    ext i j
    simp only [Matrix.submatrix_apply, id_eq, innerMat, R, Matrix.of_apply, Fin.revPerm_apply,
      Fin.val_rev, φ]
    have hbj := hbd (Fin.rev j)
    simp only [Fin.val_rev] at hbj
    have hmin : min ((lam (Fin.rev j)).val + j.val) (2 * n - 2) = (lam (Fin.rev j)).val + j.val := by
      omega
    rw [hmin]
    congr 1
    · omega
    · omega
  have hinj : Set.InjOn φ (staircasePartitions n) := by
    intro lam₁ h1 lam₂ h2 heq
    rw [Finset.mem_coe, staircasePartitions, Finset.mem_filter] at h1 h2
    ext j
    have hval := congrArg (fun f => (f (Fin.rev j)).val) heq
    simp only [φ, Fin.rev_rev, Fin.val_rev] at hval
    have hb1 := h1.2.2 j
    have hb2 := h2.2.2 j
    omega
  rw [← Finset.sum_subset (Finset.image_subset_iff.mpr hmem)]
  · rw [Finset.sum_image hinj]
    apply Finset.sum_congr rfl
    intro lam hlam
    rw [hdet lam hlam]
  · intro c hc hnot
    rw [strictInc, Finset.mem_filter] at hc
    by_cases hbd : ∀ r : Fin n, (c r).val ≤ 2 * r.val
    · exfalso
      apply hnot
      rw [Finset.mem_image]
      let lam : Fin n → Fin n := fun j =>
        ⟨(c (Fin.rev j)).val - (Fin.rev j).val, by
          have := hbd (Fin.rev j)
          simp only [Fin.val_rev] at this ⊢
          omega⟩
      refine ⟨lam, ?_, ?_⟩
      · rw [staircasePartitions, Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_, ?_⟩
        · intro i j hij
          show (c (Fin.rev j)).val - (Fin.rev j).val ≤ (c (Fin.rev i)).val - (Fin.rev i).val
          have hrev : Fin.rev j ≤ Fin.rev i := Fin.rev_le_rev.mpr hij
          have hstep : ∀ a b : Fin n, a ≤ b → (c a).val - a.val ≤ (c b).val - b.val := by
            intro a b hab
            have hmono : ∀ d : ℕ, ∀ x y : Fin n, y.val = x.val + d → (c x).val + d ≤ (c y).val := by
              intro d
              induction d with
              | zero =>
                intro x y hxy
                have : x = y := Fin.ext (by omega)
                subst this; omega
              | succ d ih =>
                intro x y hxy
                have hy := y.isLt
                let z : Fin n := ⟨x.val + d, by omega⟩
                have h1 := ih x z rfl
                have h2 : (c z).val < (c y).val := hc.2 (Fin.lt_def.mpr (by show z.val < y.val; dsimp [z]; omega))
                omega
            have h1 := hmono (b.val - a.val) a b (by have : a.val ≤ b.val := hab; omega)
            have ha := strictMono_le_val hc.2 a
            have hab' : a.val ≤ b.val := hab
            omega
          exact hstep (Fin.rev j) (Fin.rev i) hrev
        · intro j
          show (c (Fin.rev j)).val - (Fin.rev j).val ≤ n - 1 - j.val
          have := hbd (Fin.rev j)
          simp only [Fin.val_rev] at this ⊢
          omega
      · ext j
        simp only [φ, lam, Fin.rev_rev]
        have hcj := strictMono_le_val hc.2 j
        have hcj2 := hbd j
        omega
    · have hex : ∃ r : Fin n, 2 * r.val < (c r).val := by
        by_contra hno
        exact hbd (fun r => by by_contra hgt; exact hno ⟨r, by omega⟩)
      rcases hex with ⟨r, hr⟩
      rw [det_R_submatrix_zero_of_gt c hc.2 hr, hg0]

/-! ### Part 3: Cauchy–Binet and proof of Question 2 -/

private lemma sum_strictInc_perm {n m : ℕ} {α : Type*} [AddCommMonoid α]
    (F : (Fin n → Fin m) → α) (hzero : ∀ f : Fin n → Fin m, ¬ Function.Injective f → F f = 0) :
    ∑ f : Fin n → Fin m, F f =
      ∑ c ∈ strictInc n m, ∑ τ : Equiv.Perm (Fin n), F (c ∘ τ) := by
  have h1 : ∑ f : Fin n → Fin m, F f =
      ∑ f ∈ Finset.univ.filter Function.Injective, F f := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro f _
    by_cases hf : Function.Injective f
    · simp [hf]
    · simp [hf, hzero f hf]
  rw [h1, ← Finset.sum_product']
  symm
  apply Finset.sum_bij (fun (p : (Fin n → Fin m) × Equiv.Perm (Fin n)) _ => p.1 ∘ p.2)
  · intro ⟨c, τ⟩ hp
    rw [Finset.mem_product, strictInc, Finset.mem_filter] at hp
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, hp.1.2.injective.comp τ.injective⟩
  · intro ⟨c₁, τ₁⟩ h1 ⟨c₂, τ₂⟩ h2 heq
    rw [Finset.mem_product, strictInc, Finset.mem_filter] at h1 h2
    dsimp only at h1 h2 heq
    have hrange : Set.range c₁ = Set.range c₂ := by
      have hr : Set.range (c₁ ∘ τ₁) = Set.range (c₂ ∘ τ₂) := congrArg Set.range heq
      rwa [Set.range_comp, Equiv.range_eq_univ, Set.image_univ,
        Set.range_comp, Equiv.range_eq_univ, Set.image_univ] at hr
    have hc_eq : c₁ = c₂ := by
      -- Two StrictMono functions Fin n → Fin m with the same range are equal
      have haux : ∀ k : ℕ, ∀ i : Fin n, i.val = k → c₁ i = c₂ i := by
        intro k
        induction k using Nat.strong_induction_on with
        | h k ih =>
          intro i hik
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hmem : c₁ i ∈ Set.range c₂ := by rw [← hrange]; exact ⟨i, rfl⟩
            rcases hmem with ⟨j, hj⟩
            have hji : j < i := by
              by_contra hge
              have hle : i ≤ j := le_of_not_gt hge
              have := h2.1.2.monotone hle
              rw [hj] at this
              exact not_lt_of_ge this hlt
            have heqj := ih j.val (by show j.val < k; have : j.val < i.val := hji; omega) j rfl
            rw [← heqj] at hj
            exact ne_of_lt hji (h1.1.2.injective hj)
          · have hmem : c₂ i ∈ Set.range c₁ := by rw [hrange]; exact ⟨i, rfl⟩
            rcases hmem with ⟨j, hj⟩
            have hji : j < i := by
              by_contra hge
              have hle : i ≤ j := le_of_not_gt hge
              have := h1.1.2.monotone hle
              rw [hj] at this
              exact not_lt_of_ge this hgt
            have heqj := ih j.val (by show j.val < k; have : j.val < i.val := hji; omega) j rfl
            rw [heqj] at hj
            exact ne_of_lt hji (h2.1.2.injective hj)
      ext i
      exact congrArg Fin.val (haux i.val i rfl)
    subst hc_eq
    have hτ_eq : τ₁ = τ₂ := by
      ext i
      exact congrArg Fin.val (h1.1.2.injective (congrFun heq i))
    subst hτ_eq
    rfl
  · intro f hf
    rw [Finset.mem_filter] at hf
    have hcard : (Finset.univ.image f).card = n := by
      rw [Finset.card_image_of_injective _ hf.2, Finset.card_fin]
    let e := (Finset.univ.image f).orderEmbOfFin hcard
    let c : Fin n → Fin m := fun i => e i
    have hc : StrictMono c := e.strictMono
    have hmem_img : ∀ i : Fin n, ∃ j : Fin n, c j = f i := by
      intro i
      have hfi : f i ∈ Set.range e := by
        rw [Finset.range_orderEmbOfFin]
        exact Finset.mem_coe.mpr (Finset.mem_image_of_mem f (Finset.mem_univ i))
      exact hfi
    let τ_fun : Fin n → Fin n := fun i => Classical.choose (hmem_img i)
    have hτ_spec : ∀ i : Fin n, c (τ_fun i) = f i := fun i => Classical.choose_spec (hmem_img i)
    have hτ_inj : Function.Injective τ_fun := by
      intro i j hij
      apply hf.2
      rw [← hτ_spec i, ← hτ_spec j, hij]
    let τ : Equiv.Perm (Fin n) := Equiv.ofBijective τ_fun (Finite.injective_iff_bijective.mp hτ_inj)
    refine ⟨(c, τ), ?_, ?_⟩
    · rw [Finset.mem_product, strictInc, Finset.mem_filter]
      exact ⟨⟨Finset.mem_univ _, hc⟩, Finset.mem_univ _⟩
    · ext i
      exact congrArg Fin.val (hτ_spec i)
  · intro _ _
    rfl

private lemma cauchy_binet {n m : ℕ} {S : Type*} [CommRing S]
    (A : Matrix (Fin n) (Fin m) S) (B : Matrix (Fin m) (Fin n) S) :
    (A * B).det = ∑ c ∈ strictInc n m, (A.submatrix id c).det * (B.submatrix c id).det := by
  rw [Matrix.det_apply]
  have h1 :
      ∑ σ : Equiv.Perm (Fin n), Equiv.Perm.sign σ • ∏ i : Fin n, (A * B) (σ i) i =
      ∑ f : Fin n → Fin m, (∏ i : Fin n, B (f i) i) * (A.submatrix id f).det := by
    simp_rw [Matrix.mul_apply, Fintype.prod_sum, Finset.smul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro f _
    simp_rw [Finset.prod_mul_distrib]
    have hpull :
        ∑ σ : Equiv.Perm (Fin n),
          Equiv.Perm.sign σ • ((∏ i : Fin n, A (σ i) (f i)) * (∏ i : Fin n, B (f i) i)) =
        (∏ i : Fin n, B (f i) i) * (A.submatrix id f).det := by
      rw [Matrix.det_apply, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro σ _
      simp only [Matrix.submatrix_apply, id_eq, Units.smul_def, zsmul_eq_mul]
      ring
    exact hpull
  rw [h1]
  rw [sum_strictInc_perm (fun f => (∏ i : Fin n, B (f i) i) * (A.submatrix id f).det)]
  · apply Finset.sum_congr rfl
    intro c _
    rw [Matrix.det_apply (M := B.submatrix c id), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro τ _
    have hsub : A.submatrix id (c ∘ τ) = (A.submatrix id c).submatrix id τ := rfl
    rw [hsub, Matrix.det_permute']
    simp only [Function.comp_apply, Matrix.submatrix_apply, id_eq, Units.smul_def, zsmul_eq_mul]
    ring
  · intro f hnot
    have hex : ∃ i j : Fin n, i ≠ j ∧ f i = f j := by
      by_contra hno
      apply hnot
      intro i j hij
      by_contra hne
      exact hno ⟨i, j, hne, hij⟩
    rcases hex with ⟨i, j, hne, hfij⟩
    have hdet0 : (A.submatrix id f).det = 0 := by
      apply Matrix.det_zero_of_column_eq hne
      intro r
      simp [hfij]
    rw [hdet0, mul_zero]

private lemma R_mul_transpose (n : ℕ) : R n * (R n)ᵀ = matQ2 n := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, R, matQ2, Matrix.of_apply]
  have h1 : ∀ c : Fin (2 * n - 1),
      zbinom (i.val : ℤ) ((c.val : ℤ) - (i.val : ℤ)) *
        zbinom (j.val : ℤ) ((c.val : ℤ) - (j.val : ℤ)) =
      zbinom (i.val : ℤ) ((c.val : ℤ) - (i.val : ℤ)) *
        zbinom (j.val : ℤ) ((2 * (j.val : ℤ) - (i.val : ℤ)) - ((c.val : ℤ) - (i.val : ℤ))) := by
    intro c
    congr 1
    rw [zbinom_symm]
    congr 1
    ring
  simp_rw [h1]
  rw [zbinom_fin_sum i.val (by omega)]
  have h2 :
      ∑ k ∈ Finset.range (i.val + 1),
        zbinom (i.val : ℤ) (k : ℤ) *
          zbinom (j.val : ℤ)
            (2 * (j.val : ℤ) - (i.val : ℤ) - (((min (i.val + k) (2 * n - 2) : ℕ) : ℤ) - (i.val : ℤ))) =
      ∑ k ∈ Finset.range (i.val + 1),
        zbinom (i.val : ℤ) (k : ℤ) *
          zbinom (j.val : ℤ) ((2 * (j.val : ℤ) - (i.val : ℤ)) - (k : ℤ)) := by
    apply Finset.sum_congr rfl
    intro k hk
    have hk' := Finset.mem_range.mp hk
    have hmin : min (i.val + k) (2 * n - 2) = i.val + k := by omega
    rw [hmin]
    congr 2
    push_cast
    ring
  rw [h2, zbinom_vandermonde]
  push_cast
  rfl

private lemma main_q2 (n : ℕ) :
    (matQ2 n).det = ∑ lam ∈ staircasePartitions n, (innerMat n lam).det ^ 2 := by
  by_cases hn0 : n = 0
  · subst hn0
    have hst : staircasePartitions 0 = {Fin.elim0} := by
      ext lam
      simp only [staircasePartitions, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton]
      constructor
      · intro _; ext i; exact Fin.elim0 i
      · intro _; exact ⟨fun i => Fin.elim0 i, fun j => Fin.elim0 j⟩
    rw [hst, Finset.sum_singleton]
    simp
  · rw [← R_mul_transpose n, cauchy_binet]
    rw [sum_staircase_eq_sum_strictInc (by omega) (fun x => x ^ 2) (by norm_num)]
    apply Finset.sum_congr rfl
    intro c _
    have htr : ((R n)ᵀ.submatrix c id) = ((R n).submatrix id c)ᵀ := rfl
    rw [htr, Matrix.det_transpose, sq]

/-! ### Part 4: Pfaffian, Minor Summation Formula, and `det = Pf^2` over `ℚ` -/

private def IsSkew {m : ℕ} (A : Matrix (Fin m) (Fin m) ℚ) : Prop :=
  (∀ i j, A j i = -A i j) ∧ (∀ i, A i i = 0)

private def pfaffian {k : ℕ} (A : Matrix (Fin (2 * k)) (Fin (2 * k)) ℚ) : ℚ :=
  (1 / ((2 ^ k * k.factorial : ℕ) : ℚ)) *
    ∑ σ : Equiv.Perm (Fin (2 * k)),
      (Equiv.Perm.sign σ : ℚ) *
        ∏ r : Fin k, A (σ ⟨2 * r.val, by omega⟩) (σ ⟨2 * r.val + 1, by omega⟩)

private lemma prod_fin_two_mul {k : ℕ} {α : Type*} [CommMonoid α] (f : Fin (2 * k) → α) :
    ∏ i : Fin (2 * k), f i =
      ∏ r : Fin k, f ⟨2 * r.val, by omega⟩ * f ⟨2 * r.val + 1, by omega⟩ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hsplit :
        ∏ i : Fin (2 * (k + 1)), f i =
        (∏ i : Fin (2 * k), f ⟨i.val, by omega⟩) *
          (f ⟨2 * k, by omega⟩ * f ⟨2 * k + 1, by omega⟩) := by
      rw [← Equiv.prod_comp (finCongr (show (2 * k + 1) + 1 = 2 * (k + 1) by omega))]
      rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc, mul_assoc]
      rfl
    rw [hsplit, Fin.prod_univ_castSucc, ih]
    rfl

private lemma pfaffian_mul_transpose {k m : ℕ}
    (X : Matrix (Fin (2 * k)) (Fin m) ℚ) (B : Matrix (Fin m) (Fin m) ℚ) :
    pfaffian (X * B * Xᵀ) =
      ∑ c ∈ strictInc (2 * k) m, (X.submatrix id c).det * pfaffian (B.submatrix c c) := by
  unfold pfaffian
  have hterm : ∀ σ : Equiv.Perm (Fin (2 * k)),
      ∏ r : Fin k, (X * B * Xᵀ) (σ ⟨2 * r.val, by omega⟩) (σ ⟨2 * r.val + 1, by omega⟩) =
      ∑ f : Fin (2 * k) → Fin m,
        (∏ i : Fin (2 * k), X (σ i) (f i)) *
        (∏ r : Fin k, B (f ⟨2 * r.val, by omega⟩) (f ⟨2 * r.val + 1, by omega⟩)) := by
    intro σ
    have hentry : ∀ r : Fin k,
        (X * B * Xᵀ) (σ ⟨2 * r.val, by omega⟩) (σ ⟨2 * r.val + 1, by omega⟩) =
        ∑ p : Fin m × Fin m,
          (X (σ ⟨2 * r.val, by omega⟩) p.1 * X (σ ⟨2 * r.val + 1, by omega⟩) p.2) *
            B p.1 p.2 := by
      intro r
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
      rw [Fintype.sum_prod_type]
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      ring
    simp_rw [hentry, Fintype.prod_sum]
    let e : (Fin k → Fin m × Fin m) ≃ (Fin (2 * k) → Fin m) :=
      { toFun := fun g i => if i.val % 2 = 0 then (g ⟨i.val / 2, by omega⟩).1
                             else (g ⟨i.val / 2, by omega⟩).2
        invFun := fun f r => (f ⟨2 * r.val, by omega⟩, f ⟨2 * r.val + 1, by omega⟩)
        left_inv := by
          intro g
          ext r
          · simp only [Nat.mul_mod_right, ↓reduceIte, Nat.mul_div_right _ (by omega : 0 < 2)]
          · have hm : (2 * r.val + 1) % 2 = 1 := by omega
            have hd : (2 * r.val + 1) / 2 = r.val := by omega
            simp only [hm, one_ne_zero, ↓reduceIte, hd]
        right_inv := by
          intro f
          ext i
          by_cases h : i.val % 2 = 0
          · simp only [h, ↓reduceIte]
            congr 1; congr 1; apply Fin.ext; dsimp; omega
          · simp only [h, ↓reduceIte]
            congr 1; congr 1; apply Fin.ext; dsimp; omega }
    rw [← Equiv.sum_comp e.symm]
    apply Finset.sum_congr rfl
    intro f _
    rw [Finset.prod_mul_distrib, prod_fin_two_mul]
    rfl
  have houter :
      (∑ σ : Equiv.Perm (Fin (2 * k)),
        (Equiv.Perm.sign σ : ℚ) *
          ∏ r : Fin k, (X * B * Xᵀ) (σ ⟨2 * r.val, by omega⟩) (σ ⟨2 * r.val + 1, by omega⟩)) =
      ∑ f : Fin (2 * k) → Fin m,
        ∑ σ : Equiv.Perm (Fin (2 * k)),
          (Equiv.Perm.sign σ : ℚ) *
            ((∏ i : Fin (2 * k), X (σ i) (f i)) *
              (∏ r : Fin k, B (f ⟨2 * r.val, by omega⟩) (f ⟨2 * r.val + 1, by omega⟩))) := by
    simp_rw [hterm, Finset.mul_sum]
    rw [Finset.sum_comm]
  have hgroup : ∀ f : Fin (2 * k) → Fin m,
      ∑ σ : Equiv.Perm (Fin (2 * k)),
        (Equiv.Perm.sign σ : ℚ) *
          ((∏ i : Fin (2 * k), X (σ i) (f i)) *
            (∏ r : Fin k, B (f ⟨2 * r.val, by omega⟩) (f ⟨2 * r.val + 1, by omega⟩))) =
      (X.submatrix id f).det *
        (∏ r : Fin k, B (f ⟨2 * r.val, by omega⟩) (f ⟨2 * r.val + 1, by omega⟩)) := by
    intro f
    rw [Matrix.det_apply, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro σ _
    have hsub : ∏ i : Fin (2 * k), (X.submatrix id f) (σ i) i = ∏ i : Fin (2 * k), X (σ i) (f i) := rfl
    rw [hsub, Units.smul_def, zsmul_eq_mul]
    ring
  have hgroup_sum :
      ∑ f : Fin (2 * k) → Fin m,
        ∑ σ : Equiv.Perm (Fin (2 * k)),
          (Equiv.Perm.sign σ : ℚ) *
            ((∏ i : Fin (2 * k), X (σ i) (f i)) *
              (∏ r : Fin k, B (f ⟨2 * r.val, by omega⟩) (f ⟨2 * r.val + 1, by omega⟩))) =
      ∑ f : Fin (2 * k) → Fin m,
        (X.submatrix id f).det *
          (∏ r : Fin k, B (f ⟨2 * r.val, by omega⟩) (f ⟨2 * r.val + 1, by omega⟩)) :=
    Finset.sum_congr rfl fun f _ => hgroup f
  rw [houter, hgroup_sum]
  rw [sum_strictInc_perm (fun f =>
    (X.submatrix id f).det *
      ∏ r : Fin k, B (f ⟨2 * r.val, by omega⟩) (f ⟨2 * r.val + 1, by omega⟩))]
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro c _
    have hτ : ∀ τ : Equiv.Perm (Fin (2 * k)),
        (X.submatrix id (c ∘ τ)).det *
          ∏ r : Fin k, B (c (τ ⟨2 * r.val, by omega⟩)) (c (τ ⟨2 * r.val + 1, by omega⟩)) =
        (X.submatrix id c).det *
          ((Equiv.Perm.sign τ : ℚ) *
            ∏ r : Fin k, (B.submatrix c c) (τ ⟨2 * r.val, by omega⟩) (τ ⟨2 * r.val + 1, by omega⟩)) := by
      intro τ
      have hsub : X.submatrix id (c ∘ τ) = (X.submatrix id c).submatrix id τ := rfl
      rw [hsub, Matrix.det_permute']
      simp only [Matrix.submatrix_apply]
      ring
    have hτ_sum :
        ∑ τ : Equiv.Perm (Fin (2 * k)),
          (X.submatrix id (c ∘ τ)).det *
            ∏ r : Fin k, B (c (τ ⟨2 * r.val, by omega⟩)) (c (τ ⟨2 * r.val + 1, by omega⟩)) =
        ∑ τ : Equiv.Perm (Fin (2 * k)),
          (X.submatrix id c).det *
            ((Equiv.Perm.sign τ : ℚ) *
              ∏ r : Fin k, (B.submatrix c c) (τ ⟨2 * r.val, by omega⟩) (τ ⟨2 * r.val + 1, by omega⟩)) :=
      Finset.sum_congr rfl fun τ _ => hτ τ
    simp only [Function.comp_apply]
    rw [hτ_sum, ← Finset.mul_sum]
    ring
  · intro f hnot
    have hex : ∃ i j : Fin (2 * k), i ≠ j ∧ f i = f j := by
      by_contra hno
      apply hnot
      intro i j hij
      by_contra hne
      exact hno ⟨i, j, hne, hij⟩
    rcases hex with ⟨i, j, hne, hfij⟩
    have hdet0 : (X.submatrix id f).det = 0 := by
      apply Matrix.det_zero_of_column_eq hne
      intro r
      simp [hfij]
    rw [hdet0, zero_mul]

private lemma strictInc_self (n : ℕ) : strictInc n n = {id} := by
  ext c
  simp only [strictInc, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · intro hc
    ext i
    have hle := strictMono_le_val hc i
    have hge : ∀ d : ℕ, ∀ j : Fin n, j.val + d = n - 1 → (c j).val + d ≤ n - 1 := by
      intro d
      induction d with
      | zero =>
        intro j _
        have := (c j).isLt
        omega
      | succ d ih =>
        intro j hjd
        have hj := j.isLt
        let j' : Fin n := ⟨j.val + 1, by omega⟩
        have h1 := ih j' (by show j.val + 1 + d = n - 1; omega)
        have h2 : (c j).val < (c j').val := hc (Fin.lt_def.mpr (by show j.val < j.val + 1; omega))
        omega
    have h2 := hge (n - 1 - i.val) i (by have := i.isLt; omega)
    have := i.isLt
    have := (c i).isLt
    simp only [id_eq]
    omega
  · rintro rfl
    exact strictMono_id

private lemma pfaffian_congr {k : ℕ}
    (P A : Matrix (Fin (2 * k)) (Fin (2 * k)) ℚ) :
    pfaffian (P * A * Pᵀ) = P.det * pfaffian A := by
  rw [pfaffian_mul_transpose, strictInc_self, Finset.sum_singleton]
  simp

private lemma pfaffian_zero_of_row_zero {k : ℕ}
    (A : Matrix (Fin (2 * (k + 1))) (Fin (2 * (k + 1))) ℚ)
    (hskew : IsSkew A) (hrow : ∀ j, A ⟨0, by omega⟩ j = 0) :
    pfaffian A = 0 := by
  unfold pfaffian
  suffices hsum : ∑ σ : Equiv.Perm (Fin (2 * (k + 1))),
      (Equiv.Perm.sign σ : ℚ) *
        ∏ r : Fin (k + 1), A (σ ⟨2 * r.val, by omega⟩) (σ ⟨2 * r.val + 1, by omega⟩) = 0 by
    rw [hsum, mul_zero]
  apply Finset.sum_eq_zero
  intro σ _
  let i0 := σ⁻¹ ⟨0, by omega⟩
  let r0 : Fin (k + 1) := ⟨i0.val / 2, by omega⟩
  have hσi0 : σ i0 = ⟨0, by omega⟩ := by simp [i0]
  have h0 : A (σ ⟨2 * r0.val, by omega⟩) (σ ⟨2 * r0.val + 1, by omega⟩) = 0 := by
    by_cases hev : i0.val % 2 = 0
    · have hi : (⟨2 * r0.val, by omega⟩ : Fin (2 * (k + 1))) = i0 :=
        Fin.ext (by show 2 * (i0.val / 2) = i0.val; omega)
      rw [hi, hσi0, hrow]
    · have hi : (⟨2 * r0.val + 1, by omega⟩ : Fin (2 * (k + 1))) = i0 :=
        Fin.ext (by show 2 * (i0.val / 2) + 1 = i0.val; omega)
      rw [hi, hσi0, hskew.1, hrow, neg_zero]
  rw [Finset.prod_eq_zero (Finset.mem_univ r0) h0, mul_zero]

private def swapPair {k : ℕ} (r : Fin (k + 1)) : Equiv.Perm (Fin (2 * (k + 1))) :=
  Equiv.swap ⟨0, by omega⟩ ⟨2 * r.val, by omega⟩ *
    Equiv.swap ⟨1, by omega⟩ ⟨2 * r.val + 1, by omega⟩

private lemma sign_swapPair {k : ℕ} (r : Fin (k + 1)) :
    Equiv.Perm.sign (swapPair r) = 1 := by
  unfold swapPair
  rw [map_mul]
  have hrlt := r.isLt
  by_cases hr : r.val = 0
  · have h1 : (⟨0, by omega⟩ : Fin (2 * (k + 1))) = ⟨2 * r.val, by omega⟩ := Fin.ext (by show 0 = 2 * r.val; omega)
    have h2 : (⟨1, by omega⟩ : Fin (2 * (k + 1))) = ⟨2 * r.val + 1, by omega⟩ := Fin.ext (by show 1 = 2 * r.val + 1; omega)
    rw [h1, h2, Equiv.swap_self, Equiv.swap_self]
    simp
  · have hne1 : (⟨0, by omega⟩ : Fin (2 * (k + 1))) ≠ ⟨2 * r.val, by omega⟩ := fin_mk_ne (by omega)
    have hne2 : (⟨1, by omega⟩ : Fin (2 * (k + 1))) ≠ ⟨2 * r.val + 1, by omega⟩ := fin_mk_ne (by omega)
    rw [Equiv.Perm.sign_swap hne1, Equiv.Perm.sign_swap hne2]
    norm_num

private lemma swapPair_apply_2r {k : ℕ} (r : Fin (k + 1)) :
    swapPair r ⟨2 * r.val, by omega⟩ = ⟨0, by omega⟩ := by
  unfold swapPair
  simp only [Equiv.Perm.coe_mul, Function.comp_apply]
  have hin : Equiv.swap (⟨1, by omega⟩ : Fin (2 * (k + 1))) ⟨2 * r.val + 1, by omega⟩ ⟨2 * r.val, by omega⟩ =
      ⟨2 * r.val, by omega⟩ :=
    Equiv.swap_apply_of_ne_of_ne (fin_mk_ne (by omega)) (fin_mk_ne (by omega))
  rw [hin, Equiv.swap_apply_right]

private lemma swapPair_apply_2r1 {k : ℕ} (r : Fin (k + 1)) :
    swapPair r ⟨2 * r.val + 1, by omega⟩ = ⟨1, by omega⟩ := by
  unfold swapPair
  simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_right]
  exact Equiv.swap_apply_of_ne_of_ne (fin_mk_ne (by omega)) (fin_mk_ne (by omega))

private lemma swapPair_apply_0 {k : ℕ} (r : Fin (k + 1)) :
    swapPair r ⟨0, by omega⟩ = ⟨2 * r.val, by omega⟩ := by
  unfold swapPair
  simp only [Equiv.Perm.coe_mul, Function.comp_apply]
  have hin : Equiv.swap (⟨1, by omega⟩ : Fin (2 * (k + 1))) ⟨2 * r.val + 1, by omega⟩ ⟨0, by omega⟩ =
      ⟨0, by omega⟩ :=
    Equiv.swap_apply_of_ne_of_ne (fin_mk_ne (by omega)) (fin_mk_ne (by omega))
  rw [hin, Equiv.swap_apply_left]

private lemma swapPair_apply_1 {k : ℕ} (r : Fin (k + 1)) :
    swapPair r ⟨1, by omega⟩ = ⟨2 * r.val + 1, by omega⟩ := by
  unfold swapPair
  simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_left]
  exact Equiv.swap_apply_of_ne_of_ne (fin_mk_ne (by omega)) (fin_mk_ne (by omega))

private lemma swapPair_apply_other {k : ℕ} (r : Fin (k + 1)) (x : Fin (2 * (k + 1)))
    (h0 : x.val ≠ 0) (h1 : x.val ≠ 1) (h2 : x.val ≠ 2 * r.val) (h3 : x.val ≠ 2 * r.val + 1) :
    swapPair r x = x := by
  unfold swapPair
  simp only [Equiv.Perm.coe_mul, Function.comp_apply]
  have hn0 : x ≠ ⟨0, by omega⟩ := fun h => h0 (congrArg Fin.val h)
  have hn1 : x ≠ ⟨1, by omega⟩ := fun h => h1 (congrArg Fin.val h)
  have hn2 : x ≠ ⟨2 * r.val, by omega⟩ := fun h => h2 (congrArg Fin.val h)
  have hn3 : x ≠ ⟨2 * r.val + 1, by omega⟩ := fun h => h3 (congrArg Fin.val h)
  rw [Equiv.swap_apply_of_ne_of_ne hn1 hn3, Equiv.swap_apply_of_ne_of_ne hn0 hn2]

private lemma swapPair_inv {k : ℕ} (r : Fin (k + 1)) : (swapPair r)⁻¹ = swapPair r := by
  have hsq : swapPair r * swapPair r = 1 := by
    ext x
    simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.Perm.coe_one, id_eq]
    by_cases h0 : x.val = 0
    · have hx : x = ⟨0, by omega⟩ := Fin.ext h0; rw [hx]
      rw [swapPair_apply_0, swapPair_apply_2r]
    · by_cases h1 : x.val = 1
      · have hx : x = ⟨1, by omega⟩ := Fin.ext h1; rw [hx]
        rw [swapPair_apply_1, swapPair_apply_2r1]
      · by_cases h2 : x.val = 2 * r.val
        · have hx : x = ⟨2 * r.val, by omega⟩ := Fin.ext h2; rw [hx]
          rw [swapPair_apply_2r, swapPair_apply_0]
        · by_cases h3 : x.val = 2 * r.val + 1
          · have hx : x = ⟨2 * r.val + 1, by omega⟩ := Fin.ext h3; rw [hx]
            rw [swapPair_apply_2r1, swapPair_apply_1]
          · rw [swapPair_apply_other r x h0 h1 h2 h3, swapPair_apply_other r x h0 h1 h2 h3]
  exact inv_eq_of_mul_eq_one_right hsq

private noncomputable def liftPerm {k : ℕ} (τ : Equiv.Perm (Fin (2 * k))) : Equiv.Perm (Fin (2 * (k + 1))) :=
  Equiv.Perm.extendDomain τ
    (Equiv.ofInjective (fun i : Fin (2 * k) => (⟨i.val + 2, by omega⟩ : Fin (2 * (k + 1))))
      (fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)))

private lemma sign_liftPerm {k : ℕ} (τ : Equiv.Perm (Fin (2 * k))) :
    Equiv.Perm.sign (liftPerm τ) = Equiv.Perm.sign τ :=
  Equiv.Perm.sign_extendDomain _ _

private lemma liftPerm_apply_lt2 {k : ℕ} (τ : Equiv.Perm (Fin (2 * k)))
    (x : Fin (2 * (k + 1))) (hx : x.val < 2) : liftPerm τ x = x := by
  unfold liftPerm
  apply Equiv.Perm.extendDomain_apply_not_subtype
  rintro ⟨j, hj⟩
  have := congrArg Fin.val hj
  dsimp at this
  omega

private lemma liftPerm_apply_add2 {k : ℕ} (τ : Equiv.Perm (Fin (2 * k))) (i : Fin (2 * k)) :
    liftPerm τ ⟨i.val + 2, by omega⟩ = ⟨(τ i).val + 2, by omega⟩ := by
  unfold liftPerm
  let f : Fin (2 * k) → Fin (2 * (k + 1)) := fun j => ⟨j.val + 2, by omega⟩
  have hf : Function.Injective f := fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp [f] at this; omega)
  exact Equiv.Perm.extendDomain_apply_image τ (Equiv.ofInjective f hf) i

private lemma pfaffian_block {k : ℕ}
    (A : Matrix (Fin (2 * (k + 1))) (Fin (2 * (k + 1))) ℚ)
    (hskew : IsSkew A)
    (h0 : ∀ j : Fin (2 * (k + 1)), 2 ≤ j.val → A ⟨0, by omega⟩ j = 0)
    (_h1 : ∀ j : Fin (2 * (k + 1)), 2 ≤ j.val → A ⟨1, by omega⟩ j = 0) :
    pfaffian A = A ⟨0, by omega⟩ ⟨1, by omega⟩ *
      pfaffian (Matrix.of fun i j : Fin (2 * k) => A ⟨i.val + 2, by omega⟩ ⟨j.val + 2, by omega⟩) := by
  let B : Matrix (Fin (2 * k)) (Fin (2 * k)) ℚ :=
    Matrix.of fun i j => A ⟨i.val + 2, by omega⟩ ⟨j.val + 2, by omega⟩
  let a := A ⟨0, by omega⟩ ⟨1, by omega⟩
  let sw : Equiv.Perm (Fin (2 * (k + 1))) := Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩
  let good : Finset (Equiv.Perm (Fin (2 * (k + 1)))) :=
    Finset.univ.filter fun σ =>
      ∃ r : Fin (k + 1),
        (σ ⟨2 * r.val, by omega⟩ = ⟨0, by omega⟩ ∧ σ ⟨2 * r.val + 1, by omega⟩ = ⟨1, by omega⟩) ∨
        (σ ⟨2 * r.val, by omega⟩ = ⟨1, by omega⟩ ∧ σ ⟨2 * r.val + 1, by omega⟩ = ⟨0, by omega⟩)
  have hsum_good :
      ∑ σ : Equiv.Perm (Fin (2 * (k + 1))),
        (Equiv.Perm.sign σ : ℚ) *
          ∏ r : Fin (k + 1), A (σ ⟨2 * r.val, by omega⟩) (σ ⟨2 * r.val + 1, by omega⟩) =
      ∑ σ ∈ good,
        (Equiv.Perm.sign σ : ℚ) *
          ∏ r : Fin (k + 1), A (σ ⟨2 * r.val, by omega⟩) (σ ⟨2 * r.val + 1, by omega⟩) := by
    rw [Finset.sum_subset (Finset.subset_univ good)]
    intro σ _ hnot
    let i0 := σ⁻¹ ⟨0, by omega⟩
    let r0 : Fin (k + 1) := ⟨i0.val / 2, by omega⟩
    have hσi0 : σ i0 = ⟨0, by omega⟩ := by simp [i0]
    have hzero : A (σ ⟨2 * r0.val, by omega⟩) (σ ⟨2 * r0.val + 1, by omega⟩) = 0 := by
      by_cases hev : i0.val % 2 = 0
      · have hi : (⟨2 * r0.val, by omega⟩ : Fin (2 * (k + 1))) = i0 :=
          Fin.ext (by show 2 * (i0.val / 2) = i0.val; omega)
        have hleft : σ ⟨2 * r0.val, by omega⟩ = ⟨0, by omega⟩ := by rw [hi, hσi0]
        rw [hleft]
        have hne0 : σ ⟨2 * r0.val + 1, by omega⟩ ≠ ⟨0, by omega⟩ := by
          rw [← hleft]; intro heq; exact fin_mk_ne (by omega) (σ.injective heq)
        have hne1 : σ ⟨2 * r0.val + 1, by omega⟩ ≠ ⟨1, by omega⟩ := by
          intro heq; apply hnot; rw [Finset.mem_filter]
          exact ⟨Finset.mem_univ _, r0, Or.inl ⟨hleft, heq⟩⟩
        exact h0 _ (by
          have v0 : (σ ⟨2 * r0.val + 1, by omega⟩).val ≠ 0 := fun h => hne0 (Fin.ext h)
          have v1 : (σ ⟨2 * r0.val + 1, by omega⟩).val ≠ 1 := fun h => hne1 (Fin.ext h)
          omega)
      · have hi : (⟨2 * r0.val + 1, by omega⟩ : Fin (2 * (k + 1))) = i0 :=
          Fin.ext (by show 2 * (i0.val / 2) + 1 = i0.val; omega)
        have hright : σ ⟨2 * r0.val + 1, by omega⟩ = ⟨0, by omega⟩ := by rw [hi, hσi0]
        rw [hright, hskew.1]
        have hne0 : σ ⟨2 * r0.val, by omega⟩ ≠ ⟨0, by omega⟩ := by
          rw [← hright]; intro heq; exact fin_mk_ne (by omega) (σ.injective heq)
        have hne1 : σ ⟨2 * r0.val, by omega⟩ ≠ ⟨1, by omega⟩ := by
          intro heq; apply hnot; rw [Finset.mem_filter]
          exact ⟨Finset.mem_univ _, r0, Or.inr ⟨heq, hright⟩⟩
        rw [h0 _ (by
          have v0 : (σ ⟨2 * r0.val, by omega⟩).val ≠ 0 := fun h => hne0 (Fin.ext h)
          have v1 : (σ ⟨2 * r0.val, by omega⟩).val ≠ 1 := fun h => hne1 (Fin.ext h)
          omega), neg_zero]
    rw [Finset.prod_eq_zero (Finset.mem_univ r0) hzero, mul_zero]
  let build : (Fin (k + 1) × Bool × Equiv.Perm (Fin (2 * k))) → Equiv.Perm (Fin (2 * (k + 1))) :=
    fun p => cond p.2.1 sw 1 * liftPerm p.2.2 * swapPair p.1
  have hbuild_2r : ∀ r0 b τ, build (r0, b, τ) ⟨2 * r0.val, by omega⟩ =
      cond b ⟨1, by omega⟩ ⟨0, by omega⟩ := by
    intro r0 b τ
    simp only [build, Equiv.Perm.coe_mul, Function.comp_apply, swapPair_apply_2r,
      liftPerm_apply_lt2 _ _ (show (⟨0, by omega⟩ : Fin (2 * (k + 1))).val < 2 from by norm_num)]
    cases b <;> simp [sw]
  have hbuild_2r1 : ∀ r0 b τ, build (r0, b, τ) ⟨2 * r0.val + 1, by omega⟩ =
      cond b ⟨0, by omega⟩ ⟨1, by omega⟩ := by
    intro r0 b τ
    simp only [build, Equiv.Perm.coe_mul, Function.comp_apply, swapPair_apply_2r1,
      liftPerm_apply_lt2 _ _ (show (⟨1, by omega⟩ : Fin (2 * (k + 1))).val < 2 from by norm_num)]
    cases b <;> simp [sw]
  have hsw_fix : ∀ b (x : Fin (2 * (k + 1))), 2 ≤ x.val → cond b sw 1 x = x := by
    intro b x hx
    cases b with
    | false => rfl
    | true =>
      show sw x = x
      exact Equiv.swap_apply_of_ne_of_ne (Fin.ne_of_val_ne (by show x.val ≠ 0; omega))
        (Fin.ne_of_val_ne (by show x.val ≠ 1; omega))
  have hbuild_mem : ∀ p, build p ∈ good := by
    rintro ⟨r0, b, τ⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, r0, ?_⟩
    cases b
    · left; exact ⟨hbuild_2r r0 false τ, hbuild_2r1 r0 false τ⟩
    · right; exact ⟨hbuild_2r r0 true τ, hbuild_2r1 r0 true τ⟩
  have hbuild_val : ∀ p : Fin (k + 1) × Bool × Equiv.Perm (Fin (2 * k)),
      (Equiv.Perm.sign (build p) : ℚ) *
        ∏ r : Fin (k + 1), A (build p ⟨2 * r.val, by omega⟩) (build p ⟨2 * r.val + 1, by omega⟩) =
      a * ((Equiv.Perm.sign p.2.2 : ℚ) *
        ∏ r : Fin k, B (p.2.2 ⟨2 * r.val, by omega⟩) (p.2.2 ⟨2 * r.val + 1, by omega⟩)) := by
    rintro ⟨r0, b, τ⟩
    have hsign : (Equiv.Perm.sign (build (r0, b, τ)) : ℚ) =
        (cond b (-1 : ℚ) 1) * (Equiv.Perm.sign τ : ℚ) := by
      simp only [build, map_mul, sign_swapPair, sign_liftPerm, mul_one]
      cases b with
      | false => simp
      | true =>
        simp [cond_true, sw]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r0)]
    have hAt_r0 : A (build (r0, b, τ) ⟨2 * r0.val, by omega⟩)
        (build (r0, b, τ) ⟨2 * r0.val + 1, by omega⟩) = cond b (-a) a := by
      rw [hbuild_2r, hbuild_2r1]
      cases b with
      | false => rfl
      | true => exact hskew.1 ⟨0, by omega⟩ ⟨1, by omega⟩
    have hrest :
        ∏ r ∈ Finset.univ.erase r0,
          A (build (r0, b, τ) ⟨2 * r.val, by omega⟩) (build (r0, b, τ) ⟨2 * r.val + 1, by omega⟩) =
        ∏ r : Fin k, B (τ ⟨2 * r.val, by omega⟩) (τ ⟨2 * r.val + 1, by omega⟩) := by
      let ψ : Fin k → Fin (k + 1) := fun r =>
        if r.val + 1 = r0.val then ⟨0, by omega⟩ else ⟨r.val + 1, by omega⟩
      symm
      apply Finset.prod_bij (fun r _ => ψ r)
      · intro r _
        rw [Finset.mem_erase]
        refine ⟨?_, Finset.mem_univ _⟩
        simp only [ψ]
        split_ifs with h
        · exact fin_mk_ne (by omega)
        · exact fin_mk_ne (by omega)
      · intro r₁ _ r₂ _ heq
        simp only [ψ] at heq
        split_ifs at heq with h1 h2 h2
        · exact Fin.ext (by omega)
        · have := congrArg Fin.val heq; dsimp at this; omega
        · have := congrArg Fin.val heq; dsimp at this; omega
        · have := congrArg Fin.val heq; dsimp at this; exact Fin.ext (by omega)
      · intro r hr
        rw [Finset.mem_erase] at hr
        by_cases hr0 : r.val = 0
        · have hr0pos : 0 < r0.val := by
            by_contra h0; exact hr.1 (Fin.ext (by omega))
          refine ⟨⟨r0.val - 1, by omega⟩, Finset.mem_univ _, ?_⟩
          simp only [ψ]
          split_ifs with h
          · exact Fin.ext (by show (0 : ℕ) = r.val; omega)
          · omega
        · refine ⟨⟨r.val - 1, by omega⟩, Finset.mem_univ _, ?_⟩
          simp only [ψ]
          split_ifs with h
          · exfalso; exact hr.1 (Fin.ext (by show r.val = r0.val; omega))
          · exact Fin.ext (by show (r.val - 1) + 1 = r.val; omega)
      · intro r _
        have hrlt := r.isLt
        have hr0lt := r0.isLt
        have hψlt := (ψ r).isLt
        simp only [build, Equiv.Perm.coe_mul, Function.comp_apply, B, Matrix.of_apply]
        by_cases hr0 : r.val + 1 = r0.val
        · have hψ : (ψ r).val = 0 := by simp [ψ, hr0]
          have h0eq : (⟨2 * (ψ r).val, by omega⟩ : Fin (2 * (k + 1))) = ⟨0, by omega⟩ := Fin.ext (by show 2 * (ψ r).val = 0; omega)
          have h1eq : (⟨2 * (ψ r).val + 1, by omega⟩ : Fin (2 * (k + 1))) = ⟨1, by omega⟩ := Fin.ext (by show 2 * (ψ r).val + 1 = 1; omega)
          rw [h0eq, h1eq, swapPair_apply_0, swapPair_apply_1]
          have h2r : (⟨2 * r0.val, by omega⟩ : Fin (2 * (k + 1))) = ⟨(⟨2 * r.val, by omega⟩ : Fin (2 * k)).val + 2, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          have h2r1 : (⟨2 * r0.val + 1, by omega⟩ : Fin (2 * (k + 1))) = ⟨(⟨2 * r.val + 1, by omega⟩ : Fin (2 * k)).val + 2, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [h2r, h2r1, liftPerm_apply_add2, liftPerm_apply_add2, hsw_fix b _ (by dsimp; omega), hsw_fix b _ (by dsimp; omega)]
        · have hψ : (ψ r).val = r.val + 1 := by simp [ψ, hr0]
          have h2r : (⟨2 * (ψ r).val, by omega⟩ : Fin (2 * (k + 1))) = ⟨(⟨2 * r.val, by omega⟩ : Fin (2 * k)).val + 2, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          have h2r1 : (⟨2 * (ψ r).val + 1, by omega⟩ : Fin (2 * (k + 1))) = ⟨(⟨2 * r.val + 1, by omega⟩ : Fin (2 * k)).val + 2, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [swapPair_apply_other r0 _ (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega),
              swapPair_apply_other r0 _ (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega),
              h2r, h2r1, liftPerm_apply_add2, liftPerm_apply_add2, hsw_fix b _ (by dsimp; omega), hsw_fix b _ (by dsimp; omega)]
    rw [hsign, hAt_r0, hrest]
    cases b <;> simp <;> ring
  have hbuild_inj : Function.Injective build := by
    rintro ⟨r₁, b₁, τ₁⟩ ⟨r₂, b₂, τ₂⟩ heq
    have hr_eq : r₁ = r₂ := by
      by_contra hne
      have h1 := congrArg (fun f => f ⟨2 * r₁.val, by omega⟩) heq
      rw [hbuild_2r] at h1
      have hinj2 := (build (r₂, b₂, τ₂)).injective
      cases b₁ with
      | false =>
        cases b₂ with
        | false =>
          have h2 := hbuild_2r r₂ false τ₂
          exact fin_mk_ne (by intro h; exact hne (Fin.ext (by omega))) (hinj2 (h1.symm.trans h2.symm))
        | true =>
          have h2 := hbuild_2r1 r₂ true τ₂
          exact fin_mk_ne (by omega) (hinj2 (h1.symm.trans h2.symm))
      | true =>
        cases b₂ with
        | false =>
          have h2 := hbuild_2r1 r₂ false τ₂
          exact fin_mk_ne (by omega) (hinj2 (h1.symm.trans h2.symm))
        | true =>
          have h2 := hbuild_2r r₂ true τ₂
          exact fin_mk_ne (by intro h; exact hne (Fin.ext (by omega))) (hinj2 (h1.symm.trans h2.symm))
    subst hr_eq
    have hb_eq : b₁ = b₂ := by
      have h1 := congrArg (fun f => f ⟨2 * r₁.val, by omega⟩) heq
      rw [hbuild_2r, hbuild_2r] at h1
      cases b₁ <;> cases b₂ <;> simp_all
    subst hb_eq
    have hlp_eq : liftPerm τ₁ = liftPerm τ₂ := by
      simp only [build] at heq
      exact mul_left_cancel (mul_right_cancel heq)
    have hτ_eq : τ₁ = τ₂ := by
      ext i
      have hval := congrArg (fun f => (f ⟨i.val + 2, by omega⟩).val) hlp_eq
      rw [liftPerm_apply_add2, liftPerm_apply_add2] at hval
      dsimp at hval
      omega
    subst hτ_eq
    rfl
  have hbuild_surj : ∀ σ ∈ good, ∃ p, build p = σ := by
    intro σ hσ
    rw [Finset.mem_filter] at hσ
    rcases hσ.2 with ⟨r0, ⟨h0', h1'⟩ | ⟨h0', h1'⟩⟩
    · let ρ : Equiv.Perm (Fin (2 * (k + 1))) := σ * swapPair r0
      have hρ0 : ρ ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
        simp only [ρ, Equiv.Perm.coe_mul, Function.comp_apply, swapPair_apply_0, h0']
      have hρ1 : ρ ⟨1, by omega⟩ = ⟨1, by omega⟩ := by
        simp only [ρ, Equiv.Perm.coe_mul, Function.comp_apply, swapPair_apply_1, h1']
      have hge2 : ∀ i : Fin (2 * k), 2 ≤ (ρ ⟨i.val + 2, by omega⟩).val := by
        intro i
        have hne0 : ρ ⟨i.val + 2, by omega⟩ ≠ ⟨0, by omega⟩ := by
          rw [← hρ0]; intro h; exact fin_mk_ne (by omega) (ρ.injective h)
        have hne1 : ρ ⟨i.val + 2, by omega⟩ ≠ ⟨1, by omega⟩ := by
          rw [← hρ1]; intro h; exact fin_mk_ne (by omega) (ρ.injective h)
        have v0 : (ρ ⟨i.val + 2, by omega⟩).val ≠ 0 := fun h => hne0 (Fin.ext h)
        have v1 : (ρ ⟨i.val + 2, by omega⟩).val ≠ 1 := fun h => hne1 (Fin.ext h)
        omega
      let τ_fun : Fin (2 * k) → Fin (2 * k) := fun i =>
        ⟨(ρ ⟨i.val + 2, by omega⟩).val - 2, by have := hge2 i; have := (ρ ⟨i.val + 2, by omega⟩).isLt; omega⟩
      have hτ_inj : Function.Injective τ_fun := by
        intro i j hij
        have h1 := congrArg Fin.val hij
        have hi := hge2 i; have hj := hge2 j
        have heq : ρ ⟨i.val + 2, by omega⟩ = ρ ⟨j.val + 2, by omega⟩ := Fin.ext (by dsimp [τ_fun] at h1; omega)
        have := congrArg Fin.val (ρ.injective heq); dsimp at this
        exact Fin.ext (by omega)
      let τ : Equiv.Perm (Fin (2 * k)) := Equiv.ofBijective τ_fun (Finite.injective_iff_bijective.mp hτ_inj)
      refine ⟨(r0, false, τ), ?_⟩
      have hlp : liftPerm τ = ρ := by
        ext i
        have hilt := i.isLt
        by_cases h : i.val < 2
        · rw [liftPerm_apply_lt2 _ _ h]
          by_cases h0i : i.val = 0
          · have hi : i = ⟨0, by omega⟩ := Fin.ext h0i; rw [hi]; exact congrArg Fin.val hρ0.symm
          · have hi : i = ⟨1, by omega⟩ := Fin.ext (by show i.val = 1; omega); rw [hi]; exact congrArg Fin.val hρ1.symm
        · have hi : i = ⟨(⟨i.val - 2, by omega⟩ : Fin (2 * k)).val + 2, by omega⟩ := Fin.ext (by dsimp; omega)
          conv_lhs => rw [hi]
          rw [liftPerm_apply_add2]
          have hgi := hge2 ⟨i.val - 2, by omega⟩
          have hτv : (τ ⟨i.val - 2, by omega⟩).val = (ρ ⟨i.val - 2 + 2, by omega⟩).val - 2 := rfl
          dsimp only
          rw [hτv]
          have hcast : (⟨i.val - 2 + 2, by omega⟩ : Fin (2 * (k + 1))) = i := Fin.ext (by dsimp; omega)
          rw [hcast] at hgi ⊢
          omega
      simp only [build, cond_false, one_mul, hlp, ρ, mul_assoc]
      have hsp2 : swapPair r0 * swapPair r0 = 1 := by
        conv_lhs => arg 1; rw [← swapPair_inv r0]
        exact inv_mul_cancel _
      rw [hsp2, mul_one]
    · let ρ : Equiv.Perm (Fin (2 * (k + 1))) := sw * σ * swapPair r0
      have hρ0 : ρ ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
        simp only [ρ, Equiv.Perm.coe_mul, Function.comp_apply, swapPair_apply_0, h0', sw,
          Equiv.swap_apply_right]
      have hρ1 : ρ ⟨1, by omega⟩ = ⟨1, by omega⟩ := by
        simp only [ρ, Equiv.Perm.coe_mul, Function.comp_apply, swapPair_apply_1, h1', sw,
          Equiv.swap_apply_left]
      have hge2 : ∀ i : Fin (2 * k), 2 ≤ (ρ ⟨i.val + 2, by omega⟩).val := by
        intro i
        have hne0 : ρ ⟨i.val + 2, by omega⟩ ≠ ⟨0, by omega⟩ := by
          rw [← hρ0]; intro h; exact fin_mk_ne (by omega) (ρ.injective h)
        have hne1 : ρ ⟨i.val + 2, by omega⟩ ≠ ⟨1, by omega⟩ := by
          rw [← hρ1]; intro h; exact fin_mk_ne (by omega) (ρ.injective h)
        have v0 : (ρ ⟨i.val + 2, by omega⟩).val ≠ 0 := fun h => hne0 (Fin.ext h)
        have v1 : (ρ ⟨i.val + 2, by omega⟩).val ≠ 1 := fun h => hne1 (Fin.ext h)
        omega
      let τ_fun : Fin (2 * k) → Fin (2 * k) := fun i =>
        ⟨(ρ ⟨i.val + 2, by omega⟩).val - 2, by have := hge2 i; have := (ρ ⟨i.val + 2, by omega⟩).isLt; omega⟩
      have hτ_inj : Function.Injective τ_fun := by
        intro i j hij
        have h1 := congrArg Fin.val hij
        have hi := hge2 i; have hj := hge2 j
        have heq : ρ ⟨i.val + 2, by omega⟩ = ρ ⟨j.val + 2, by omega⟩ := Fin.ext (by dsimp [τ_fun] at h1; omega)
        have := congrArg Fin.val (ρ.injective heq); dsimp at this
        exact Fin.ext (by omega)
      let τ : Equiv.Perm (Fin (2 * k)) := Equiv.ofBijective τ_fun (Finite.injective_iff_bijective.mp hτ_inj)
      refine ⟨(r0, true, τ), ?_⟩
      have hlp : liftPerm τ = ρ := by
        ext i
        have hilt := i.isLt
        by_cases h : i.val < 2
        · rw [liftPerm_apply_lt2 _ _ h]
          by_cases h0i : i.val = 0
          · have hi : i = ⟨0, by omega⟩ := Fin.ext h0i; rw [hi]; exact congrArg Fin.val hρ0.symm
          · have hi : i = ⟨1, by omega⟩ := Fin.ext (by show i.val = 1; omega); rw [hi]; exact congrArg Fin.val hρ1.symm
        · have hi : i = ⟨(⟨i.val - 2, by omega⟩ : Fin (2 * k)).val + 2, by omega⟩ := Fin.ext (by dsimp; omega)
          conv_lhs => rw [hi]
          rw [liftPerm_apply_add2]
          have hgi := hge2 ⟨i.val - 2, by omega⟩
          have hτv : (τ ⟨i.val - 2, by omega⟩).val = (ρ ⟨i.val - 2 + 2, by omega⟩).val - 2 := rfl
          dsimp only
          rw [hτv]
          have hcast : (⟨i.val - 2 + 2, by omega⟩ : Fin (2 * (k + 1))) = i := Fin.ext (by dsimp; omega)
          rw [hcast] at hgi ⊢
          omega
      simp only [build, cond_true, hlp, ρ]
      have hsw2 : sw * sw = 1 := Equiv.swap_mul_self _ _
      have hsp2 : swapPair r0 * swapPair r0 = 1 := by
        conv_lhs => arg 1; rw [← swapPair_inv r0]
        exact inv_mul_cancel _
      calc sw * (sw * σ * swapPair r0) * swapPair r0
          = (sw * sw) * σ * (swapPair r0 * swapPair r0) := by group
        _ = σ := by rw [hsw2, hsp2, one_mul, mul_one]
  unfold pfaffian
  rw [hsum_good]
  have hbij :
      ∑ σ ∈ good,
        (Equiv.Perm.sign σ : ℚ) *
          ∏ r : Fin (k + 1), A (σ ⟨2 * r.val, by omega⟩) (σ ⟨2 * r.val + 1, by omega⟩) =
      ∑ p : Fin (k + 1) × Bool × Equiv.Perm (Fin (2 * k)),
        a * ((Equiv.Perm.sign p.2.2 : ℚ) *
          ∏ r : Fin k, B (p.2.2 ⟨2 * r.val, by omega⟩) (p.2.2 ⟨2 * r.val + 1, by omega⟩)) := by
    symm
    apply Finset.sum_bij (fun p _ => build p)
    · intro p _; exact hbuild_mem p
    · intro p₁ _ p₂ _ h; exact hbuild_inj h
    · intro σ hσ; rcases hbuild_surj σ hσ with ⟨p, rfl⟩; exact ⟨p, Finset.mem_univ _, rfl⟩
    · intro p _; exact (hbuild_val p).symm
  rw [hbij]
  simp_rw [Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
  rw [← Finset.mul_sum]
  have hfac : ((2 ^ (k + 1) * (k + 1).factorial : ℕ) : ℚ) =
      ((k + 1 : ℕ) : ℚ) * 2 * ((2 ^ k * k.factorial : ℕ) : ℚ) := by
    rw [pow_succ, Nat.factorial_succ]
    push_cast
    ring
  have hne1 : ((k + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  have hne2 : ((2 ^ k * k.factorial : ℕ) : ℚ) ≠ 0 := by
    have : 0 < 2 ^ k * k.factorial := Nat.mul_pos (by positivity) (Nat.factorial_pos k)
    exact_mod_cast ne_of_gt this
  rw [hfac]
  field_simp
  push_cast
  rfl

private lemma det_block_two {k : ℕ}
    (A : Matrix (Fin (2 * (k + 1))) (Fin (2 * (k + 1))) ℚ)
    (hskew : IsSkew A)
    (h0 : ∀ j : Fin (2 * (k + 1)), 2 ≤ j.val → A ⟨0, by omega⟩ j = 0)
    (h1 : ∀ j : Fin (2 * (k + 1)), 2 ≤ j.val → A ⟨1, by omega⟩ j = 0) :
    A.det = (A ⟨0, by omega⟩ ⟨1, by omega⟩) ^ 2 *
      (Matrix.of fun i j : Fin (2 * k) => A ⟨i.val + 2, by omega⟩ ⟨j.val + 2, by omega⟩).det := by
  let e : Fin (2 * (k + 1)) ≃ Fin 2 ⊕ Fin (2 * k) :=
    { toFun := fun i => if h : i.val < 2 then Sum.inl ⟨i.val, h⟩ else Sum.inr ⟨i.val - 2, by omega⟩
      invFun := fun s => match s with
        | Sum.inl i => ⟨i.val, by omega⟩
        | Sum.inr j => ⟨j.val + 2, by omega⟩
      left_inv := by
        intro i; by_cases h : i.val < 2
        · simp [h]
        · simp [h]; ext; dsimp; omega
      right_inv := by
        rintro (i | j)
        · simp [i.isLt]
        · have : ¬ (j.val + 2 < 2) := by omega
          simp [this] }
  have hdet_eq : A.det = (A.submatrix e.symm e.symm).det := by
    rw [Matrix.det_submatrix_equiv_self]
  rw [hdet_eq]
  let A11 : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of fun i j => A ⟨i.val, by omega⟩ ⟨j.val, by omega⟩
  let A22 : Matrix (Fin (2 * k)) (Fin (2 * k)) ℚ :=
    Matrix.of fun i j => A ⟨i.val + 2, by omega⟩ ⟨j.val + 2, by omega⟩
  have hblk : A.submatrix e.symm e.symm = Matrix.fromBlocks A11 0 0 A22 := by
    ext (i | i) (j | j)
    · rfl
    · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, e,
        Equiv.coe_fn_symm_mk]
      fin_cases i
      · exact h0 ⟨j.val + 2, by omega⟩ (by dsimp; omega)
      · exact h1 ⟨j.val + 2, by omega⟩ (by dsimp; omega)
    · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, e,
        Equiv.coe_fn_symm_mk]
      rw [hskew.1]
      fin_cases j
      · rw [h0 ⟨i.val + 2, by omega⟩ (by dsimp; omega), neg_zero]
      · rw [h1 ⟨i.val + 2, by omega⟩ (by dsimp; omega), neg_zero]
    · rfl
  rw [hblk, Matrix.det_fromBlocks_zero₂₁]
  congr 1
  rw [Matrix.det_fin_two]
  simp only [A11, Matrix.of_apply, Fin.val_zero, Fin.val_one]
  rw [hskew.2 ⟨0, by omega⟩, hskew.2 ⟨1, by omega⟩, hskew.1 ⟨0, by omega⟩ ⟨1, by omega⟩]
  ring

private lemma det_eq_pfaffian_sq :
    ∀ k : ℕ, ∀ A : Matrix (Fin (2 * k)) (Fin (2 * k)) ℚ, IsSkew A → A.det = (pfaffian A) ^ 2 := by
  intro k
  induction k with
  | zero =>
    intro A _
    simp [pfaffian]
  | succ k ih =>
    intro A hskew
    by_cases hrow : ∀ j : Fin (2 * (k + 1)), A ⟨0, by omega⟩ j = 0
    · rw [pfaffian_zero_of_row_zero A hskew hrow, zero_pow (by norm_num)]
      exact Matrix.det_eq_zero_of_row_eq_zero ⟨0, by omega⟩ hrow
    · have hex : ∃ j : Fin (2 * (k + 1)), A ⟨0, by omega⟩ j ≠ 0 := by
        by_contra hno
        exact hrow (fun j => by by_contra hne; exact hno ⟨j, hne⟩)
      rcases hex with ⟨j, hj⟩
      have hj0 : j ≠ ⟨0, by omega⟩ := by
        rintro rfl; exact hj (hskew.2 _)
      -- Step 1: swap 1 and j via permutation matrix P1
      let σ : Equiv.Perm (Fin (2 * (k + 1))) := Equiv.swap ⟨1, by omega⟩ j
      let P1 : Matrix (Fin (2 * (k + 1))) (Fin (2 * (k + 1))) ℚ := Matrix.of fun r c => if σ r = c then 1 else 0
      have hP1_mul : ∀ M : Matrix (Fin (2 * (k + 1))) (Fin (2 * (k + 1))) ℚ,
          P1 * M * P1ᵀ = M.submatrix σ σ := by
        intro M
        ext r c
        simp only [Matrix.mul_apply, Matrix.transpose_apply, P1, Matrix.of_apply, Matrix.submatrix_apply]
        simp only [mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
          Finset.mem_univ, ↓reduceIte]
      have hP1_det : P1.det ≠ 0 := by
        have h1 : P1 = (1 : Matrix (Fin (2 * (k + 1))) (Fin (2 * (k + 1))) ℚ).submatrix σ id := by
          ext r c
          simp [P1, Matrix.one_apply]
        rw [h1, Matrix.det_permute, Matrix.det_one]
        simp only [mul_one]
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
      let A1 := P1 * A * P1ᵀ
      have hA1_skew : IsSkew A1 := by
        simp only [A1, hP1_mul]
        exact ⟨fun r c => hskew.1 (σ r) (σ c), fun r => hskew.2 (σ r)⟩
      have ha_ne : A1 ⟨0, by omega⟩ ⟨1, by omega⟩ ≠ 0 := by
        simp only [A1, hP1_mul]
        simp only [Matrix.submatrix_apply, σ]
        rw [Equiv.swap_apply_of_ne_of_ne (fin_mk_ne (by omega)) hj0.symm,
          Equiv.swap_apply_left]
        exact hj
      -- Step 2: eliminate rows/cols ≥ 2 using lower-triangular P2 with 1s on diagonal
      let a := A1 ⟨0, by omega⟩ ⟨1, by omega⟩
      let P2 : Matrix (Fin (2 * (k + 1))) (Fin (2 * (k + 1))) ℚ :=
        Matrix.of fun r c =>
          if r = c then 1
          else if 2 ≤ r.val ∧ c.val = 0 then A1 ⟨1, by omega⟩ r / a
          else if 2 ≤ r.val ∧ c.val = 1 then -A1 ⟨0, by omega⟩ r / a
          else 0
      have hP2T_ut : P2ᵀ.BlockTriangular id := by
        intro r c hrc
        simp only [Matrix.transpose_apply, P2, Matrix.of_apply]
        have hlt : c.val < r.val := hrc
        split_ifs with h1 h2 h3
        · exfalso; exact ne_of_lt hrc h1
        · omega
        · omega
        · rfl
      have hP2_det : P2.det = 1 := by
        rw [← Matrix.det_transpose, Matrix.det_of_isUpperTriangular hP2T_ut]
        apply Finset.prod_eq_one
        intro i _
        simp [P2]
      let A2 := P2 * A1 * P2ᵀ
      have hA2_skew : IsSkew A2 := by
        have htr : A2ᵀ = -A2 := by
          have hA1T : A1ᵀ = -A1 := by ext u v; exact hA1_skew.1 u v
          simp only [A2, Matrix.transpose_mul, Matrix.transpose_transpose, hA1T,
            Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
        refine ⟨fun r c => congrFun (congrFun htr r) c, fun r => ?_⟩
        have h := congrFun (congrFun htr r) r
        simp only [Matrix.transpose_apply, Matrix.neg_apply] at h
        linarith
      have hP2_row0 : ∀ c : Fin (2 * (k + 1)), P2 ⟨0, by omega⟩ c = if c = ⟨0, by omega⟩ then 1 else 0 := by
        intro c; simp only [P2, Matrix.of_apply]
        split_ifs <;> first | rfl | omega
      have hP2_row1 : ∀ c : Fin (2 * (k + 1)), P2 ⟨1, by omega⟩ c = if c = ⟨1, by omega⟩ then 1 else 0 := by
        intro c; simp only [P2, Matrix.of_apply]
        split_ifs <;> first | rfl | omega
      have hP2_row_ge2 : ∀ r c : Fin (2 * (k + 1)), 2 ≤ r.val →
          P2 r c = (if c = r then 1 else 0) +
            (if c = ⟨0, by omega⟩ then A1 ⟨1, by omega⟩ r / a else 0) +
            (if c = ⟨1, by omega⟩ then -A1 ⟨0, by omega⟩ r / a else 0) := by
        intro r c hr
        simp only [P2, Matrix.of_apply]
        by_cases hcr : c = r
        · subst hcr
          have hc0 : c ≠ ⟨0, by omega⟩ := Fin.ne_of_val_ne (by show c.val ≠ 0; omega)
          have hc1 : c ≠ ⟨1, by omega⟩ := Fin.ne_of_val_ne (by show c.val ≠ 1; omega)
          simp only [↓reduceIte, hc0, hc1, add_zero]
        · have hrc : r ≠ c := Ne.symm hcr
          by_cases hc0 : c = ⟨0, by omega⟩
          · subst hc0
            have h01 : (⟨0, by omega⟩ : Fin (2 * (k + 1))) ≠ ⟨1, by omega⟩ := fin_mk_ne (by omega)
            simp only [hcr, hrc, h01, hr, and_self, ↓reduceIte, zero_add, add_zero]
          · have hcv0 : c.val ≠ 0 := fun h => hc0 (Fin.ext h)
            by_cases hc1 : c = ⟨1, by omega⟩
            · subst hc1
              have h10 : (⟨1, by omega⟩ : Fin (2 * (k + 1))) ≠ ⟨0, by omega⟩ := fin_mk_ne (by omega)
              simp only [hcr, hrc, h10, hr, Nat.one_ne_zero, and_false, and_self, ↓reduceIte, zero_add]
            · have hcv1 : c.val ≠ 1 := fun h => hc1 (Fin.ext h)
              simp only [hcr, hrc, hc0, hc1, hcv0, hcv1, and_false, ↓reduceIte, add_zero]
      have hA2_0 : ∀ r : Fin (2 * (k + 1)), 2 ≤ r.val → A2 ⟨0, by omega⟩ r = 0 := by
        intro r hr
        simp only [A2, Matrix.mul_apply, Matrix.transpose_apply]
        have hstep : ∀ x : Fin (2 * (k + 1)),
            (∑ y : Fin (2 * (k + 1)), P2 ⟨0, by omega⟩ y * A1 y x) = A1 ⟨0, by omega⟩ x := by
          intro x
          simp only [hP2_row0, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        simp only [hstep, hP2_row_ge2 r _ hr, mul_add, Finset.sum_add_distrib,
          mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        rw [hA1_skew.2 ⟨0, by omega⟩, zero_mul, add_zero]
        have ha0 : a ≠ 0 := ha_ne
        change A1 ⟨0, by omega⟩ r + a * (-A1 ⟨0, by omega⟩ r / a) = 0
        field_simp [ha0]
        ring
      have hA2_1 : ∀ r : Fin (2 * (k + 1)), 2 ≤ r.val → A2 ⟨1, by omega⟩ r = 0 := by
        intro r hr
        simp only [A2, Matrix.mul_apply, Matrix.transpose_apply]
        have hstep : ∀ x : Fin (2 * (k + 1)),
            (∑ y : Fin (2 * (k + 1)), P2 ⟨1, by omega⟩ y * A1 y x) = A1 ⟨1, by omega⟩ x := by
          intro x
          simp only [hP2_row1, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        simp only [hstep, hP2_row_ge2 r _ hr, mul_add, Finset.sum_add_distrib,
          mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        rw [hA1_skew.2 ⟨1, by omega⟩, zero_mul, add_zero, hA1_skew.1 ⟨0, by omega⟩ ⟨1, by omega⟩]
        have ha0 : a ≠ 0 := ha_ne
        change A1 ⟨1, by omega⟩ r + (-a) * (A1 ⟨1, by omega⟩ r / a) = 0
        field_simp [ha0]
        ring
      let B : Matrix (Fin (2 * k)) (Fin (2 * k)) ℚ :=
        Matrix.of fun u v => A2 ⟨u.val + 2, by omega⟩ ⟨v.val + 2, by omega⟩
      have hB_skew : IsSkew B :=
        ⟨fun u v => hA2_skew.1 ⟨u.val + 2, by omega⟩ ⟨v.val + 2, by omega⟩,
         fun u => hA2_skew.2 ⟨u.val + 2, by omega⟩⟩
      have hA2_det_pf : A2.det = (pfaffian A2) ^ 2 := by
        rw [det_block_two A2 hA2_skew hA2_0 hA2_1, pfaffian_block A2 hA2_skew hA2_0 hA2_1,
          ih B hB_skew]
        ring
      have hdet_rel : A2.det = P1.det ^ 2 * A.det := by
        simp only [A2, A1, Matrix.det_mul, Matrix.det_transpose, hP2_det]
        ring
      have hpf_rel : pfaffian A2 = P1.det * pfaffian A := by
        simp only [A2, A1, pfaffian_congr, hP2_det, one_mul]
      rw [hdet_rel, hpf_rel] at hA2_det_pf
      have hsq_ne : P1.det ^ 2 ≠ 0 := pow_ne_zero 2 hP1_det
      exact mul_left_cancel₀ hsq_ne (by linear_combination hA2_det_pf)

/-! ### Part 5: Standard skew-symmetric matrix `Emat` and `pfaffian Emat = 1` -/

private def Emat (m : ℕ) : Matrix (Fin m) (Fin m) ℤ :=
  Matrix.of fun a b => if a.val < b.val then 1 else if b.val < a.val then -1 else 0

private def EmatQ (m : ℕ) : Matrix (Fin m) (Fin m) ℚ :=
  (Emat m).map (Int.cast : ℤ → ℚ)

private lemma EmatQ_submatrix_strictInc {k m : ℕ} {c : Fin (2 * k) → Fin m} (hc : StrictMono c) :
    (EmatQ m).submatrix c c = EmatQ (2 * k) := by
  ext i j
  simp only [Matrix.submatrix_apply, EmatQ, Matrix.map_apply, Emat, Matrix.of_apply]
  by_cases h1 : i.val < j.val
  · have hc1 : (c i).val < (c j).val := hc (Fin.lt_def.mpr h1)
    simp [h1, hc1]
  · by_cases h2 : j.val < i.val
    · have hc2 : (c j).val < (c i).val := hc (Fin.lt_def.mpr h2)
      have hc1 : ¬ ((c i).val < (c j).val) := by omega
      simp [h1, h2, hc1, hc2]
    · have hij : i = j := Fin.ext (by omega)
      subst hij
      simp

private lemma pfaffian_EmatQ : ∀ k : ℕ, pfaffian (EmatQ (2 * k)) = 1 := by
  intro k
  induction k with
  | zero => simp [pfaffian]
  | succ k ih =>
    -- Congruence with P: row j ↦ row j + row 0 - row 1 for j ≥ 2 (lower-triangular, det = 1)
    let P : Matrix (Fin (2 * (k + 1))) (Fin (2 * (k + 1))) ℚ :=
      Matrix.of fun r c =>
        if r = c then 1
        else if 2 ≤ r.val ∧ c.val = 0 then 1
        else if 2 ≤ r.val ∧ c.val = 1 then -1
        else 0
    have hPT_ut : Pᵀ.BlockTriangular id := by
      intro r c hrc
      simp only [Matrix.transpose_apply, P, Matrix.of_apply]
      have hlt : c.val < r.val := hrc
      split_ifs with h1 h2 h3
      · exfalso; exact ne_of_lt hrc h1
      · omega
      · omega
      · rfl
    have hP_det : P.det = 1 := by
      rw [← Matrix.det_transpose, Matrix.det_of_isUpperTriangular hPT_ut]
      apply Finset.prod_eq_one
      intro i _; simp [P]
    have hP_row0 : ∀ c : Fin (2 * (k + 1)), P ⟨0, by omega⟩ c = if c = ⟨0, by omega⟩ then 1 else 0 := by
      intro c; simp only [P, Matrix.of_apply]
      split_ifs <;> first | rfl | omega
    have hP_row1 : ∀ c : Fin (2 * (k + 1)), P ⟨1, by omega⟩ c = if c = ⟨1, by omega⟩ then 1 else 0 := by
      intro c; simp only [P, Matrix.of_apply]
      split_ifs <;> first | rfl | omega
    have hP_row_ge2 : ∀ r c : Fin (2 * (k + 1)), 2 ≤ r.val →
        P r c = (if c = r then 1 else 0) + (if c = ⟨0, by omega⟩ then 1 else 0) +
          (if c = ⟨1, by omega⟩ then -1 else 0) := by
      intro r c hr
      simp only [P, Matrix.of_apply]
      by_cases hcr : c = r
      · subst hcr
        have hc0 : c ≠ ⟨0, by omega⟩ := Fin.ne_of_val_ne (by show c.val ≠ 0; omega)
        have hc1 : c ≠ ⟨1, by omega⟩ := Fin.ne_of_val_ne (by show c.val ≠ 1; omega)
        simp only [↓reduceIte, hc0, hc1, add_zero]
      · have hrc : r ≠ c := Ne.symm hcr
        by_cases hc0 : c = ⟨0, by omega⟩
        · subst hc0
          have h01 : (⟨0, by omega⟩ : Fin (2 * (k + 1))) ≠ ⟨1, by omega⟩ := fin_mk_ne (by omega)
          simp only [hcr, hrc, h01, hr, and_self, ↓reduceIte, zero_add, add_zero]
        · have hcv0 : c.val ≠ 0 := fun h => hc0 (Fin.ext h)
          by_cases hc1 : c = ⟨1, by omega⟩
          · subst hc1
            have h10 : (⟨1, by omega⟩ : Fin (2 * (k + 1))) ≠ ⟨0, by omega⟩ := fin_mk_ne (by omega)
            simp only [hcr, hrc, h10, hr, Nat.one_ne_zero, and_false, and_self, ↓reduceIte, zero_add]
          · have hcv1 : c.val ≠ 1 := fun h => hc1 (Fin.ext h)
            simp only [hcr, hrc, hc0, hc1, hcv0, hcv1, and_false, ↓reduceIte, add_zero]
    let M := P * EmatQ (2 * (k + 1)) * Pᵀ
    have hPE : ∀ r c : Fin (2 * (k + 1)),
        (P * EmatQ (2 * (k + 1))) r c =
          if r.val = 0 then EmatQ (2 * (k + 1)) ⟨0, by omega⟩ c
          else if r.val = 1 then EmatQ (2 * (k + 1)) ⟨1, by omega⟩ c
          else EmatQ (2 * (k + 1)) r c + EmatQ (2 * (k + 1)) ⟨0, by omega⟩ c -
            EmatQ (2 * (k + 1)) ⟨1, by omega⟩ c := by
      intro r c
      rw [Matrix.mul_apply]
      by_cases hr0 : r.val = 0
      · have hreq : r = ⟨0, by omega⟩ := Fin.ext hr0
        rw [hreq]
        simp only [hP_row0, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      · by_cases hr1 : r.val = 1
        · have hreq : r = ⟨1, by omega⟩ := Fin.ext hr1
          rw [hreq]
          simp only [hP_row1, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          simp only [one_ne_zero, ↓reduceIte]
        · simp only [hr0, hr1, ↓reduceIte]
          simp only [hP_row_ge2 r _ (by omega), add_mul, ite_mul, one_mul, zero_mul, neg_mul,
            Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          ring
    have hM_skew : IsSkew M := by
      have hET : (EmatQ (2 * (k + 1)))ᵀ = -EmatQ (2 * (k + 1)) := by
        ext u v
        simp only [Matrix.transpose_apply, Matrix.neg_apply, EmatQ, Matrix.map_apply, Emat, Matrix.of_apply]
        split_ifs <;> first | omega | norm_num
      have htr : Mᵀ = -M := by
        simp only [M, Matrix.transpose_mul, Matrix.transpose_transpose, hET,
          Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
      refine ⟨fun r c => congrFun (congrFun htr r) c, fun r => ?_⟩
      have h := congrFun (congrFun htr r) r
      simp only [Matrix.transpose_apply, Matrix.neg_apply] at h
      linarith
    have hM01 : M ⟨0, by omega⟩ ⟨1, by omega⟩ = 1 := by
      simp only [M, Matrix.mul_apply, Matrix.transpose_apply, hPE, hP_row1]
      simp only [↓reduceIte, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ]
      simp [EmatQ, Emat]
    have hM0 : ∀ j : Fin (2 * (k + 1)), 2 ≤ j.val → M ⟨0, by omega⟩ j = 0 := by
      intro j hj
      simp only [M, Matrix.mul_apply, Matrix.transpose_apply, hPE, ↓reduceIte]
      simp only [hP_row_ge2 j _ hj, mul_add, mul_ite, mul_one, mul_zero, mul_neg,
        Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      simp only [EmatQ, Matrix.map_apply, Emat, Matrix.of_apply]
      have h0j : (0 : ℕ) < j.val := by omega
      simp [h0j]
    have hM1 : ∀ j : Fin (2 * (k + 1)), 2 ≤ j.val → M ⟨1, by omega⟩ j = 0 := by
      intro j hj
      simp only [M, Matrix.mul_apply, Matrix.transpose_apply, hPE]
      simp only [one_ne_zero, ↓reduceIte]
      simp only [hP_row_ge2 j _ hj, mul_add, mul_ite, mul_one, mul_zero, mul_neg,
        Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      simp only [EmatQ, Matrix.map_apply, Emat, Matrix.of_apply]
      have h1j : (1 : ℕ) < j.val := by omega
      simp [h1j]
    have hM_blk : (Matrix.of fun i j : Fin (2 * k) => M ⟨i.val + 2, by omega⟩ ⟨j.val + 2, by omega⟩) =
        EmatQ (2 * k) := by
      ext i j
      simp only [Matrix.of_apply, M, Matrix.mul_apply, Matrix.transpose_apply, hPE]
      have hi0 : ¬ (i.val + 2 = 0) := by omega
      have hi1 : ¬ (i.val + 2 = 1) := by omega
      simp only [hi0, hi1, ↓reduceIte]
      simp only [hP_row_ge2 ⟨j.val + 2, by omega⟩ _ (by dsimp; omega), mul_add, mul_ite, mul_one, mul_zero,
        mul_neg, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have h0j : EmatQ (2 * (k + 1)) ⟨0, by omega⟩ ⟨j.val + 2, by omega⟩ = 1 := by
        simp [EmatQ, Emat]
      have h1j : EmatQ (2 * (k + 1)) ⟨1, by omega⟩ ⟨j.val + 2, by omega⟩ = 1 := by
        simp only [EmatQ, Matrix.map_apply, Emat, Matrix.of_apply]
        have : 1 < j.val + 2 := by omega
        simp [this]
      have hi0' : EmatQ (2 * (k + 1)) ⟨i.val + 2, by omega⟩ ⟨0, by omega⟩ = -1 := by
        simp [EmatQ, Emat]
      have hi1' : EmatQ (2 * (k + 1)) ⟨i.val + 2, by omega⟩ ⟨1, by omega⟩ = -1 := by
        simp only [EmatQ, Matrix.map_apply, Emat, Matrix.of_apply]
        have h1 : ¬ (i.val + 2 < 1) := by omega
        have h2 : 1 < i.val + 2 := by omega
        simp [h1, h2]
      have h00 : EmatQ (2 * (k + 1)) ⟨0, by omega⟩ ⟨0, by omega⟩ = 0 := by simp [EmatQ, Emat]
      have h01 : EmatQ (2 * (k + 1)) ⟨0, by omega⟩ ⟨1, by omega⟩ = 1 := by simp [EmatQ, Emat]
      have h10 : EmatQ (2 * (k + 1)) ⟨1, by omega⟩ ⟨0, by omega⟩ = -1 := by simp [EmatQ, Emat]
      have h11 : EmatQ (2 * (k + 1)) ⟨1, by omega⟩ ⟨1, by omega⟩ = 0 := by simp [EmatQ, Emat]
      have hij : EmatQ (2 * (k + 1)) ⟨i.val + 2, by omega⟩ ⟨j.val + 2, by omega⟩ = EmatQ (2 * k) i j := by
        simp only [EmatQ, Matrix.map_apply, Emat, Matrix.of_apply]
        by_cases h1 : i.val < j.val
        · have h1' : i.val + 2 < j.val + 2 := by omega
          simp [h1, h1']
        · by_cases h2 : j.val < i.val
          · have h1' : ¬ (i.val + 2 < j.val + 2) := by omega
            have h2' : j.val + 2 < i.val + 2 := by omega
            simp [h1, h2, h1', h2']
          · have h1' : ¬ (i.val + 2 < j.val + 2) := by omega
            have h2' : ¬ (j.val + 2 < i.val + 2) := by omega
            simp [h1, h2, h1', h2']
      rw [h0j, h1j, hi0', hi1', h00, h01, h10, h11, hij]
      ring
    have hpf := pfaffian_congr P (EmatQ (2 * (k + 1)))
    rw [hP_det, one_mul] at hpf
    rw [← hpf]
    change pfaffian M = 1
    rw [pfaffian_block M hM_skew hM0 hM1, hM01, one_mul, hM_blk, ih]

private lemma det_X_Emat_XT {k m : ℕ} (X : Matrix (Fin (2 * k)) (Fin m) ℤ) :
    (X * Emat m * Xᵀ).det = (∑ c ∈ strictInc (2 * k) m, (X.submatrix id c).det) ^ 2 := by
  have hcast : ((X * Emat m * Xᵀ).det : ℚ) =
      (((∑ c ∈ strictInc (2 * k) m, (X.submatrix id c).det) ^ 2 : ℤ) : ℚ) := by
    let XQ : Matrix (Fin (2 * k)) (Fin m) ℚ := X.map (Int.castRingHom ℚ)
    have hmap : (X * Emat m * Xᵀ).map (Int.castRingHom ℚ) = XQ * EmatQ m * XQᵀ := by
      have hE : (Emat m).map (Int.castRingHom ℚ) = EmatQ m := rfl
      rw [Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map, hE]
    have hdetQ : ((X * Emat m * Xᵀ).det : ℚ) = (XQ * EmatQ m * XQᵀ).det :=
      (RingHom.map_det (Int.castRingHom ℚ) (X * Emat m * Xᵀ)).trans (congrArg Matrix.det hmap)
    rw [hdetQ]
    have hskew : IsSkew (XQ * EmatQ m * XQᵀ) := by
      have hET : (EmatQ m)ᵀ = -EmatQ m := by
        ext u v
        simp only [Matrix.transpose_apply, Matrix.neg_apply, EmatQ, Matrix.map_apply, Emat, Matrix.of_apply]
        split_ifs <;> first | omega | norm_num
      have htr : (XQ * EmatQ m * XQᵀ)ᵀ = -(XQ * EmatQ m * XQᵀ) := by
        simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hET,
          Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
      refine ⟨fun r c => congrFun (congrFun htr r) c, fun r => ?_⟩
      have h := congrFun (congrFun htr r) r
      simp only [Matrix.transpose_apply, Matrix.neg_apply] at h
      linarith
    rw [det_eq_pfaffian_sq k _ hskew, pfaffian_mul_transpose]
    push_cast
    congr 1
    apply Finset.sum_congr rfl
    intro c hc
    rw [strictInc, Finset.mem_filter] at hc
    rw [EmatQ_submatrix_strictInc hc.2, pfaffian_EmatQ, mul_one]
    have hsub : XQ.submatrix id c = (X.submatrix id c).map (Int.castRingHom ℚ) := rfl
    rw [hsub]
    rfl
  exact_mod_cast hcast

/-! ### Part 6: Entrywise calculation of `L * R * E * Rᵀ` and proof of Question 1 -/

private def Lmat (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => if i = j then 1 else if i.val = j.val + 1 then -2 else 0

private lemma det_Lmat (n : ℕ) : (Lmat n).det = 1 := by
  have hut : (Lmat n)ᵀ.BlockTriangular id := by
    intro i j hij
    simp only [Matrix.transpose_apply, Lmat, Matrix.of_apply]
    have hne : j ≠ i := ne_of_lt hij
    have hlt : j.val < i.val := hij
    have hns : ¬ (j.val = i.val + 1) := by omega
    simp [hne, hns]
  rw [← Matrix.det_transpose, Matrix.det_of_isUpperTriangular hut]
  apply Finset.prod_eq_one
  intro i _; simp [Lmat]

private lemma L_mul_R_apply {n : ℕ} (i : Fin n) (c : Fin (2 * n - 1)) :
    (Lmat n * R n) i c =
      if _h : i.val = 0 then (if c.val = 0 then 1 else 0)
      else zbinom (i.val : ℤ) ((c.val : ℤ) - (i.val : ℤ)) -
        2 * zbinom ((i.val - 1 : ℕ) : ℤ) ((c.val : ℤ) - ((i.val - 1 : ℕ) : ℤ)) := by
  rw [Matrix.mul_apply]
  by_cases hi0 : i.val = 0
  · simp only [hi0, ↓reduceDIte]
    have hrow : ∀ j : Fin n, Lmat n i j = if j = i then 1 else 0 := by
      intro j
      simp only [Lmat, Matrix.of_apply]
      by_cases hij : j = i
      · subst hij; simp
      · have hne : i ≠ j := Ne.symm hij
        have hns : ¬ (i.val = j.val + 1) := by omega
        simp [hij, hne, hns]
    simp only [hrow, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    simp only [R, Matrix.of_apply, hi0, Nat.cast_zero, sub_zero]
    by_cases hc0 : c.val = 0
    · simp only [hc0, ↓reduceIte, Nat.cast_zero]
      rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, zbinom_of_nat]; simp
    · simp only [hc0, ↓reduceIte]
      exact zbinom_eq_zero_of_gt (by omega) (by omega)
  · simp only [hi0, ↓reduceDIte]
    let ip : Fin n := ⟨i.val - 1, by omega⟩
    have hrow : ∀ j : Fin n, Lmat n i j = (if j = i then 1 else 0) + (if j = ip then -2 else 0) := by
      intro j
      simp only [Lmat, Matrix.of_apply]
      by_cases hji : j = i
      · subst hji
        have hne : j ≠ ip := fun h => by have := congrArg Fin.val h; simp [ip] at this; omega
        simp [hne]
      · by_cases hjip : j = ip
        · subst hjip
          have hne : i ≠ ip := Ne.symm hji
          have hs : i.val = ip.val + 1 := by simp [ip]; omega
          simp [hji, hne, hs]
        · have hne : i ≠ j := Ne.symm hji
          have hns : ¬ (i.val = j.val + 1) := fun h => hjip (Fin.ext (by simp [ip]; omega))
          simp [hji, hjip, hne, hns]
    simp only [hrow, add_mul, ite_mul, one_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    simp only [R, Matrix.of_apply, ip]
    ring

private lemma zbinom_partial_sum {m : ℕ} (i : ℕ) (hi : 1 ≤ i) (b : ℕ) (hb : b < m) :
    ∑ a ∈ Finset.range (b + 1),
      (zbinom (i : ℤ) ((a : ℤ) - (i : ℤ)) - 2 * zbinom ((i - 1 : ℕ) : ℤ) ((a : ℤ) - ((i - 1 : ℕ) : ℤ))) =
    -(2 * zbinom ((i - 1 : ℕ) : ℤ) ((b : ℤ) - (i : ℤ) + 1) +
      zbinom ((i - 1 : ℕ) : ℤ) ((b : ℤ) - (i : ℤ))) := by
  induction b with
  | zero =>
    rw [Finset.sum_range_one]
    simp only [Nat.cast_zero, zero_sub]
    have h1 : zbinom (i : ℤ) (-(i : ℤ)) = 0 := zbinom_eq_zero_of_lt (by omega)
    have h2 : zbinom ((i - 1 : ℕ) : ℤ) (-(i : ℤ)) = 0 := zbinom_eq_zero_of_lt (by omega)
    have h3 : (-(i : ℤ) + 1) = -((i - 1 : ℕ) : ℤ) := by omega
    rw [h1, h2, h3]
    ring
  | succ b ih =>
    rw [Finset.sum_range_succ, ih (by omega)]
    have hi_eq : (i : ℤ) = (((i - 1) + 1 : ℕ) : ℤ) := by omega
    have hsub1 : ((b + 1 : ℕ) : ℤ) - (i : ℤ) = ((b : ℤ) - (i : ℤ)) + 1 := by push_cast; ring
    have hsub2 : ((b + 1 : ℕ) : ℤ) - ((i - 1 : ℕ) : ℤ) = ((b : ℤ) - (i : ℤ) + 1) + 1 := by omega
    rw [hsub1, hsub2]
    have hterm : zbinom (i : ℤ) ((b : ℤ) - (i : ℤ) + 1) =
        zbinom ((i - 1 : ℕ) : ℤ) ((b : ℤ) - (i : ℤ)) +
        zbinom ((i - 1 : ℕ) : ℤ) ((b : ℤ) - (i : ℤ) + 1) := by
      conv_lhs => arg 1; rw [hi_eq]
      rw [zbinom_succ]
    rw [hterm]
    ring

private lemma L_mul_R_mul_E_apply {n : ℕ} (hn : 1 ≤ n) (i : Fin n) (b : Fin (2 * n - 1)) :
    (Lmat n * R n * Emat (2 * n - 1)) i b =
      if i.val = 0 then (if b.val = 0 then 0 else 1)
      else -(2 * zbinom (i.val : ℤ) ((b.val : ℤ) - (i.val : ℤ) + 1) +
        zbinom (i.val : ℤ) ((b.val : ℤ) - (i.val : ℤ))) := by
  rw [Matrix.mul_apply]
  by_cases hi0 : i.val = 0
  · simp only [hi0, ↓reduceIte]
    have hrow : ∀ a : Fin (2 * n - 1), (Lmat n * R n) i a = if a = ⟨0, by omega⟩ then 1 else 0 := by
      intro a
      rw [L_mul_R_apply]
      simp only [hi0, ↓reduceDIte]
      by_cases ha : a = ⟨0, by omega⟩
      · subst ha; simp
      · have hav : a.val ≠ 0 := fun h => ha (Fin.ext h)
        simp [ha, hav]
    simp only [hrow, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    simp only [Emat, Matrix.of_apply]
    by_cases hb0 : b.val = 0
    · simp [hb0]
    · have hbpos : 0 < b.val := by omega
      simp [hb0, hbpos]
  · simp only [hi0, ↓reduceIte]
    -- Row sum of (L * R) i is 2^i - 2 * 2^{i-1} = 0!
    have hrowsum : ∑ a : Fin (2 * n - 1), (Lmat n * R n) i a = 0 := by
      simp_rw [L_mul_R_apply, dif_neg hi0, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [zbinom_row_sum i.val (by omega), zbinom_row_sum (i.val - 1) (by omega)]
      have hpow : (2 : ℤ) ^ i.val = 2 * (2 : ℤ) ^ (i.val - 1) := by
        have : i.val = (i.val - 1) + 1 := by omega
        conv_lhs => rw [this, pow_succ']
      linarith
    -- Since sum u_a = 0, sum_{a<b} u_a - sum_{a>b} u_a = (sum_{a≤b} u_a) + (sum_{a<b} u_a)
    have hrewrite :
        ∑ a : Fin (2 * n - 1), (Lmat n * R n) i a * Emat (2 * n - 1) a b =
        (∑ a : Fin (2 * n - 1), if a.val ≤ b.val then (Lmat n * R n) i a else 0) +
        (∑ a : Fin (2 * n - 1), if a.val < b.val then (Lmat n * R n) i a else 0) := by
      have hadd :
          (∑ a : Fin (2 * n - 1), (Lmat n * R n) i a * Emat (2 * n - 1) a b) +
          (∑ a : Fin (2 * n - 1), (Lmat n * R n) i a) =
          (∑ a : Fin (2 * n - 1), if a.val ≤ b.val then (Lmat n * R n) i a else 0) +
          (∑ a : Fin (2 * n - 1), if a.val < b.val then (Lmat n * R n) i a else 0) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro a _
        simp only [Emat, Matrix.of_apply]
        by_cases hlt : a.val < b.val
        · have hle : a.val ≤ b.val := le_of_lt hlt
          simp [hlt, hle]
        · by_cases hgt : b.val < a.val
          · have hle : ¬ (a.val ≤ b.val) := by omega
            simp [hlt, hgt, hle]
          · have heq : a.val = b.val := by omega
            simp [heq]
      linarith
    rw [hrewrite]
    -- Convert Fin sums to range sums and apply zbinom_partial_sum!
    have hsum_le :
        (∑ a : Fin (2 * n - 1), if a.val ≤ b.val then (Lmat n * R n) i a else 0) =
        -(2 * zbinom ((i.val - 1 : ℕ) : ℤ) ((b.val : ℤ) - (i.val : ℤ) + 1) +
          zbinom ((i.val - 1 : ℕ) : ℤ) ((b.val : ℤ) - (i.val : ℤ))) := by
      rw [← zbinom_partial_sum (m := 2 * n - 1) i.val (by omega) b.val b.isLt]
      rw [← Finset.sum_filter]
      symm
      apply Finset.sum_bij (fun k hk => ⟨k, by have := Finset.mem_range.mp hk; have := b.isLt; omega⟩)
      · intro k hk; rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, by have := Finset.mem_range.mp hk; dsimp; omega⟩
      · intro k₁ _ k₂ _ heq; exact congrArg Fin.val heq
      · intro a ha; rw [Finset.mem_filter] at ha
        exact ⟨a.val, Finset.mem_range.mpr (by omega), Fin.ext rfl⟩
      · intro k _
        rw [L_mul_R_apply, dif_neg hi0]
    have hsum_lt :
        (∑ a : Fin (2 * n - 1), if a.val < b.val then (Lmat n * R n) i a else 0) =
        -(2 * zbinom ((i.val - 1 : ℕ) : ℤ) ((b.val : ℤ) - (i.val : ℤ)) +
          zbinom ((i.val - 1 : ℕ) : ℤ) ((b.val : ℤ) - (i.val : ℤ) - 1)) := by
      by_cases hb0 : b.val = 0
      · simp only [hb0, Nat.not_lt_zero, ↓reduceIte, Finset.sum_const_zero, Nat.cast_zero, zero_sub]
        rw [zbinom_eq_zero_of_lt (by omega), zbinom_eq_zero_of_lt (by omega)]
        ring
      · have h1 := zbinom_partial_sum (m := 2 * n - 1) i.val (by omega) (b.val - 1) (by omega)
        have hsub1 : ((b.val - 1 : ℕ) : ℤ) - (i.val : ℤ) + 1 = (b.val : ℤ) - (i.val : ℤ) := by omega
        have hsub2 : ((b.val - 1 : ℕ) : ℤ) - (i.val : ℤ) = (b.val : ℤ) - (i.val : ℤ) - 1 := by omega
        rw [hsub1, hsub2] at h1
        rw [← h1, ← Finset.sum_filter]
        symm
        apply Finset.sum_bij (fun k hk => ⟨k, by have := Finset.mem_range.mp hk; have := b.isLt; omega⟩)
        · intro k hk; rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, by have := Finset.mem_range.mp hk; dsimp; omega⟩
        · intro k₁ _ k₂ _ heq; exact congrArg Fin.val heq
        · intro a ha; rw [Finset.mem_filter] at ha
          exact ⟨a.val, Finset.mem_range.mpr (by omega), Fin.ext rfl⟩
        · intro k _
          rw [L_mul_R_apply, dif_neg hi0]
    rw [hsum_le, hsum_lt]
    have hi_eq : (i.val : ℤ) = (((i.val - 1) + 1 : ℕ) : ℤ) := by omega
    have h1 : zbinom (i.val : ℤ) ((b.val : ℤ) - (i.val : ℤ) + 1) =
        zbinom ((i.val - 1 : ℕ) : ℤ) ((b.val : ℤ) - (i.val : ℤ)) +
        zbinom ((i.val - 1 : ℕ) : ℤ) ((b.val : ℤ) - (i.val : ℤ) + 1) := by
      conv_lhs => arg 1; rw [hi_eq]
      rw [zbinom_succ]
    have h2 : zbinom (i.val : ℤ) ((b.val : ℤ) - (i.val : ℤ)) =
        zbinom ((i.val - 1 : ℕ) : ℤ) ((b.val : ℤ) - (i.val : ℤ) - 1) +
        zbinom ((i.val - 1 : ℕ) : ℤ) ((b.val : ℤ) - (i.val : ℤ)) := by
      have hrew : (b.val : ℤ) - (i.val : ℤ) = ((b.val : ℤ) - (i.val : ℤ) - 1) + 1 := by ring
      conv_lhs => arg 1; rw [hi_eq]
      conv_lhs => arg 2; rw [hrew]
      rw [zbinom_succ, ← hrew]
    rw [h1, h2]
    ring

private def Ymat (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  -(Lmat n * R n * Emat (2 * n - 1) * (R n)ᵀ)ᵀ

private lemma Ymat_apply {n : ℕ} (hn : 1 ≤ n) (i j : Fin n) :
    Ymat n i j =
      if j.val = 0 then (if i.val = 0 then 0 else -((2 : ℤ) ^ i.val))
      else if i.val = 0 then (if j.val = 1 then 2 else 0)
      else matQ1 n i j := by
  rw [Ymat, Matrix.neg_apply, Matrix.transpose_apply, Matrix.mul_apply]
  simp only [Matrix.transpose_apply]
  simp_rw [L_mul_R_mul_E_apply hn j]
  by_cases hj0 : j.val = 0
  · simp only [hj0, ↓reduceIte]
    by_cases hi0 : i.val = 0
    · simp only [hi0, ↓reduceIte]
      have hzero : ∀ b : Fin (2 * n - 1),
          (if b.val = 0 then (0 : ℤ) else 1) * R n i b = 0 := by
        intro b
        by_cases hb0 : b.val = 0
        · simp [hb0]
        · simp only [hb0, ↓reduceIte, one_mul, R, Matrix.of_apply, hi0, Nat.cast_zero, sub_zero]
          exact zbinom_eq_zero_of_gt (by omega) (by omega)
      simp [hzero]
    · simp only [hi0, ↓reduceIte]
      have hterm : ∀ b : Fin (2 * n - 1),
          (if b.val = 0 then (0 : ℤ) else 1) * R n i b = R n i b := by
        intro b
        by_cases hb0 : b.val = 0
        · simp only [hb0, ↓reduceIte, zero_mul, R, Matrix.of_apply, Nat.cast_zero, zero_sub]
          rw [zbinom_eq_zero_of_lt (by omega)]
        · simp [hb0]
      simp_rw [hterm]
      simp only [R, Matrix.of_apply]
      rw [zbinom_row_sum i.val (by omega)]
  · simp only [hj0, ↓reduceIte]
    have hneg :
        -(∑ b : Fin (2 * n - 1),
          -(2 * zbinom (j.val : ℤ) ((b.val : ℤ) - (j.val : ℤ) + 1) +
            zbinom (j.val : ℤ) ((b.val : ℤ) - (j.val : ℤ))) * R n i b) =
        2 * (∑ b : Fin (2 * n - 1),
          zbinom (i.val : ℤ) ((b.val : ℤ) - (i.val : ℤ)) *
            zbinom (j.val : ℤ) ((b.val : ℤ) - (j.val : ℤ) + 1)) +
        (∑ b : Fin (2 * n - 1),
          zbinom (i.val : ℤ) ((b.val : ℤ) - (i.val : ℤ)) *
            zbinom (j.val : ℤ) ((b.val : ℤ) - (j.val : ℤ))) := by
      simp only [neg_mul, Finset.sum_neg_distrib, neg_neg, add_mul, Finset.sum_add_distrib,
        mul_assoc, ← Finset.mul_sum, R, Matrix.of_apply]
      congr 1
      · congr 1; apply Finset.sum_congr rfl; intro b _; ring
      · apply Finset.sum_congr rfl; intro b _; ring
    rw [hneg]
    -- Evaluate both sums by Vandermonde!
    have hsum1 :
        ∑ b : Fin (2 * n - 1),
          zbinom (i.val : ℤ) ((b.val : ℤ) - (i.val : ℤ)) *
            zbinom (j.val : ℤ) ((b.val : ℤ) - (j.val : ℤ) + 1) =
        zbinom ((i.val + j.val : ℕ) : ℤ) (2 * (j.val : ℤ) - (i.val : ℤ) - 1) := by
      have hsym : ∀ b : Fin (2 * n - 1),
          zbinom (i.val : ℤ) ((b.val : ℤ) - (i.val : ℤ)) *
            zbinom (j.val : ℤ) ((b.val : ℤ) - (j.val : ℤ) + 1) =
          zbinom (i.val : ℤ) ((b.val : ℤ) - (i.val : ℤ)) *
            zbinom (j.val : ℤ) ((2 * (j.val : ℤ) - (i.val : ℤ) - 1) - ((b.val : ℤ) - (i.val : ℤ))) := by
        intro b; congr 1; rw [zbinom_symm]; congr 1; ring
      simp_rw [hsym]
      rw [zbinom_fin_sum i.val (by omega)]
      have hcl :
          ∑ k ∈ Finset.range (i.val + 1),
            zbinom (i.val : ℤ) (k : ℤ) *
              zbinom (j.val : ℤ)
                (2 * (j.val : ℤ) - (i.val : ℤ) - 1 - (((min (i.val + k) (2 * n - 2) : ℕ) : ℤ) - (i.val : ℤ))) =
          ∑ k ∈ Finset.range (i.val + 1),
            zbinom (i.val : ℤ) (k : ℤ) *
              zbinom (j.val : ℤ) ((2 * (j.val : ℤ) - (i.val : ℤ) - 1) - (k : ℤ)) := by
        apply Finset.sum_congr rfl
        intro k hk
        have hk' := Finset.mem_range.mp hk
        have hmin : min (i.val + k) (2 * n - 2) = i.val + k := by omega
        rw [hmin]; congr 2; push_cast; ring
      rw [hcl, zbinom_vandermonde]
    have hsum2 :
        ∑ b : Fin (2 * n - 1),
          zbinom (i.val : ℤ) ((b.val : ℤ) - (i.val : ℤ)) *
            zbinom (j.val : ℤ) ((b.val : ℤ) - (j.val : ℤ)) =
        zbinom ((i.val + j.val : ℕ) : ℤ) (2 * (j.val : ℤ) - (i.val : ℤ)) := by
      have h := congrFun (congrFun (R_mul_transpose n) i) j
      simp only [Matrix.mul_apply, Matrix.transpose_apply, R, matQ2, Matrix.of_apply] at h
      simpa [Nat.cast_add] using h
    rw [hsum1, hsum2]
    have hcomb :
        2 * zbinom ((i.val + j.val : ℕ) : ℤ) (2 * (j.val : ℤ) - (i.val : ℤ) - 1) +
        zbinom ((i.val + j.val : ℕ) : ℤ) (2 * (j.val : ℤ) - (i.val : ℤ)) =
        matQ1 n i j := by
      simp only [matQ1, Matrix.of_apply]
      have hsucc := zbinom_succ (i.val + j.val) (2 * (j.val : ℤ) - (i.val : ℤ) - 1)
      have h1 : ((i.val + j.val + 1 : ℕ) : ℤ) = (i.val : ℤ) + (j.val : ℤ) + 1 := by push_cast; ring
      have h2 : (2 * (j.val : ℤ) - (i.val : ℤ) - 1) + 1 = 2 * (j.val : ℤ) - (i.val : ℤ) := by ring
      have h3 : ((i.val + j.val : ℕ) : ℤ) = (i.val : ℤ) + (j.val : ℤ) := by push_cast; ring
      rw [h1, h2] at hsucc
      rw [hsucc, h3]
      ring
    rw [hcomb]
    by_cases hi0 : i.val = 0
    · simp only [hi0, ↓reduceIte, matQ1, Matrix.of_apply, Nat.cast_zero, zero_add, sub_zero]
      by_cases hj1 : j.val = 1
      · simp only [hj1, ↓reduceIte, Nat.cast_one]
        decide
      · simp only [hj1, ↓reduceIte]
        rw [zbinom_eq_zero_of_gt (by omega) (by omega),
            zbinom_eq_zero_of_gt (by omega) (by omega), add_zero]
    · simp [hi0]

private def Rpad (n : ℕ) : Matrix (Fin (n + 1)) (Fin (2 * n)) ℤ :=
  Matrix.of fun i c =>
    if hi : i.val < n then
      if hc : c.val < 2 * n - 1 then R n ⟨i.val, hi⟩ ⟨c.val, hc⟩ else 0
    else
      if c.val = 2 * n - 1 then 1 else 0

private def Lpad (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ :=
  Matrix.of fun i j =>
    if hi : i.val < n then
      if hj : j.val < n then Lmat n ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
    else
      if i = j then 1 else 0

private lemma det_Lpad (n : ℕ) : (Lpad n).det = 1 := by
  have hut : (Lpad n)ᵀ.BlockTriangular id := by
    intro i j hij
    simp only [Matrix.transpose_apply, Lpad, Matrix.of_apply]
    have hne : j ≠ i := ne_of_lt hij
    have hlt : j.val < i.val := hij
    by_cases hj : j.val < n
    · simp only [hj, ↓reduceDIte]
      by_cases hi : i.val < n
      · simp only [hi, ↓reduceDIte, Lmat, Matrix.of_apply]
        have hne' : (⟨j.val, hj⟩ : Fin n) ≠ ⟨i.val, hi⟩ := fun h => hne (Fin.ext (congrArg (Fin.val (n := n)) h))
        have hns : ¬ (j.val = i.val + 1) := by omega
        simp [hne', hns]
      · simp [hi]
    · omega
  rw [← Matrix.det_transpose, Matrix.det_of_isUpperTriangular hut]
  apply Finset.prod_eq_one
  intro i _
  simp only [Matrix.transpose_apply, Lpad, Matrix.of_apply]
  by_cases hi : i.val < n
  · simp [hi, Lmat]
  · simp [hi]

private def Ypad (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ :=
  -(Lpad n * Rpad n * Emat (2 * n) * (Rpad n)ᵀ)ᵀ

private lemma Ypad_apply {n : ℕ} (hn : 1 ≤ n) (i j : Fin (n + 1)) :
    Ypad n i j =
      if hi : i.val < n then
        if hj : j.val < n then Ymat n ⟨i.val, hi⟩ ⟨j.val, hj⟩
        else (2 : ℤ) ^ i.val
      else
        if j.val = 0 then -1 else 0 := by
  -- Compute (Lpad n * Rpad n) r c first
  have hLR : ∀ r : Fin (n + 1), ∀ c : Fin (2 * n),
      (Lpad n * Rpad n) r c =
        if hr : r.val < n then
          if hc : c.val < 2 * n - 1 then (Lmat n * R n) ⟨r.val, hr⟩ ⟨c.val, hc⟩ else 0
        else
          if c.val = 2 * n - 1 then 1 else 0 := by
    intro r c
    rw [Matrix.mul_apply]
    by_cases hr : r.val < n
    · simp only [hr, ↓reduceDIte]
      rw [Fin.sum_univ_castSucc]
      have hlast : Lpad n r (Fin.last n) * Rpad n (Fin.last n) c = 0 := by
        simp only [Lpad, Matrix.of_apply, hr, ↓reduceDIte, Fin.val_last, lt_self_iff_false, zero_mul]
      rw [hlast, add_zero]
      by_cases hc : c.val < 2 * n - 1
      · simp only [hc, ↓reduceDIte, Matrix.mul_apply]
        apply Finset.sum_congr rfl
        intro k _
        simp only [Lpad, Rpad, Matrix.of_apply, hr, k.isLt, hc, ↓reduceDIte, Fin.val_castSucc]
      · simp only [hc, ↓reduceDIte]
        apply Finset.sum_eq_zero
        intro k _
        simp only [Rpad, Matrix.of_apply, k.isLt, hc, ↓reduceDIte, Fin.val_castSucc, mul_zero]
    · simp only [hr, ↓reduceDIte]
      have hrn : r = Fin.last n := Fin.ext (by simp; omega)
      subst hrn
      have hrow : ∀ k : Fin (n + 1), Lpad n (Fin.last n) k = if k = Fin.last n then 1 else 0 := by
        intro k
        simp only [Lpad, Matrix.of_apply, Fin.val_last, lt_self_iff_false, ↓reduceDIte]
        by_cases hk : k = Fin.last n
        · subst hk; simp
        · have hk' : Fin.last n ≠ k := Ne.symm hk; simp [hk, hk']
      simp only [hrow, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      simp only [Rpad, Matrix.of_apply, Fin.val_last, lt_self_iff_false, ↓reduceDIte]
  have hsplit : ∀ f : Fin (2 * n) → ℤ,
      ∑ x : Fin (2 * n), f x =
        (∑ x : Fin (2 * n - 1), f ⟨x.val, by omega⟩) + f ⟨2 * n - 1, by omega⟩ := by
    intro f
    have heq : 2 * n = (2 * n - 1) + 1 := by omega
    let e : Fin ((2 * n - 1) + 1) ≃ Fin (2 * n) := finCongr heq.symm
    rw [← Equiv.sum_comp e, Fin.sum_univ_castSucc]
    rfl
  rw [Ypad, Matrix.neg_apply, Matrix.transpose_apply, Matrix.mul_apply]
  simp only [Matrix.transpose_apply]
  by_cases hi : i.val < n
  · simp only [hi, ↓reduceDIte]
    by_cases hj : j.val < n
    · simp only [hj, ↓reduceDIte]
      -- Both i < n and j < n: equals Ymat n i j
      rw [Ymat, Matrix.neg_apply, Matrix.transpose_apply, Matrix.mul_apply]
      simp only [Matrix.transpose_apply]
      congr 1
      rw [hsplit]
      have hlast_c :
          (Lpad n * Rpad n * Emat (2 * n)) j ⟨2 * n - 1, by omega⟩ *
            Rpad n i ⟨2 * n - 1, by omega⟩ = 0 := by
        simp only [Rpad, Matrix.of_apply, hi, ↓reduceDIte, lt_self_iff_false, mul_zero]
      rw [hlast_c, add_zero]
      apply Finset.sum_congr rfl
      intro b _
      have hR : Rpad n i ⟨b.val, by omega⟩ = R n ⟨i.val, hi⟩ b := by
        simp only [Rpad, Matrix.of_apply, hi, ↓reduceDIte, b.isLt]
      rw [hR]
      congr 1
      rw [Matrix.mul_apply, Matrix.mul_apply, hsplit]
      have hlast_x : (Lpad n * Rpad n) j ⟨2 * n - 1, by omega⟩ *
          Emat (2 * n) ⟨2 * n - 1, by omega⟩ ⟨b.val, by omega⟩ = 0 := by
        rw [hLR]; simp only [hj, ↓reduceDIte, lt_self_iff_false, zero_mul]
      rw [hlast_x, add_zero]
      apply Finset.sum_congr rfl
      intro a _
      rw [hLR]
      simp only [hj, ↓reduceDIte, a.isLt, Emat, Matrix.of_apply]
    · simp only [hj, ↓reduceDIte]
      -- i < n, j = n: equals 2^i
      have hjn : j = Fin.last n := Fin.ext (by simp; omega)
      rw [hjn]
      have hrowE : ∀ b : Fin (2 * n),
          (Lpad n * Rpad n * Emat (2 * n)) (Fin.last n) b =
          if b.val < 2 * n - 1 then -1 else 0 := by
        intro b
        rw [Matrix.mul_apply]
        have h1 : ∀ x : Fin (2 * n), (Lpad n * Rpad n) (Fin.last n) x =
            if x = ⟨2 * n - 1, by omega⟩ then 1 else 0 := by
          intro x
          rw [hLR]
          simp only [Fin.val_last, lt_self_iff_false, ↓reduceDIte]
          by_cases hx : x = ⟨2 * n - 1, by omega⟩
          · rw [hx]; simp
          · have hxv : x.val ≠ 2 * n - 1 := fun h => hx (Fin.ext h)
            simp [hx, hxv]
        simp only [h1, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        simp only [Emat, Matrix.of_apply]
        split_ifs <;> first | rfl | omega
      simp_rw [hrowE]
      rw [hsplit]
      simp only [lt_self_iff_false, ↓reduceIte, zero_mul, add_zero]
      have hcast : ∀ b : Fin (2 * n - 1),
          (if (⟨b.val, by omega⟩ : Fin (2 * n)).val < 2 * n - 1 then (-1 : ℤ) else 0) * Rpad n i ⟨b.val, by omega⟩ =
          -R n ⟨i.val, hi⟩ b := by
        intro b
        simp only [b.isLt, ↓reduceIte, neg_mul, one_mul, Rpad, Matrix.of_apply, hi, ↓reduceDIte]
      simp_rw [hcast, Finset.sum_neg_distrib, neg_neg, R, Matrix.of_apply]
      exact zbinom_row_sum i.val (by omega)
  · simp only [hi, ↓reduceDIte]
    -- i = n: equals -1 if j = 0 else 0
    have hin : i = Fin.last n := Fin.ext (by simp; omega)
    rw [hin]
    have hRcol : ∀ b : Fin (2 * n), Rpad n (Fin.last n) b = if b = ⟨2 * n - 1, by omega⟩ then 1 else 0 := by
      intro b
      simp only [Rpad, Matrix.of_apply, Fin.val_last, lt_self_iff_false, ↓reduceDIte]
      by_cases hb : b = ⟨2 * n - 1, by omega⟩
      · rw [hb]; simp
      · have hbv : b.val ≠ 2 * n - 1 := fun h => hb (Fin.ext h)
        simp [hb, hbv]
    simp only [hRcol, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [Matrix.mul_apply]
    by_cases hj : j.val < n
    · rw [hsplit]
      have hlast : (Lpad n * Rpad n) j ⟨2 * n - 1, by omega⟩ *
          Emat (2 * n) ⟨2 * n - 1, by omega⟩ ⟨2 * n - 1, by omega⟩ = 0 := by
        simp [Emat]
      rw [hlast, add_zero]
      have hterm : ∀ x : Fin (2 * n - 1),
          (Lpad n * Rpad n) j ⟨x.val, by omega⟩ * Emat (2 * n) ⟨x.val, by omega⟩ ⟨2 * n - 1, by omega⟩ =
          (Lmat n * R n) ⟨j.val, hj⟩ x := by
        intro x
        rw [hLR]
        simp only [hj, ↓reduceDIte, x.isLt, Emat, Matrix.of_apply, ↓reduceIte, mul_one]
      simp_rw [hterm]
      by_cases hj0 : j.val = 0
      · simp only [hj0, ↓reduceIte]
        have hsum : ∑ x : Fin (2 * n - 1), (Lmat n * R n) ⟨0, by omega⟩ x = 1 := by
          have hrow : ∀ x : Fin (2 * n - 1),
              (Lmat n * R n) ⟨0, by omega⟩ x = if x = ⟨0, by omega⟩ then 1 else 0 := by
            intro x
            rw [L_mul_R_apply]
            simp only [↓reduceDIte]
            by_cases hx : x = ⟨0, by omega⟩
            · rw [hx]; simp
            · have hxv : x.val ≠ 0 := fun h => hx (Fin.ext h); simp [hx, hxv]
          simp only [hrow, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        rw [hsum]
      · simp only [hj0, ↓reduceIte]
        have hrowsum : ∑ x : Fin (2 * n - 1), (Lmat n * R n) ⟨j.val, hj⟩ x = 0 := by
          simp_rw [L_mul_R_apply, dif_neg hj0, Finset.sum_sub_distrib, ← Finset.mul_sum]
          rw [zbinom_row_sum j.val (by omega), zbinom_row_sum (j.val - 1) (by omega)]
          have hpow : (2 : ℤ) ^ j.val = 2 * (2 : ℤ) ^ (j.val - 1) := by
            have : j.val = (j.val - 1) + 1 := by omega
            conv_lhs => rw [this, pow_succ']
          linarith
        rw [hrowsum, neg_zero]
    · have hjn : j = Fin.last n := Fin.ext (by simp; omega)
      rw [hjn]
      have hj0 : ¬ ((Fin.last n).val = 0) := by simp; omega
      simp only [hj0, ↓reduceIte]
      have hzero : ∀ x : Fin (2 * n),
          (Lpad n * Rpad n) (Fin.last n) x * Emat (2 * n) x ⟨2 * n - 1, by omega⟩ = 0 := by
        intro x
        rw [hLR]
        simp only [Fin.val_last, lt_self_iff_false, ↓reduceDIte]
        by_cases hx : x.val = 2 * n - 1
        · have hxeq : x = ⟨2 * n - 1, by omega⟩ := Fin.ext hx
          rw [hxeq]; simp [Emat]
        · simp [hx]
      simp [hzero]

private lemma det_Ypad_add_det_Y {n : ℕ} (hn : 2 ≤ n) :
    (Ypad n).det + (Ymat n).det = (matQ1 n).det := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0) with ⟨m, rfl⟩
  -- 1. Expand Ypad along row (Fin.last (m + 1)): only col 0 is nonzero (-1)
  have hYpad_det : (Ypad (m + 1)).det = (-1 : ℤ) ^ ((m + 1) + 1) *
      ((Ypad (m + 1)).submatrix Fin.castSucc Fin.succ).det := by
    rw [Matrix.det_succ_row (Ypad (m + 1)) (Fin.last (m + 1))]
    rw [Finset.sum_eq_single (0 : Fin ((m + 1) + 1))]
    · rw [Ypad_apply (by omega)]
      simp only [Fin.val_last, lt_self_iff_false, ↓reduceDIte, Fin.val_zero, ↓reduceIte, add_zero]
      have hsub : (Ypad (m + 1)).submatrix (Fin.last (m + 1)).succAbove (0 : Fin ((m + 1) + 1)).succAbove =
          (Ypad (m + 1)).submatrix Fin.castSucc Fin.succ := by
        ext i j; simp [Fin.succAbove_last, Fin.succAbove_zero]
      rw [hsub, pow_succ]
      try ring
    · intro j _ hj0
      rw [Ypad_apply (by omega)]
      have hjv : j.val ≠ 0 := fun h => hj0 (Fin.ext h)
      simp [hjv]
    · intro h; exact absurd (Finset.mem_univ _) h
  -- 2. Expand Z = (Ypad (m + 1)).submatrix Fin.castSucc Fin.succ along row 0: only col 0 (val 2) and col m (val 1) are nonzero
  let Z : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ := (Ypad (m + 1)).submatrix Fin.castSucc Fin.succ
  have hZ0 : ∀ j : Fin (m + 1), Z 0 j =
      if j = 0 then 2 else if j = Fin.last m then 1 else 0 := by
    intro j
    simp only [Z, Matrix.submatrix_apply]
    rw [Ypad_apply (by omega)]
    have h0n : (0 : Fin (m + 1)).castSucc.val < m + 1 := by simp
    simp only [h0n, ↓reduceDIte]
    by_cases hjn : j.succ.val < m + 1
    · simp only [hjn, ↓reduceDIte]
      rw [Ymat_apply (by omega)]
      have hjs0 : ¬ (j.succ.val = 0) := by simp
      simp only [hjs0, ↓reduceIte, Fin.val_castSucc, Fin.val_zero, ↓reduceIte]
      by_cases hj0 : j = 0
      · simp [hj0]
      · have hjv0 : j.val ≠ 0 := fun h => hj0 (Fin.ext h)
        have hjlast : j ≠ Fin.last m := fun h => by
          have := congrArg Fin.val h; simp at hjn this; omega
        simp [hj0, hjlast]
    · simp only [hjn, ↓reduceDIte, Fin.val_castSucc, Fin.val_zero, pow_zero]
      have hjlast : j = Fin.last m := Fin.ext (by simp at hjn ⊢; omega)
      have hm0 : m ≠ 0 := by omega
      have hjne0 : j ≠ 0 := by
        rw [hjlast]
        exact Fin.ne_of_val_ne (by show (Fin.last m).val ≠ (0 : Fin (m + 1)).val; simp [hm0])
      simp [hjlast, hm0]
  have hZ_det : Z.det =
      2 * (Z.submatrix (0 : Fin (m + 1)).succAbove (0 : Fin (m + 1)).succAbove).det +
      (-1 : ℤ) ^ m *
        (Z.submatrix (0 : Fin (m + 1)).succAbove (Fin.last m).succAbove).det := by
    rw [Matrix.det_succ_row Z (0 : Fin (m + 1))]
    have hne : (0 : Fin (m + 1)) ≠ Fin.last m :=
      Fin.ne_of_val_ne (by show (0 : Fin (m + 1)).val ≠ (Fin.last m).val; simp; omega)
    have htwo :
        ∑ j : Fin (m + 1), (-1 : ℤ) ^ ((0 : Fin (m + 1)).val + j.val) * Z 0 j *
          (Z.submatrix (0 : Fin (m + 1)).succAbove j.succAbove).det =
        ((-1 : ℤ) ^ ((0 : Fin (m + 1)).val + (0 : Fin (m + 1)).val) *
          Z 0 0 *
          (Z.submatrix (0 : Fin (m + 1)).succAbove (0 : Fin (m + 1)).succAbove).det) +
        ((-1 : ℤ) ^ ((0 : Fin (m + 1)).val + (Fin.last m).val) *
          Z 0 (Fin.last m) *
          (Z.submatrix (0 : Fin (m + 1)).succAbove (Fin.last m).succAbove).det) := by
      rw [← Finset.sum_subset (Finset.subset_univ ({0, Fin.last m} : Finset (Fin (m + 1))))]
      · rw [Finset.sum_pair hne]
      · intro j _ hjnot
        rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hjnot
        rw [hZ0 j]
        simp [hjnot.1, hjnot.2]
    rw [htwo, hZ0 0, hZ0 (Fin.last m)]
    simp [hne.symm]
  -- 3. Identify the second minor of Z with (matQ1 (m + 1)).det
  have hminor2 :
      (Z.submatrix (0 : Fin (m + 1)).succAbove (Fin.last m).succAbove).det =
      (matQ1 (m + 1)).det := by
    have hmatQ1_det : (matQ1 (m + 1)).det =
        ((matQ1 (m + 1)).submatrix (0 : Fin (m + 1)).succAbove (0 : Fin (m + 1)).succAbove).det := by
      rw [Matrix.det_succ_column (matQ1 (m + 1)) (0 : Fin (m + 1))]
      rw [Finset.sum_eq_single (0 : Fin (m + 1))]
      · have h00 : matQ1 (m + 1) 0 0 = 1 := by
          simp only [matQ1, Matrix.of_apply, Fin.val_zero, Nat.cast_zero, add_zero, zero_add, mul_zero, sub_zero]
          decide
        rw [h00]; simp
      · intro i _ hi0
        have hi_pos : 0 < i.val := by
          by_contra h0; exact hi0 (Fin.ext (by show i.val = 0; omega))
        have hi0_val : matQ1 (m + 1) i 0 = 0 := by
          simp only [matQ1, Matrix.of_apply, Fin.val_zero, Nat.cast_zero, add_zero, mul_zero, zero_sub]
          rw [zbinom_eq_zero_of_lt (by omega), zbinom_eq_zero_of_lt (by omega), add_zero]
        rw [hi0_val]; simp
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hmatQ1_det]
    congr 1
    ext i j
    simp only [Matrix.submatrix_apply, Z, Fin.succAbove_zero, Fin.succAbove_last]
    rw [Ypad_apply (by omega)]
    have h1 : i.succ.castSucc.val < m + 1 := by simp
    have h2 : j.castSucc.succ.val < m + 1 := by simp
    simp only [h1, h2, ↓reduceDIte]
    rw [Ymat_apply (by omega)]
    have h3 : ¬ (j.castSucc.succ.val = 0) := by simp
    have h4 : ¬ (i.succ.castSucc.val = 0) := by simp
    simp only [h3, h4, ↓reduceIte]
    rfl
  -- 4. Identify 2 * (first minor of Z) with (-1)^(m + 1) * (Ymat (m + 1)).det
  have hminor1 :
      2 * (Z.submatrix (0 : Fin (m + 1)).succAbove (0 : Fin (m + 1)).succAbove).det =
      (-1 : ℤ) ^ (m + 1) * (Ymat (m + 1)).det := by
    have hY_exp : (Ymat (m + 1)).det = -2 *
        ((Ymat (m + 1)).submatrix (0 : Fin (m + 1)).succAbove (⟨1, by omega⟩ : Fin (m + 1)).succAbove).det := by
      rw [Matrix.det_succ_row (Ymat (m + 1)) (0 : Fin (m + 1))]
      rw [Finset.sum_eq_single (⟨1, by omega⟩ : Fin (m + 1))]
      · rw [Ymat_apply (by omega)]
        simp
      · intro j _ hj1
        rw [Ymat_apply (by omega)]
        have hjv1 : j.val ≠ 1 := fun h => hj1 (Fin.ext h)
        by_cases hj0 : j.val = 0
        · simp [hj0]
        · simp [hj0, hjv1]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hY_exp]
    let MY : Matrix (Fin m) (Fin m) ℤ :=
      (Ymat (m + 1)).submatrix (0 : Fin (m + 1)).succAbove (⟨1, by omega⟩ : Fin (m + 1)).succAbove
    let MZ : Matrix (Fin m) (Fin m) ℤ :=
      Z.submatrix (0 : Fin (m + 1)).succAbove (0 : Fin (m + 1)).succAbove
    let MY_neg : Matrix (Fin m) (Fin m) ℤ :=
      Matrix.updateCol MY ⟨0, by omega⟩ (fun i => -MY i ⟨0, by omega⟩)
    have hMY_neg_det : MY_neg.det = -MY.det := by
      have hupd : MY_neg = Matrix.updateCol MY ⟨0, by omega⟩ ((-1 : ℤ) • fun i => MY i ⟨0, by omega⟩) := by
        ext i j; simp [MY_neg, Matrix.updateCol_apply]
      rw [hupd, Matrix.det_updateCol_smul, Matrix.updateCol_eq_self]
      ring
    have hMZ_perm : MZ = MY_neg.submatrix id (finRotate m) := by
      ext i j
      simp only [MZ, Z, Matrix.submatrix_apply, id_eq, Fin.succAbove_zero]
      rw [Ypad_apply (by omega)]
      have h1 : i.succ.castSucc.val < m + 1 := by simp
      simp only [h1, ↓reduceDIte]
      by_cases hlast : j.val = m - 1
      · have hnot : ¬ (j.succ.succ.val < m + 1) := by simp; omega
        simp only [hnot, ↓reduceDIte]
        have hrot : finRotate m j = ⟨0, by omega⟩ := by
          rcases Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0) with ⟨r, rfl⟩
          have hj_eq : j = Fin.last r := Fin.ext (by simp; omega)
          calc finRotate (r + 1) j = finRotate (r + 1) (Fin.last r) := congrArg _ hj_eq
            _ = ⟨0, by omega⟩ := by rw [finRotate_last]; rfl
        rw [hrot]
        simp only [MY_neg, Matrix.updateCol_self, MY, Matrix.submatrix_apply, Fin.succAbove_zero]
        have h10 : ((⟨1, by omega⟩ : Fin (m + 1)).succAbove ⟨0, by omega⟩).val = 0 := by
          have hlt : (⟨0, by omega⟩ : Fin m).castSucc < ⟨1, by omega⟩ := Fin.lt_def.mpr (by simp)
          rw [Fin.succAbove_of_castSucc_lt _ _ hlt]; rfl
        rw [Ymat_apply (by omega)]
        simp [h10]
      · have hlt : j.succ.succ.val < m + 1 := by simp; omega
        simp only [hlt, ↓reduceDIte]
        have hrot_val : (finRotate m j).val = j.val + 1 := by
          rcases Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0) with ⟨r, rfl⟩
          have hjne : j ≠ Fin.last r := Fin.ne_of_val_ne (by simp; omega)
          exact coe_finRotate_of_ne_last hjne
        have hrot_ne : finRotate m j ≠ ⟨0, by omega⟩ := Fin.ne_of_val_ne (by show (finRotate m j).val ≠ 0; omega)
        simp only [MY_neg, Matrix.updateCol_ne hrot_ne, MY, Matrix.submatrix_apply, Fin.succAbove_zero]
        have hrot_eq : finRotate m j = ⟨j.val + 1, by omega⟩ := Fin.ext hrot_val
        rw [hrot_eq]
        have h1rot : ((⟨1, by omega⟩ : Fin (m + 1)).succAbove ⟨j.val + 1, by omega⟩).val = j.val + 2 := by
          have hle : (⟨1, by omega⟩ : Fin (m + 1)) ≤ (⟨j.val + 1, by omega⟩ : Fin m).castSucc :=
            Fin.le_def.mpr (by show 1 ≤ j.val + 1; omega)
          rw [Fin.succAbove_of_le_castSucc _ _ hle]
          rfl
        have hi_eq : (⟨i.succ.castSucc.val, h1⟩ : Fin (m + 1)) = i.succ := Fin.ext rfl
        have hj_eq : (⟨j.succ.succ.val, hlt⟩ : Fin (m + 1)) =
            (⟨1, by omega⟩ : Fin (m + 1)).succAbove ⟨j.val + 1, by omega⟩ :=
          Fin.ext (by simp [h1rot])
        rw [hi_eq, hj_eq]
    have hMZ_det : MZ.det = (Equiv.Perm.sign (finRotate m) : ℤ) * (-MY.det) := by
      rw [hMZ_perm, Matrix.det_permute', hMY_neg_det]
      simp
    have hsign_rot : (Equiv.Perm.sign (finRotate m) : ℤ) = (-1 : ℤ) ^ (m - 1) := by
      rcases Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0) with ⟨r, rfl⟩
      rw [sign_finRotate]
      simp
    rw [hMZ_det, hsign_rot]
    have hp : (-1 : ℤ) ^ (m + 1) = (-1 : ℤ) ^ (m - 1) := by
      have : m + 1 = (m - 1) + 2 := by omega
      rw [this, pow_add]; norm_num
    rw [hp]
    ring
  rw [hYpad_det, hZ_det, hminor1, hminor2]
  have hp1 : (-1 : ℤ) ^ ((m + 1) + 1) * (-1 : ℤ) ^ (m + 1) = -1 := by
    rw [← pow_add, show (m + 1) + 1 + (m + 1) = 2 * (m + 1) + 1 by omega, pow_succ, pow_mul]
    norm_num
  have hp2 : (-1 : ℤ) ^ ((m + 1) + 1) * (-1 : ℤ) ^ m = 1 := by
    rw [← pow_add, show (m + 1) + 1 + m = 2 * (m + 1) by omega, pow_mul]
    norm_num
  linear_combination (Ymat (m + 1)).det * hp1 + (matQ1 (m + 1)).det * hp2

private lemma det_skew_odd {m : ℕ} (hm : Odd m) (A : Matrix (Fin m) (Fin m) ℤ)
    (hAT : Aᵀ = -A) : A.det = 0 := by
  have h1 : A.det = Aᵀ.det := (Matrix.det_transpose A).symm
  rw [hAT, Matrix.det_neg] at h1
  rcases hm with ⟨k, rfl⟩
  have hneg : (-1 : ℤ) ^ (2 * k + 1) = -1 := by
    rw [pow_succ, pow_mul]; norm_num
  simp only [Fintype.card_fin, hneg, neg_one_mul] at h1
  linarith

private lemma sum_strictInc_Rpad {n : ℕ} (hn : 1 ≤ n) :
    ∑ c ∈ strictInc (n + 1) (2 * n), ((Rpad n).submatrix id c).det =
      ∑ c ∈ strictInc n (2 * n - 1), ((R n).submatrix id c).det := by
  -- Terms with c (Fin.last n) < 2*n - 1 have zero last row -> det = 0
  let lift : (Fin n → Fin (2 * n - 1)) → (Fin (n + 1) → Fin (2 * n)) := fun c i =>
    if hi : i.val < n then ⟨(c ⟨i.val, hi⟩).val, by omega⟩ else ⟨2 * n - 1, by omega⟩
  have hmem : ∀ c ∈ strictInc n (2 * n - 1), lift c ∈ strictInc (n + 1) (2 * n) := by
    intro c hc
    rw [strictInc, Finset.mem_filter] at hc ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    intro i j hij
    show (lift c i).val < (lift c j).val
    simp only [lift]
    by_cases hi : i.val < n
    · by_cases hj : j.val < n
      · simp only [hi, hj, ↓reduceDIte]
        exact hc.2 (Fin.lt_def.mpr hij)
      · simp only [hi, hj, ↓reduceDIte]
        exact (c ⟨i.val, hi⟩).isLt
    · omega
  have hinj : Set.InjOn lift (strictInc n (2 * n - 1)) := by
    intro c₁ _ c₂ _ heq
    ext i
    have hv := congrArg (fun f => (f ⟨i.val, by omega⟩).val) heq
    simp only [lift, i.isLt, ↓reduceDIte] at hv
    exact hv
  have hdet : ∀ c ∈ strictInc n (2 * n - 1),
      ((Rpad n).submatrix id (lift c)).det = ((R n).submatrix id c).det := by
    intro c _
    rw [Matrix.det_succ_row _ (Fin.last n)]
    rw [Finset.sum_eq_single (Fin.last n)]
    · have hll : ((Rpad n).submatrix id (lift c)) (Fin.last n) (Fin.last n) = 1 := by
        simp [Rpad, lift]
      have hsign : (-1 : ℤ) ^ ((Fin.last n).val + (Fin.last n).val) = 1 := by
        simp only [Fin.val_last, ← two_mul, pow_mul]; norm_num
      rw [hll, hsign, one_mul, one_mul]
      congr 1
      ext i j
      simp only [Matrix.submatrix_apply, id_eq, Fin.succAbove_last, Rpad, Matrix.of_apply, lift,
        Fin.val_castSucc, i.isLt, j.isLt, ↓reduceDIte]
      have hlt : (c j).val < 2 * n - 1 := (c j).isLt
      simp only [hlt, ↓reduceDIte]
    · intro j _ hjn
      have hjlt : j.val < n := by
        by_contra h; exact hjn (Fin.ext (by simp; omega))
      have hzero : ((Rpad n).submatrix id (lift c)) (Fin.last n) j = 0 := by
        simp only [Matrix.submatrix_apply, id_eq, Rpad, Matrix.of_apply, Fin.val_last,
          lt_self_iff_false, ↓reduceDIte, lift, hjlt]
        have hlt : (c ⟨j.val, hjlt⟩).val < 2 * n - 1 := (c ⟨j.val, hjlt⟩).isLt
        have hne : (c ⟨j.val, hjlt⟩).val ≠ 2 * n - 1 := by omega
        simp [hne]
      rw [hzero]; simp
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [← Finset.sum_subset (Finset.image_subset_iff.mpr hmem)]
  · rw [Finset.sum_image hinj]
    apply Finset.sum_congr rfl
    exact hdet
  · intro c hc hnot
    rw [strictInc, Finset.mem_filter] at hc
    by_cases hlast : (c (Fin.last n)).val = 2 * n - 1
    · exfalso
      apply hnot
      rw [Finset.mem_image]
      let c' : Fin n → Fin (2 * n - 1) := fun i =>
        ⟨(c i.castSucc).val, by
          have hlt : (c i.castSucc).val < (c (Fin.last n)).val :=
            hc.2 (Fin.castSucc_lt_last i)
          omega⟩
      refine ⟨c', ?_, ?_⟩
      · rw [strictInc, Finset.mem_filter]
        refine ⟨Finset.mem_univ _, fun i j hij => hc.2 (Fin.castSucc_lt_castSucc_iff.mpr hij)⟩
      · ext i
        simp only [lift, c']
        by_cases hi : i.val < n
        · simp only [hi, ↓reduceDIte]
          congr 2
        · simp only [hi, ↓reduceDIte]
          have : i = Fin.last n := Fin.ext (by simp; omega)
          rw [this, hlast]
    · apply Matrix.det_eq_zero_of_row_eq_zero (Fin.last n)
      intro j
      simp only [Matrix.submatrix_apply, id_eq, Rpad, Matrix.of_apply, Fin.val_last,
        lt_self_iff_false, ↓reduceDIte]
      have hle : (c j).val ≤ (c (Fin.last n)).val := by
        by_cases hj : j = Fin.last n
        · rw [hj]
        · have hjv : j.val ≠ n := fun h => hj (Fin.ext (by simp; omega))
          have hjlt := j.isLt
          exact le_of_lt (hc.2 (Fin.lt_def.mpr (by simp; omega)))
      have hne : (c j).val ≠ 2 * n - 1 := by omega
      simp [hne]

private lemma main_q1 (n : ℕ) :
    (matQ1 n).det = (∑ lam ∈ staircasePartitions n, (innerMat n lam).det) ^ 2 := by
  by_cases hn0 : n = 0
  · subst hn0
    have hst : staircasePartitions 0 = {Fin.elim0} := by
      ext lam
      simp only [staircasePartitions, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton]
      constructor
      · intro _; ext i; exact Fin.elim0 i
      · intro _; exact ⟨fun i => Fin.elim0 i, fun j => Fin.elim0 j⟩
    rw [hst, Finset.sum_singleton]
    simp
  · by_cases hn1 : n = 1
    · subst hn1
      have hst : staircasePartitions 1 = {fun _ => 0} := by
        ext lam
        simp only [staircasePartitions, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_singleton]
        constructor
        · intro _; ext i; fin_cases i; exact congrArg Fin.val (Fin.eq_zero _)
        · intro h; subst h; exact ⟨fun _ _ _ => le_refl _, fun j => by fin_cases j; simp⟩
      rw [hst, Finset.sum_singleton]
      simp only [Matrix.det_fin_one, matQ1, innerMat, Matrix.of_apply, Fin.val_zero, Nat.cast_zero,
        add_zero, zero_add, mul_zero, sub_zero, zbinom]
      decide
    · have hn2 : 2 ≤ n := by omega
      have hsum_eq := sum_staircase_eq_sum_strictInc (n := n) (by omega) id rfl
      simp only [id_eq] at hsum_eq
      rw [hsum_eq]
      rw [← det_Ypad_add_det_Y hn2]
      have hY_det_eq : (Ymat n).det = (-1 : ℤ) ^ n * (R n * Emat (2 * n - 1) * (R n)ᵀ).det := by
        simp only [Ymat, Matrix.det_neg, Matrix.det_transpose, Fintype.card_fin,
          Matrix.mul_assoc, Matrix.det_mul, det_Lmat, one_mul]
      have hYpad_det_eq : (Ypad n).det = (-1 : ℤ) ^ (n + 1) * (Rpad n * Emat (2 * n) * (Rpad n)ᵀ).det := by
        simp only [Ypad, Matrix.det_neg, Matrix.det_transpose, Fintype.card_fin,
          Matrix.mul_assoc, Matrix.det_mul, det_Lpad, one_mul]
      have hE_skew : ∀ m : ℕ, (Emat m)ᵀ = -Emat m := by
        intro m; ext a b
        simp only [Matrix.transpose_apply, Matrix.neg_apply, Emat, Matrix.of_apply]
        split_ifs <;> first | rfl | omega
      rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
      · -- Even n = k + k
        have hn_eq : n = 2 * k := by omega
        have hYpad_zero : (Ypad n).det = 0 := by
          rw [hYpad_det_eq]
          have hskew : (Rpad n * Emat (2 * n) * (Rpad n)ᵀ)ᵀ = -(Rpad n * Emat (2 * n) * (Rpad n)ᵀ) := by
            simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hE_skew,
              Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
          rw [det_skew_odd ⟨k, by omega⟩ _ hskew, mul_zero]
        rw [hYpad_zero, zero_add, hY_det_eq]
        have hsign : (-1 : ℤ) ^ n = 1 := by rw [hn_eq, pow_mul]; norm_num
        rw [hsign, one_mul]
        subst hn_eq
        exact det_X_Emat_XT (R (2 * k))
      · -- Odd n = 2*k + 1
        have hY_zero : (Ymat n).det = 0 := by
          rw [hY_det_eq]
          have hskew : (R n * Emat (2 * n - 1) * (R n)ᵀ)ᵀ = -(R n * Emat (2 * n - 1) * (R n)ᵀ) := by
            simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hE_skew,
              Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
          rw [det_skew_odd ⟨k, hk⟩ _ hskew, mul_zero]
        rw [hY_zero, add_zero, hYpad_det_eq]
        have hn1_eq : n + 1 = 2 * (k + 1) := by omega
        have hsign : (-1 : ℤ) ^ (n + 1) = 1 := by rw [hn1_eq, pow_mul]; norm_num
        rw [hsign, one_mul, ← sum_strictInc_Rpad (by omega)]
        -- Cast Fin (n + 1) to Fin (2 * (k + 1)) to apply det_X_Emat_XT
        have hcast_det : ∀ (a b : ℕ) (h : a = b) (X : Matrix (Fin a) (Fin (2 * n)) ℤ),
            (X * Emat (2 * n) * Xᵀ).det = (∑ c ∈ strictInc a (2 * n), (X.submatrix id c).det) ^ 2 →
            True := fun _ _ _ _ _ => trivial
        clear hcast_det
        have hgen : ∀ (a : ℕ) (ha : a = 2 * (k + 1)) (X : Matrix (Fin a) (Fin (2 * n)) ℤ),
            (X * Emat (2 * n) * Xᵀ).det =
              (∑ c ∈ strictInc a (2 * n), (X.submatrix id c).det) ^ 2 := by
          intro a ha X
          subst ha
          exact det_X_Emat_XT X
        exact hgen (n + 1) hn1_eq (Rpad n)

private lemma main_proof :
    ∀ n : ℕ,
      (matQ1 n).det = (∑ lam ∈ staircasePartitions n, (innerMat n lam).det) ^ 2 ∧
      (matQ2 n).det = ∑ lam ∈ staircasePartitions n, (innerMat n lam).det ^ 2 :=
  fun n => ⟨main_q1 n, main_q2 n⟩

private lemma zbinom_nat_eq_cz (a : ℕ) (b : ℤ) : zbinom (a : ℤ) b = cz a b := by
  unfold zbinom cz
  simp [Nat.cast_nonneg]

private lemma matQ1_eq_M1 (n : ℕ) : matQ1 n = M1 n := by
  ext i j
  simp only [matQ1, M1, Matrix.of_apply]
  have hu1 : (i.val : ℤ) + (j.val : ℤ) + 1 =
      (((i : ℕ) + 1 + ((j : ℕ) + 1) - 1 : ℕ) : ℤ) := by
    have hi : (i : ℕ) = i.val := rfl
    have hj : (j : ℕ) = j.val := rfl
    omega
  have hl1 : 2 * (j.val : ℤ) - (i.val : ℤ) =
      2 * ((j : ℤ) + 1) - ((i : ℤ) + 1) - 1 := by
    have hi : (i : ℤ) = (i.val : ℤ) := rfl
    have hj : (j : ℤ) = (j.val : ℤ) := rfl
    omega
  have hu2 : (i.val : ℤ) + (j.val : ℤ) =
      (((i : ℕ) + 1 + ((j : ℕ) + 1) - 2 : ℕ) : ℤ) := by
    have hi : (i : ℕ) = i.val := rfl
    have hj : (j : ℕ) = j.val := rfl
    omega
  have hl2 : 2 * (j.val : ℤ) - (i.val : ℤ) - 1 =
      2 * ((j : ℤ) + 1) - ((i : ℤ) + 1) - 2 := by
    have hi : (i : ℤ) = (i.val : ℤ) := rfl
    have hj : (j : ℤ) = (j.val : ℤ) := rfl
    omega
  rw [hu1, hu2, hl2, hl1, zbinom_nat_eq_cz, zbinom_nat_eq_cz]

private lemma matQ2_eq_M2 (n : ℕ) : matQ2 n = M2 n := by
  ext i j
  simp only [matQ2, M2, Matrix.of_apply]
  have hu : (i.val : ℤ) + (j.val : ℤ) =
      (((i : ℕ) + 1 + ((j : ℕ) + 1) - 2 : ℕ) : ℤ) := by
    have hi : (i : ℕ) = i.val := rfl
    have hj : (j : ℕ) = j.val := rfl
    omega
  have hl : 2 * (j.val : ℤ) - (i.val : ℤ) =
      2 * ((j : ℤ) + 1) - ((i : ℤ) + 1) - 1 := by
    have hi : (i : ℤ) = (i.val : ℤ) := rfl
    have hj : (j : ℤ) = (j.val : ℤ) := rfl
    omega
  rw [hu, hl, zbinom_nat_eq_cz]

private lemma innerMat_det_eq_D (n : ℕ) (lam : Fin n → Fin n) :
    (innerMat n lam).det = D n (fun j => (lam j : ℕ)) := by
  unfold innerMat D
  congr 1
  ext i j
  simp only [Matrix.of_apply]
  have hu : n - 1 - i.val = n - ((i : ℕ) + 1) := by omega
  have hl : (lam j : ℤ) - (j.val : ℤ) + (i.val : ℤ) =
      (((lam j : ℕ) : ℤ) - ((j : ℤ) + 1) + ((i : ℤ) + 1)) := by
    have hi : (i : ℤ) = (i.val : ℤ) := rfl
    have hj : (j : ℤ) = (j.val : ℤ) := rfl
    have hl : (lam j : ℤ) = ((lam j : ℕ) : ℤ) := rfl
    omega
  rw [hu, hl, zbinom_nat_eq_cz]

private lemma sum_staircase_eq_sum_stair (n : ℕ) (g : ℤ → ℤ) :
    ∑ lam ∈ staircasePartitions n, g (innerMat n lam).det =
      ∑ l ∈ stair n, g (D n l) := by
  have himg : (staircasePartitions n).image (fun lam j => (lam j : ℕ)) = stair n := by
    ext l
    simp only [Finset.mem_image, staircasePartitions, stair, Finset.mem_filter,
      Finset.mem_univ, true_and, Fintype.mem_piFinset, Finset.mem_range]
    constructor
    · rintro ⟨lam, ⟨hanti, hbd⟩, rfl⟩
      refine ⟨fun i => ?_, hanti⟩
      dsimp only
      have hi := hbd i
      have hilt := i.isLt
      omega
    · rintro ⟨hbd, hanti⟩
      refine ⟨fun j => ⟨l j, by have hj := hbd j; omega⟩, ⟨hanti, fun j => ?_⟩, rfl⟩
      show l j ≤ n - 1 - j.val
      have hj := hbd j
      omega
  have hinj : Set.InjOn (fun (lam : Fin n → Fin n) (j : Fin n) => (lam j : ℕ))
      (staircasePartitions n) := by
    intro lam₁ _ lam₂ _ h
    ext j
    exact congrFun h j
  rw [← himg, Finset.sum_image hinj]
  apply Finset.sum_congr rfl
  intro lam _
  rw [innerMat_det_eq_D]

private lemma main_upstream :
    ∀ n : ℕ, 1 ≤ n →
      (M1 n).det = (∑ l ∈ stair n, D n l) ^ 2 ∧
      (M2 n).det = ∑ l ∈ stair n, D n l ^ 2 := by
  intro n _
  have h := main_proof n
  rw [matQ1_eq_M1, matQ2_eq_M2] at h
  rw [sum_staircase_eq_sum_stair n (fun x => x), sum_staircase_eq_sum_stair n (fun x => x ^ 2)] at h
  exact h

end OMA.P_mo_324744

theorem OMA.solution : type_of% @OMA.S_mo_324744.main := OMA.P_mo_324744.main_upstream
