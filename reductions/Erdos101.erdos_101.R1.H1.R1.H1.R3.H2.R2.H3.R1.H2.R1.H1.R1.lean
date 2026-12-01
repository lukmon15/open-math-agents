import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H1_R3_H2_R2_H3_R1_H2_R1
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Tactic

/-!
# Anchor-Budget Cutoff, Positive-Slope Orientation, and `3`-vs-`4` Line-Load Split
Reduces `OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R3_H2_R2_H3_R1_H2_R1.H1` (`DirStep 1`):
1. Proves strict anchor-secant budget `24 * ρ < (C : ℝ) ^ 2` (`strict_anchor_density`).
2. Orients positive-slope lines via `(U2, U3)` symmetry (`u₂ 0 < u₃ 0 ∧ u₂ 1 < u₃ 1`) at `3 * ρ / 16`.
3. Splits by exact `W`-load (`3` in `H1` with `12`-anchor transfer vs `4` in `H2` with `linesWithPointsFor 4 W` and pencil caps) at `3 * ρ / 32`.
-/

namespace OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R3_H2_R2_H3_R1_H2_R1_H1_R1

open EuclideanGeometry MvPolynomial
open scoped BigOperators Classical

private lemma card_line_le_four {W : Finset ℝ²} (h5 : NonCollinearFor 5 (W : Set ℝ²)) (a b : ℝ²) :
    (W.filter (fun p => p ∈ line[ℝ, a, b])).card ≤ 4 := by
  by_contra! h
  obtain ⟨X, hX, hcard⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt h)
  have hcol : Collinear ℝ (line[ℝ, a, b] : Set ℝ²) := by
    rw [collinear_iff_of_mem (left_mem_affineSpan_pair ℝ a b)]; refine ⟨b -ᵥ a, fun x hx => ?_⟩
    obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hx; exact ⟨t, by rw [← ht, AffineMap.lineMap_apply]⟩
  exact h5 (X : Set ℝ²) (fun p hp => (Finset.mem_filter.mp (hX hp)).1) X.finite_toSet
    (by rw [Set.ncard_coe_finset]; exact hcard) (hcol.subset fun p hp => (Finset.mem_filter.mp (hX hp)).2)

private lemma triple_subset_filter {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²} {x y z : ℝ²}
    (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S) (hxL : x ∈ L) (hyL : y ∈ L) (hzL : z ∈ L) :
    ({x, y, z} : Finset ℝ²) ⊆ S.filter (fun p => p ∈ L) := by
  simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, Finset.mem_filter]; exact ⟨⟨hx, hxL⟩, ⟨hy, hyL⟩, ⟨hz, hzL⟩⟩

private lemma card_three_of_distinct {x y z : ℝ²} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ({x, y, z} : Finset ℝ²).card = 3 := by
  rw [Finset.card_insert_of_notMem (by simp [hxy, hxz]), Finset.card_pair hyz]

private lemma sum_offDiag_on_lines_le {S : Finset ℝ²} {K : Finset (AffineSubspace ℝ ℝ²)}
    (hK : ∀ L ∈ K, ∃ a b : ℝ², L = line[ℝ, a, b]) :
    ∑ L ∈ K, (S.filter (fun p => p ∈ L)).offDiag.card ≤ S.offDiag.card := by
  let fib : AffineSubspace ℝ ℝ² → Finset (ℝ² × ℝ²) := fun L => (S.filter (fun p => p ∈ L)).offDiag
  have hdisj : (K : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint fib := by
    intro L₁ hL₁ L₂ hL₂ hne; apply Finset.disjoint_left.mpr; intro pq hp₁ hp₂
    obtain ⟨hx₁, hy₁, hxy⟩ := Finset.mem_offDiag.mp hp₁; obtain ⟨hx₂, hy₂, _⟩ := Finset.mem_offDiag.mp hp₂
    obtain ⟨a₁, b₁, rfl⟩ := hK L₁ hL₁; obtain ⟨a₂, b₂, rfl⟩ := hK L₂ hL₂
    exact hne ((affineSpan_pair_eq_of_mem_of_mem_of_ne (Finset.mem_filter.mp hx₁).2 (Finset.mem_filter.mp hy₁).2 hxy).symm.trans
      (affineSpan_pair_eq_of_mem_of_mem_of_ne (Finset.mem_filter.mp hx₂).2 (Finset.mem_filter.mp hy₂).2 hxy))
  have hsub : K.biUnion fib ⊆ S.offDiag := fun pq hpq => by
    obtain ⟨L, _, hpqL⟩ := Finset.mem_biUnion.mp hpq; obtain ⟨hx, hy, hxy⟩ := Finset.mem_offDiag.mp hpqL
    exact Finset.mem_offDiag.mpr ⟨(Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hy).1, hxy⟩
  exact (Finset.card_biUnion hdisj).symm.trans_le (Finset.card_le_card hsub)

private lemma mem_gen_of_secants {W B : Finset ℝ²} {p a b c d : ℝ²} (hp : p ∈ W \ B)
    (hne : line[ℝ, a, b] ≠ line[ℝ, c, d]) (hpab : p ∈ line[ℝ, a, b]) (hpcd : p ∈ line[ℝ, c, d])
    (ha : a ∈ B) (hb : b ∈ B) (hc : c ∈ B) (hd : d ∈ B) :
    p ∈ (W \ B).filter (fun q => 2 ≤ ((B.offDiag.image (fun xy : ℝ² × ℝ² => line[ℝ, xy.1, xy.2])).filter (fun L => q ∈ L)).card) := by
  have ne_pair : ∀ {x y : ℝ²}, x ∈ B → p ∈ line[ℝ, x, y] → x ≠ y := by
    rintro x y hx hpxy rfl; have hpx : p = x := by simpa [AffineSubspace.mem_affineSpan_singleton] using hpxy
    exact (Finset.mem_sdiff.mp hp).2 (hpx ▸ hx)
  let K := B.offDiag.image (fun xy : ℝ² × ℝ² => line[ℝ, xy.1, xy.2])
  have h1 : line[ℝ, a, b] ∈ K.filter (fun L => p ∈ L) := Finset.mem_filter.mpr
    ⟨Finset.mem_image.mpr ⟨(a, b), Finset.mem_offDiag.mpr ⟨ha, hb, ne_pair ha hpab⟩, rfl⟩, hpab⟩
  have h2 : line[ℝ, c, d] ∈ K.filter (fun L => p ∈ L) := Finset.mem_filter.mpr
    ⟨Finset.mem_image.mpr ⟨(c, d), Finset.mem_offDiag.mpr ⟨hc, hd, ne_pair hc hpcd⟩, rfl⟩, hpcd⟩
  exact Finset.mem_filter.mpr ⟨hp, (Finset.card_pair hne).symm.trans_le
    (Finset.card_le_card (Finset.insert_subset_iff.mpr ⟨h1, Finset.singleton_subset_iff.mpr h2⟩))⟩

private lemma strict_anchor_density {W B : Finset ℝ²} {A2 : Finset (AffineSubspace ℝ ℝ²)}
    {C : ℕ} {ρ : ℝ} (hWpos : 0 < W.card) (hB12 : 12 ≤ B.card) (hBW : B ⊆ W)
    (h5 : NonCollinearFor 5 (W : Set ℝ²)) (hBC : (B.card : ℝ) ^ 2 ≤ (C : ℝ) * W.card) (hA2c : ρ * (W.card : ℝ) ^ 2 ≤ (A2.card : ℝ))
    (hA2 : ∀ L ∈ A2, (∀ q ∈ B, q ∉ L) ∧ ∃ p₁ ∈ W \ B, ∃ p₂ ∈ W \ B, ∃ p₃ ∈ W \ B,
      p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃ ∧ L = line[ℝ, p₁, p₂] ∧ p₃ ∈ L ∧
      ∃ a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ a₃ b₃ c₃ d₃ : ℝ²,
        ({a₁, b₁, c₁, d₁, a₂, b₂, c₂, d₂, a₃, b₃, c₃, d₃} : Finset ℝ²) ⊆ B ∧
        ({a₁, b₁, c₁, d₁, a₂, b₂, c₂, d₂, a₃, b₃, c₃, d₃} : Finset ℝ²).card = 12 ∧
        line[ℝ, a₁, b₁] ≠ line[ℝ, c₁, d₁] ∧ p₁ ∈ line[ℝ, a₁, b₁] ∧ p₁ ∈ line[ℝ, c₁, d₁] ∧
        line[ℝ, a₂, b₂] ≠ line[ℝ, c₂, d₂] ∧ p₂ ∈ line[ℝ, a₂, b₂] ∧ p₂ ∈ line[ℝ, c₂, d₂] ∧
        line[ℝ, a₃, b₃] ≠ line[ℝ, c₃, d₃] ∧ p₃ ∈ line[ℝ, a₃, b₃] ∧ p₃ ∈ line[ℝ, c₃, d₃]) :
    24 * ρ < (C : ℝ) ^ 2 := by
  let K := B.offDiag.image (fun xy : ℝ² × ℝ² => line[ℝ, xy.1, xy.2])
  let D := (W \ B).filter (fun q => 2 ≤ (K.filter (fun L => q ∈ L)).card)
  have hslot : ∀ L ∈ K, (D.filter (fun p => p ∈ L)).card ≤ (B.filter (fun p => p ∈ L)).offDiag.card := by
    intro L hL; obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hL; obtain ⟨haB, hbB, hne⟩ := Finset.mem_offDiag.mp hab
    let BL := B.filter (fun p => p ∈ line[ℝ, a, b]); let DL := D.filter (fun p => p ∈ line[ℝ, a, b])
    have hpWB : ∀ p ∈ DL, p ∈ W \ B := fun p hp => (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
    have hb2 : 2 ≤ BL.card := (Finset.card_pair hne).symm.trans_le (Finset.card_le_card
      (Finset.insert_subset_iff.mpr ⟨Finset.mem_filter.mpr ⟨haB, left_mem_affineSpan_pair ℝ a b⟩,
        Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨hbB, right_mem_affineSpan_pair ℝ a b⟩)⟩))
    have hdisj : Disjoint BL DL := Finset.disjoint_left.mpr fun p hpB hpD => (Finset.mem_sdiff.mp (hpWB p hpD)).2 (Finset.mem_filter.mp hpB).1
    have hunion : BL ∪ DL ⊆ W.filter (fun p => p ∈ line[ℝ, a, b]) := fun p hp => by
      rcases Finset.mem_union.mp hp with hpB | hpD
      · exact Finset.mem_filter.mpr ⟨hBW (Finset.mem_filter.mp hpB).1, (Finset.mem_filter.mp hpB).2⟩
      · exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp (hpWB p hpD)).1, (Finset.mem_filter.mp hpD).2⟩
    have hbd4 : BL.card + DL.card ≤ 4 := (Finset.card_union_of_disjoint hdisj).symm.trans_le
      ((Finset.card_le_card hunion).trans (card_line_le_four h5 a b))
    change DL.card ≤ BL.offDiag.card; rw [Finset.offDiag_card]; have := Nat.mul_le_mul_right BL.card hb2; omega
  have h2D : 2 * D.card ≤ B.offDiag.card :=
    calc 2 * D.card = ∑ _p ∈ D, 2 := by simp [mul_comm]
      _ ≤ ∑ p ∈ D, (K.filter (fun L => p ∈ L)).card := Finset.sum_le_sum fun _ hp => (Finset.mem_filter.mp hp).2
      _ = ∑ L ∈ K, (D.filter (fun p => p ∈ L)).card :=
          Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun (p : ℝ²) (L : AffineSubspace ℝ ℝ²) => p ∈ L)
      _ ≤ ∑ L ∈ K, (B.filter (fun p => p ∈ L)).offDiag.card := Finset.sum_le_sum hslot
      _ ≤ B.offDiag.card := sum_offDiag_on_lines_le fun L hL => by obtain ⟨pq, _, rfl⟩ := Finset.mem_image.mp hL; exact ⟨pq.1, pq.2, rfl⟩
  have h2DB : 2 * D.card + B.card ≤ B.card ^ 2 := by rw [Finset.offDiag_card] at h2D; have := Nat.le_mul_self B.card; rw [sq]; omega
  have h6A2 : 6 * A2.card ≤ D.card ^ 2 := by
    have h6L : ∀ L ∈ A2, 6 ≤ (D.filter (fun p => p ∈ L)).offDiag.card := fun L hL => by
      obtain ⟨_, p₁, hp₁, p₂, hp₂, p₃, hp₃, h12, h13, h23, hLeq, hp₃L, a₁, b₁, c₁, d₁, a₂, b₂, c₂, d₂, a₃, b₃, c₃, d₃,
        hsubB, _, n1, m11, m12, n2, m21, m22, n3, m31, m32⟩ := hA2 L hL
      have hm3 : 3 ≤ (D.filter (fun p => p ∈ L)).card := (card_three_of_distinct h12 h13 h23).symm.trans_le
        (Finset.card_le_card (triple_subset_filter
          (mem_gen_of_secants hp₁ n1 m11 m12 (hsubB (by simp : a₁ ∈ _)) (hsubB (by simp : b₁ ∈ _)) (hsubB (by simp : c₁ ∈ _)) (hsubB (by simp : d₁ ∈ _)))
          (mem_gen_of_secants hp₂ n2 m21 m22 (hsubB (by simp : a₂ ∈ _)) (hsubB (by simp : b₂ ∈ _)) (hsubB (by simp : c₂ ∈ _)) (hsubB (by simp : d₂ ∈ _)))
          (mem_gen_of_secants hp₃ n3 m31 m32 (hsubB (by simp : a₃ ∈ _)) (hsubB (by simp : b₃ ∈ _)) (hsubB (by simp : c₃ ∈ _)) (hsubB (by simp : d₃ ∈ _)))
          (by rw [hLeq]; exact left_mem_affineSpan_pair ℝ p₁ p₂) (by rw [hLeq]; exact right_mem_affineSpan_pair ℝ p₁ p₂) hp₃L))
      rw [Finset.offDiag_card]; have := Nat.mul_le_mul_right (D.filter (fun p => p ∈ L)).card hm3; omega
    calc 6 * A2.card = ∑ _L ∈ A2, 6 := by simp [mul_comm]
      _ ≤ ∑ L ∈ A2, (D.filter (fun p => p ∈ L)).offDiag.card := Finset.sum_le_sum h6L
      _ ≤ D.offDiag.card := sum_offDiag_on_lines_le fun L hL => by obtain ⟨_, p₁, _, p₂, _, _, _, _, _, _, hLeq, _⟩ := hA2 L hL; exact ⟨p₁, p₂, hLeq⟩
      _ ≤ D.card ^ 2 := by rw [Finset.offDiag_card, sq]; exact Nat.sub_le _ _
  have h2DR : (2 : ℝ) * (D.card : ℝ) < (C : ℝ) * (W.card : ℝ) := by
    have h1 : (2 : ℝ) * (D.card : ℝ) + (B.card : ℝ) ≤ (B.card : ℝ) ^ 2 := by exact_mod_cast h2DB
    have h2 : (12 : ℝ) ≤ (B.card : ℝ) := by exact_mod_cast hB12
    linarith
  have h6R : 6 * (A2.card : ℝ) ≤ (D.card : ℝ) ^ 2 := by exact_mod_cast h6A2
  have hsq : ((2 : ℝ) * (D.card : ℝ)) ^ 2 < ((C : ℝ) * (W.card : ℝ)) ^ 2 := by
    apply sq_lt_sq' _ h2DR; linarith [Nat.cast_nonneg (α := ℝ) D.card]
  have wposR : (0 : ℝ) < (W.card : ℝ) := by exact_mod_cast hWpos
  apply (mul_lt_mul_iff_left₀ (sq_pos_of_pos wposR)).mp
  calc 24 * ρ * (W.card : ℝ) ^ 2 = 24 * (ρ * (W.card : ℝ) ^ 2) := by ring
    _ ≤ 24 * (A2.card : ℝ) := mul_le_mul_of_nonneg_left hA2c (by norm_num)
    _ ≤ 4 * (D.card : ℝ) ^ 2 := by linarith
    _ = ((2 : ℝ) * (D.card : ℝ)) ^ 2 := by ring
    _ < ((C : ℝ) * (W.card : ℝ)) ^ 2 := hsq
    _ = (C : ℝ) ^ 2 * (W.card : ℝ) ^ 2 := by ring

private lemma pos_slope_order {L : AffineSubspace ℝ ℝ²}
    (hpos : ∀ x ∈ L, ∀ y ∈ L, x ≠ y → 0 < (1 : ℝ) * (x 0 - y 0) * (x 1 - y 1))
    {x y : ℝ²} (hx : x ∈ L) (hy : y ∈ L) (hne : x ≠ y) :
    (x 0 < y 0 ∧ x 1 < y 1) ∨ (y 0 < x 0 ∧ y 1 < x 1) := by
  have hm : 0 < (x 0 - y 0) * (x 1 - y 1) := by simpa only [one_mul] using hpos x hx y hy hne
  rcases lt_or_gt_of_ne (fun h0 : x 0 - y 0 = 0 => by rw [h0, zero_mul] at hm; exact lt_irrefl 0 hm) with h | h
  · exact Or.inl ⟨by linarith, by by_contra! h1; exact (not_le_of_gt hm) (mul_nonpos_of_nonpos_of_nonneg h.le (by linarith))⟩
  · exact Or.inr ⟨by linarith, by by_contra! h1; exact (not_le_of_gt hm) (mul_nonpos_of_nonneg_of_nonpos h.le (by linarith))⟩

private lemma twelve_eq_union (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ a₃ b₃ c₃ d₃ : ℝ²) :
    ({a₁, b₁, c₁, d₁, a₂, b₂, c₂, d₂, a₃, b₃, c₃, d₃} : Finset ℝ²) =
      ({a₁, b₁, c₁, d₁} : Finset ℝ²) ∪ {a₂, b₂, c₂, d₂} ∪ {a₃, b₃, c₃, d₃} := by
  ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto

private lemma permute_three_witnesses {p₁ p₂ p₃ u₁ u₂ u₃ : ℝ²}
    (hu12 : u₁ ≠ u₂) (hu13 : u₁ ≠ u₃) (hu23 : u₂ ≠ u₃) (hset : ({p₁, p₂, p₃} : Finset ℝ²) = {u₁, u₂, u₃})
    {P : ℝ² → ℝ² → ℝ² → ℝ² → ℝ² → Prop} {a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ a₃ b₃ c₃ d₃ : ℝ²}
    (h1 : P p₁ a₁ b₁ c₁ d₁) (h2 : P p₂ a₂ b₂ c₂ d₂) (h3 : P p₃ a₃ b₃ c₃ d₃) :
    ∃ a₁' b₁' c₁' d₁' a₂' b₂' c₂' d₂' a₃' b₃' c₃' d₃' : ℝ²,
      ({a₁', b₁', c₁', d₁', a₂', b₂', c₂', d₂', a₃', b₃', c₃', d₃'} : Finset ℝ²) = {a₁, b₁, c₁, d₁, a₂, b₂, c₂, d₂, a₃, b₃, c₃, d₃} ∧
      P u₁ a₁' b₁' c₁' d₁' ∧ P u₂ a₂' b₂' c₂' d₂' ∧ P u₃ a₃' b₃' c₃' d₃' := by
  have m1 : u₁ ∈ ({p₁, p₂, p₃} : Finset ℝ²) := by rw [hset]; simp
  have m2 : u₂ ∈ ({p₁, p₂, p₃} : Finset ℝ²) := by rw [hset]; simp
  have m3 : u₃ ∈ ({p₁, p₂, p₃} : Finset ℝ²) := by rw [hset]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at m1 m2 m3
  rcases m1 with e₁ | e₁ | e₁ <;> rcases m2 with e₂ | e₂ | e₂ <;> rcases m3 with e₃ | e₃ | e₃
  all_goals try exact False.elim (hu12 (e₁.trans e₂.symm))
  all_goals try exact False.elim (hu13 (e₁.trans e₃.symm))
  all_goals try exact False.elim (hu23 (e₂.trans e₃.symm))
  · exact ⟨a₁, b₁, c₁, d₁, a₂, b₂, c₂, d₂, a₃, b₃, c₃, d₃, rfl, by rw [e₁]; exact h1, by rw [e₂]; exact h2, by rw [e₃]; exact h3⟩
  · refine ⟨a₁, b₁, c₁, d₁, a₃, b₃, c₃, d₃, a₂, b₂, c₂, d₂, ?_, by rw [e₁]; exact h1, by rw [e₂]; exact h3, by rw [e₃]; exact h2⟩; rw [twelve_eq_union, twelve_eq_union]; ext x; simp only [Finset.mem_union]; tauto
  · refine ⟨a₂, b₂, c₂, d₂, a₁, b₁, c₁, d₁, a₃, b₃, c₃, d₃, ?_, by rw [e₁]; exact h2, by rw [e₂]; exact h1, by rw [e₃]; exact h3⟩; rw [twelve_eq_union, twelve_eq_union]; ext x; simp only [Finset.mem_union]; tauto
  · refine ⟨a₂, b₂, c₂, d₂, a₃, b₃, c₃, d₃, a₁, b₁, c₁, d₁, ?_, by rw [e₁]; exact h2, by rw [e₂]; exact h3, by rw [e₃]; exact h1⟩; rw [twelve_eq_union, twelve_eq_union]; ext x; simp only [Finset.mem_union]; tauto
  · refine ⟨a₃, b₃, c₃, d₃, a₁, b₁, c₁, d₁, a₂, b₂, c₂, d₂, ?_, by rw [e₁]; exact h3, by rw [e₂]; exact h1, by rw [e₃]; exact h2⟩; rw [twelve_eq_union, twelve_eq_union]; ext x; simp only [Finset.mem_union]; tauto
  · refine ⟨a₃, b₃, c₃, d₃, a₂, b₂, c₂, d₂, a₁, b₁, c₁, d₁, ?_, by rw [e₁]; exact h3, by rw [e₂]; exact h2, by rw [e₃]; exact h1⟩; rw [twelve_eq_union, twelve_eq_union]; ext x; simp only [Finset.mem_union]; tauto

private lemma mem_linesWithPointsFor_four {W : Finset ℝ²} {L : AffineSubspace ℝ ℝ²} {p₁ p₂ : ℝ²}
    (hp₁ : p₁ ∈ W) (hp₂ : p₂ ∈ W) (hne : p₁ ≠ p₂) (hLeq : L = line[ℝ, p₁, p₂])
    (hcard : (W.filter (fun p => p ∈ L)).card = 4) : L ∈ linesWithPointsFor 4 (W : Set ℝ²) := by
  refine ⟨⟨p₁, hp₁, p₂, hp₂, hne, hLeq.symm⟩, ?_⟩
  have hinter : ((L : Set ℝ²) ∩ (W : Set ℝ²)) = ((W.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) := by ext p; simp [and_comm]
  rw [hinter, Set.ncard_coe_finset, hcard]

private lemma pencil_four_le {S : Finset ℝ²} {A4 : Finset (AffineSubspace ℝ ℝ²)}
    (hspan : ∀ L ∈ A4, ∃ a b : ℝ², L = line[ℝ, a, b])
    (hfour : ∀ L ∈ A4, (S.filter (fun q => q ∈ L)).card = 4) {p : ℝ²} (hp : p ∈ S) :
    3 * (A4.filter (fun L => p ∈ L)).card ≤ S.card - 1 := by
  let pen := A4.filter (fun L => p ∈ L); let oth := fun L : AffineSubspace ℝ ℝ² => (S.filter (fun q => q ∈ L)).erase p
  have hdisj : (pen : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint oth := by
    intro L₁ hL₁ L₂ hL₂ hne; obtain ⟨h₁, hp₁⟩ := Finset.mem_filter.mp hL₁; obtain ⟨h₂, hp₂⟩ := Finset.mem_filter.mp hL₂
    apply Finset.disjoint_left.mpr; intro q hq₁ hq₂; obtain ⟨hqp, hqL₁⟩ := Finset.mem_erase.mp hq₁
    obtain ⟨a₁, b₁, rfl⟩ := hspan L₁ h₁; obtain ⟨a₂, b₂, rfl⟩ := hspan L₂ h₂
    exact hne ((affineSpan_pair_eq_of_mem_of_mem_of_ne hp₁ (Finset.mem_filter.mp hqL₁).2 hqp.symm).symm.trans
      (affineSpan_pair_eq_of_mem_of_mem_of_ne hp₂ (Finset.mem_filter.mp (Finset.mem_erase.mp hq₂).2).2 hqp.symm))
  have hcard3 : ∀ L ∈ pen, (oth L).card = 3 := fun L hL => by
    obtain ⟨hLA, hpL⟩ := Finset.mem_filter.mp hL; dsimp only [oth]; rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hp, hpL⟩), hfour L hLA]
  have hsub : pen.biUnion oth ⊆ S.erase p := fun q hq => by
    obtain ⟨L, _, hqL⟩ := Finset.mem_biUnion.mp hq; obtain ⟨hqp, hqS⟩ := Finset.mem_erase.mp hqL
    exact Finset.mem_erase.mpr ⟨hqp, (Finset.mem_filter.mp hqS).1⟩
  calc 3 * pen.card = ∑ L ∈ pen, (oth L).card := by rw [Finset.sum_congr rfl hcard3, Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ (S.erase p).card := (Finset.card_biUnion hdisj).symm.trans_le (Finset.card_le_card hsub)
    _ = S.card - 1 := Finset.card_erase_of_mem hp

/-- Exact 3-point positive-slope subfamily `A3 ⊆ A2` at density `3 * ρ / 32` under `24 * ρ < C ^ 2`,
with `U2 < U3` coordinate orientation, `W ∩ L = {u₁, u₂, u₃}`, and direct 12-anchor witnesses. -/
def H1 : Prop :=
  ∀ C : ℕ, 1 ≤ C → ∀ ρ : ℝ, 0 < ρ → ρ < 1 / 9 → 24 * ρ < (C : ℝ) ^ 2 →
  ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ W B U1 U2 U3 : Finset ℝ²,
  let Wit := fun x y z : ℝ² => ∃ a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ a₃ b₃ c₃ d₃ : ℝ²,
    ({a₁, b₁, c₁, d₁, a₂, b₂, c₂, d₂, a₃, b₃, c₃, d₃} : Finset ℝ²) ⊆ B ∧
    ({a₁, b₁, c₁, d₁, a₂, b₂, c₂, d₂, a₃, b₃, c₃, d₃} : Finset ℝ²).card = 12 ∧
    line[ℝ, a₁, b₁] ≠ line[ℝ, c₁, d₁] ∧ x ∈ line[ℝ, a₁, b₁] ∧ x ∈ line[ℝ, c₁, d₁] ∧
    line[ℝ, a₂, b₂] ≠ line[ℝ, c₂, d₂] ∧ y ∈ line[ℝ, a₂, b₂] ∧ y ∈ line[ℝ, c₂, d₂] ∧
    line[ℝ, a₃, b₃] ≠ line[ℝ, c₃, d₃] ∧ z ∈ line[ℝ, a₃, b₃] ∧ z ∈ line[ℝ, c₃, d₃]
  N ≤ W.card → NonCollinearFor 5 (W : Set ℝ²) → B ⊆ W → 12 ≤ B.card → (B.card : ℝ) ^ 2 ≤ (C : ℝ) * W.card →
  U1 ⊆ W \ B → U2 ⊆ W \ B → U3 ⊆ W \ B → Disjoint U1 U2 → Disjoint U1 U3 → Disjoint U2 U3 →
  ρ * (W.card : ℝ) ≤ U2.card → ρ * (W.card : ℝ) ≤ U3.card → W.card < 3 * U1.card →
  ∀ A2 A3 : Finset (AffineSubspace ℝ ℝ²), A3 ⊆ A2 → ρ * (W.card : ℝ) ^ 2 ≤ (A2.card : ℝ) → (3 * ρ / 32) * (W.card : ℝ) ^ 2 ≤ (A3.card : ℝ) →
  A2.card ≤ U1.card * U2.card → A2.card ≤ U1.card * U3.card → A2.card ≤ U2.card * U3.card →
  (∀ L ∈ A2, (U1.filter (fun p => p ∈ L)).Nonempty ∧ (U2.filter (fun p => p ∈ L)).Nonempty ∧ (U3.filter (fun p => p ∈ L)).Nonempty) →
  (∀ p ∈ U1 ∪ U2 ∪ U3, ρ * (W.card : ℝ) ≤ ((A2.filter (fun L => p ∈ L)).card : ℝ)) →
  (∀ L ∈ A2, (∀ q ∈ B, q ∉ L) ∧ ∃ p₁ ∈ W \ B, ∃ p₂ ∈ W \ B, ∃ p₃ ∈ W \ B, p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃ ∧ L = line[ℝ, p₁, p₂] ∧ p₃ ∈ L ∧ Wit p₁ p₂ p₃) →
  (∀ L ∈ A3, (∀ x ∈ L, ∀ y ∈ L, x ≠ y → 0 < (x 0 - y 0) * (x 1 - y 1)) ∧
    ∃ u₁ ∈ U1, ∃ u₂ ∈ U2, ∃ u₃ ∈ U3, L = line[ℝ, u₂, u₃] ∧ u₁ ∈ L ∧ u₂ 0 < u₃ 0 ∧ u₂ 1 < u₃ 1 ∧ W.filter (fun p => p ∈ L) = {u₁, u₂, u₃} ∧ Wit u₁ u₂ u₃) →
  ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧ c * (W.card : ℝ) ≤ (W.filter (fun p => eval (fun i => p i) F = 0)).card

/-- Exact 4-point positive-slope subfamily `A4 ⊆ A2` at density `3 * ρ / 32` under `24 * ρ < C ^ 2`,
promoted to `linesWithPointsFor 4 W` with off-diagonal pair cap, star pencil cap, and `U2 < U3`. -/
def H2 : Prop :=
  ∀ C : ℕ, 1 ≤ C → ∀ ρ : ℝ, 0 < ρ → ρ < 1 / 9 → 24 * ρ < (C : ℝ) ^ 2 →
  ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ W B U1 U2 U3 : Finset ℝ²,
  N ≤ W.card → NonCollinearFor 5 (W : Set ℝ²) → B ⊆ W → 12 ≤ B.card → (B.card : ℝ) ^ 2 ≤ (C : ℝ) * W.card →
  U1 ⊆ W \ B → U2 ⊆ W \ B → U3 ⊆ W \ B → Disjoint U1 U2 → Disjoint U1 U3 → Disjoint U2 U3 →
  ρ * (W.card : ℝ) ≤ U2.card → ρ * (W.card : ℝ) ≤ U3.card → W.card < 3 * U1.card →
  ∀ A2 A4 : Finset (AffineSubspace ℝ ℝ²), A4 ⊆ A2 → ρ * (W.card : ℝ) ^ 2 ≤ (A2.card : ℝ) → (3 * ρ / 32) * (W.card : ℝ) ^ 2 ≤ (A4.card : ℝ) →
  12 * A4.card ≤ (W \ B).card * ((W \ B).card - 1) → (∀ p ∈ W \ B, 3 * (A4.filter (fun L => p ∈ L)).card ≤ (W \ B).card - 1) →
  A2.card ≤ U1.card * U2.card → A2.card ≤ U1.card * U3.card → A2.card ≤ U2.card * U3.card →
  (∀ L ∈ A2, (U1.filter (fun p => p ∈ L)).Nonempty ∧ (U2.filter (fun p => p ∈ L)).Nonempty ∧ (U3.filter (fun p => p ∈ L)).Nonempty) →
  (∀ p ∈ U1 ∪ U2 ∪ U3, ρ * (W.card : ℝ) ≤ ((A2.filter (fun L => p ∈ L)).card : ℝ)) →
  (∀ L ∈ A2, (∀ q ∈ B, q ∉ L) ∧ ∃ p₁ ∈ W \ B, ∃ p₂ ∈ W \ B, ∃ p₃ ∈ W \ B, p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃ ∧ L = line[ℝ, p₁, p₂] ∧ p₃ ∈ L ∧
    ∃ a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ a₃ b₃ c₃ d₃ : ℝ²,
      ({a₁, b₁, c₁, d₁, a₂, b₂, c₂, d₂, a₃, b₃, c₃, d₃} : Finset ℝ²) ⊆ B ∧ ({a₁, b₁, c₁, d₁, a₂, b₂, c₂, d₂, a₃, b₃, c₃, d₃} : Finset ℝ²).card = 12 ∧
      line[ℝ, a₁, b₁] ≠ line[ℝ, c₁, d₁] ∧ p₁ ∈ line[ℝ, a₁, b₁] ∧ p₁ ∈ line[ℝ, c₁, d₁] ∧
      line[ℝ, a₂, b₂] ≠ line[ℝ, c₂, d₂] ∧ p₂ ∈ line[ℝ, a₂, b₂] ∧ p₂ ∈ line[ℝ, c₂, d₂] ∧
      line[ℝ, a₃, b₃] ≠ line[ℝ, c₃, d₃] ∧ p₃ ∈ line[ℝ, a₃, b₃] ∧ p₃ ∈ line[ℝ, c₃, d₃]) →
  (∀ L ∈ A4, L ∈ linesWithPointsFor 4 (W : Set ℝ²) ∧ ((W \ B).filter (fun p => p ∈ L)).card = 4 ∧
    (∀ x ∈ L, ∀ y ∈ L, x ≠ y → 0 < (x 0 - y 0) * (x 1 - y 1)) ∧
    ∃ u₁ ∈ U1, ∃ u₂ ∈ U2, ∃ u₃ ∈ U3, u₁ ∈ L ∧ u₂ ∈ L ∧ u₃ ∈ L ∧ u₂ 0 < u₃ 0 ∧ u₂ 1 < u₃ 1) →
  ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧ c * (W.card : ℝ) ≤ (W.filter (fun p => eval (fun i => p i) F = 0)).card

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R3_H2_R2_H3_R1_H2_R1.H1 := by
  intro h1 h2 C hC ρ hρ hρ9
  by_cases hthresh : 24 * ρ < (C : ℝ) ^ 2
  · obtain ⟨d₁, c₁, hc₁, N₁, hN₁⟩ := h1 C hC ρ hρ hρ9 hthresh
    obtain ⟨d₂, c₂, hc₂, N₂, hN₂⟩ := h2 C hC ρ hρ hρ9 hthresh
    refine ⟨max d₁ d₂, min c₁ c₂, lt_min hc₁ hc₂, max 1 (max N₁ N₂), ?_⟩
    intro W B U1 U2 U3 hW h5 hBW hB12 hBC hU1 hU2 hU3 hd12 hd13 hd23 hU2c hU3c hU1c A2 Adir hAdir hA2c hAdirc hslope hA12 hA13 hA23 hA2U hdeg hA2
    have hWN1 : N₁ ≤ W.card := le_trans (le_trans (le_max_left N₁ N₂) (le_max_right 1 _)) hW
    have hWN2 : N₂ ≤ W.card := le_trans (le_trans (le_max_right N₁ N₂) (le_max_right 1 _)) hW
    have hslope1 : ∀ L ∈ Adir, ∀ x ∈ L, ∀ y ∈ L, x ≠ y → 0 < (x 0 - y 0) * (x 1 - y 1) :=
      fun L hL x hx y hy hxy => by simpa only [one_mul] using hslope L hL x hx y hy hxy
    have run_ori : ∀ (X2 X3 : Finset ℝ²) (Aori : Finset (AffineSubspace ℝ ℝ²)),
        X2 ⊆ W \ B → X3 ⊆ W \ B → Disjoint U1 X2 → Disjoint U1 X3 → Disjoint X2 X3 →
        ρ * (W.card : ℝ) ≤ X2.card → ρ * (W.card : ℝ) ≤ X3.card →
        A2.card ≤ U1.card * X2.card → A2.card ≤ U1.card * X3.card → A2.card ≤ X2.card * X3.card →
        (∀ L ∈ A2, (U1.filter (fun p => p ∈ L)).Nonempty ∧ (X2.filter (fun p => p ∈ L)).Nonempty ∧ (X3.filter (fun p => p ∈ L)).Nonempty) →
        (∀ p ∈ U1 ∪ X2 ∪ X3, ρ * (W.card : ℝ) ≤ ((A2.filter (fun L => p ∈ L)).card : ℝ)) →
        Aori ⊆ Adir → (3 * ρ / 16) * (W.card : ℝ) ^ 2 ≤ (Aori.card : ℝ) →
        (∀ L ∈ Aori, ∃ u₁ ∈ U1, ∃ u₂ ∈ X2, ∃ u₃ ∈ X3, u₁ ∈ L ∧ u₂ ∈ L ∧ u₃ ∈ L ∧ u₂ 0 < u₃ 0 ∧ u₂ 1 < u₃ 1) →
        ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ max d₁ d₂ ∧
          min c₁ c₂ * (W.card : ℝ) ≤ (W.filter (fun p => eval (fun i => p i) F = 0)).card := by
      intro X2 X3 Aori hX2 hX3 hd1X2 hd1X3 hdX23 hX2c hX3c hAX12 hAX13 hAX23 hAXU hXdeg hAori hAoric hAori_ord
      have hAoriA2 : Aori ⊆ A2 := hAori.trans hAdir
      let A3 := Aori.filter (fun L => (W.filter (fun p => p ∈ L)).card = 3)
      let A4 := Aori.filter (fun L => (W.filter (fun p => p ∈ L)).card = 4)
      have hcov : Aori ⊆ A3 ∪ A4 := fun L hL => by
        obtain ⟨_, p₁, hp₁, p₂, hp₂, p₃, hp₃, h12, h13, h23, hLeq, hp₃L, _⟩ := hA2 L (hAoriA2 hL)
        have h3 : 3 ≤ (W.filter (fun p => p ∈ L)).card := (card_three_of_distinct h12 h13 h23).symm.trans_le
          (Finset.card_le_card (triple_subset_filter (Finset.mem_sdiff.mp hp₁).1 (Finset.mem_sdiff.mp hp₂).1 (Finset.mem_sdiff.mp hp₃).1
            (by rw [hLeq]; exact left_mem_affineSpan_pair ℝ p₁ p₂) (by rw [hLeq]; exact right_mem_affineSpan_pair ℝ p₁ p₂) hp₃L))
        have h4 : (W.filter (fun p => p ∈ L)).card ≤ 4 := by rw [hLeq]; exact card_line_le_four h5 p₁ p₂
        rcases (show (W.filter (fun p => p ∈ L)).card = 3 ∨ (W.filter (fun p => p ∈ L)).card = 4 by omega) with c3 | c4
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hL, c3⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hL, c4⟩)
      have hcard_sum : (Aori.card : ℝ) ≤ (A3.card : ℝ) + (A4.card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hcov).trans (Finset.card_union_le A3 A4)
      by_cases hA3_big : (3 * ρ / 32) * (W.card : ℝ) ^ 2 ≤ (A3.card : ℝ)
      · obtain ⟨F, hF0, hFd, hFc⟩ := hN₁ W B U1 X2 X3 hWN1 h5 hBW hB12 hBC hU1 hX2 hX3 hd1X2 hd1X3 hdX23 hX2c hX3c hU1c
          A2 A3 ((Finset.filter_subset _ _).trans hAoriA2) hA2c hA3_big hAX12 hAX13 hAX23 hAXU hXdeg hA2 fun L hL => by
            obtain ⟨hLo, hc3⟩ := Finset.mem_filter.mp hL
            obtain ⟨_, p₁, hp₁, p₂, hp₂, p₃, hp₃, h12, h13, h23, hLeq, hp₃L, a₁, b₁, c₁, d₁, a₂, b₂, c₂, d₂, a₃, b₃, c₃, d₃,
              hsubB, hcard12, n1, m11, m12, n2, m21, m22, n3, m31, m32⟩ := hA2 L (hAoriA2 hLo)
            obtain ⟨u₁, hu₁, u₂, hu₂, u₃, hu₃, hu₁L, hu₂L, hu₃L, hlt0, hlt1⟩ := hAori_ord L hLo
            have hu12 : u₁ ≠ u₂ := fun e => Finset.disjoint_left.mp hd1X2 hu₁ (e ▸ hu₂)
            have hu13 : u₁ ≠ u₃ := fun e => Finset.disjoint_left.mp hd1X3 hu₁ (e ▸ hu₃)
            have hu23 : u₂ ≠ u₃ := fun e => Finset.disjoint_left.mp hdX23 hu₂ (e ▸ hu₃)
            have hLu : L = line[ℝ, u₂, u₃] := by rw [hLeq] at hu₂L hu₃L ⊢; exact (affineSpan_pair_eq_of_mem_of_mem_of_ne hu₂L hu₃L hu23).symm
            have hWu : W.filter (fun p => p ∈ L) = {u₁, u₂, u₃} := (Finset.eq_of_subset_of_card_le
              (triple_subset_filter (Finset.mem_sdiff.mp (hU1 hu₁)).1 (Finset.mem_sdiff.mp (hX2 hu₂)).1 (Finset.mem_sdiff.mp (hX3 hu₃)).1 hu₁L hu₂L hu₃L)
              (by rw [hc3, card_three_of_distinct hu12 hu13 hu23])).symm
            have hWp : ({p₁, p₂, p₃} : Finset ℝ²) = W.filter (fun p => p ∈ L) := Finset.eq_of_subset_of_card_le
              (triple_subset_filter (Finset.mem_sdiff.mp hp₁).1 (Finset.mem_sdiff.mp hp₂).1 (Finset.mem_sdiff.mp hp₃).1
                (by rw [hLeq]; exact left_mem_affineSpan_pair ℝ p₁ p₂) (by rw [hLeq]; exact right_mem_affineSpan_pair ℝ p₁ p₂) hp₃L)
              (by rw [hc3, card_three_of_distinct h12 h13 h23])
            obtain ⟨a₁', b₁', c₁', d₁', a₂', b₂', c₂', d₂', a₃', b₃', c₃', d₃', heq, ⟨w1a, w1b, w1c⟩, ⟨w2a, w2b, w2c⟩, ⟨w3a, w3b, w3c⟩⟩ :=
              permute_three_witnesses hu12 hu13 hu23 (hWp.trans hWu)
                (P := fun p a b c e => line[ℝ, a, b] ≠ line[ℝ, c, e] ∧ p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, e]) ⟨n1, m11, m12⟩ ⟨n2, m21, m22⟩ ⟨n3, m31, m32⟩
            exact ⟨hslope1 L (hAori hLo), u₁, hu₁, u₂, hu₂, u₃, hu₃, hLu, hu₁L, hlt0, hlt1, hWu,
              a₁', b₁', c₁', d₁', a₂', b₂', c₂', d₂', a₃', b₃', c₃', d₃',
              by rw [heq]; exact hsubB, by rw [heq]; exact hcard12, w1a, w1b, w1c, w2a, w2b, w2c, w3a, w3b, w3c⟩
        exact ⟨F, hF0, hFd.trans (le_max_left d₁ d₂), (mul_le_mul_of_nonneg_right (min_le_left c₁ c₂) (Nat.cast_nonneg W.card)).trans hFc⟩
      · have hA4_big : (3 * ρ / 32) * (W.card : ℝ) ^ 2 ≤ (A4.card : ℝ) := by linarith
        have hspan4 : ∀ L ∈ A4, ∃ a b : ℝ², L = line[ℝ, a, b] := fun L hL => by
          obtain ⟨_, p₁, _, p₂, _, _, _, _, _, _, hLeq, _⟩ := hA2 L (hAoriA2 (Finset.mem_filter.mp hL).1); exact ⟨p₁, p₂, hLeq⟩
        have hfourWB : ∀ L ∈ A4, ((W \ B).filter (fun p => p ∈ L)).card = 4 := fun L hL => by
          obtain ⟨hLo, hc4⟩ := Finset.mem_filter.mp hL; have hnoB := (hA2 L (hAoriA2 hLo)).1
          have heq : (W \ B).filter (fun p => p ∈ L) = W.filter (fun p => p ∈ L) := by
            ext p; simp only [Finset.mem_filter, Finset.mem_sdiff]
            exact ⟨fun ⟨⟨hpW, _⟩, hpL⟩ => ⟨hpW, hpL⟩, fun ⟨hpW, hpL⟩ => ⟨⟨hpW, fun hpB => hnoB p hpB hpL⟩, hpL⟩⟩
          rw [heq, hc4]
        have h12A4 : 12 * A4.card ≤ (W \ B).card * ((W \ B).card - 1) := by
          have h12L : ∀ L ∈ A4, ((W \ B).filter (fun p => p ∈ L)).offDiag.card = 12 := fun L hL => by rw [Finset.offDiag_card, hfourWB L hL]
          calc 12 * A4.card = ∑ L ∈ A4, ((W \ B).filter (fun p => p ∈ L)).offDiag.card := by rw [Finset.sum_congr rfl h12L, Finset.sum_const, smul_eq_mul, mul_comm]
            _ ≤ (W \ B).offDiag.card := sum_offDiag_on_lines_le hspan4
            _ = (W \ B).card * ((W \ B).card - 1) := by rw [Finset.offDiag_card, Nat.mul_sub_left_distrib, Nat.mul_one]
        obtain ⟨F, hF0, hFd, hFc⟩ := hN₂ W B U1 X2 X3 hWN2 h5 hBW hB12 hBC hU1 hX2 hX3 hd1X2 hd1X3 hdX23 hX2c hX3c hU1c
          A2 A4 ((Finset.filter_subset _ _).trans hAoriA2) hA2c hA4_big h12A4 (fun _ hp => pencil_four_le hspan4 hfourWB hp)
          hAX12 hAX13 hAX23 hAXU hXdeg hA2 fun L hL => by
            obtain ⟨hLo, hc4⟩ := Finset.mem_filter.mp hL
            obtain ⟨_, p₁, hp₁, p₂, hp₂, _, _, h12, _, _, hLeq, _⟩ := hA2 L (hAoriA2 hLo)
            exact ⟨mem_linesWithPointsFor_four (Finset.mem_sdiff.mp hp₁).1 (Finset.mem_sdiff.mp hp₂).1 h12 hLeq hc4,
              hfourWB L hL, hslope1 L (hAori hLo), hAori_ord L hLo⟩
        exact ⟨F, hF0, hFd.trans (le_max_right d₁ d₂), (mul_le_mul_of_nonneg_right (min_le_right c₁ c₂) (Nat.cast_nonneg W.card)).trans hFc⟩
    let Afwd := Adir.filter (fun L => ∃ u₁ ∈ U1, ∃ u₂ ∈ U2, ∃ u₃ ∈ U3, u₁ ∈ L ∧ u₂ ∈ L ∧ u₃ ∈ L ∧ u₂ 0 < u₃ 0 ∧ u₂ 1 < u₃ 1)
    let Arev := Adir.filter (fun L => ∃ u₁ ∈ U1, ∃ u₃ ∈ U3, ∃ u₂ ∈ U2, u₁ ∈ L ∧ u₃ ∈ L ∧ u₂ ∈ L ∧ u₃ 0 < u₂ 0 ∧ u₃ 1 < u₂ 1)
    have hcov_dir : Adir ⊆ Afwd ∪ Arev := fun L hL => by
      obtain ⟨⟨u₁, hu₁⟩, ⟨u₂, hu₂⟩, ⟨u₃, hu₃⟩⟩ := hA2U L (hAdir hL)
      obtain ⟨hu₁U, hu₁L⟩ := Finset.mem_filter.mp hu₁; obtain ⟨hu₂U, hu₂L⟩ := Finset.mem_filter.mp hu₂; obtain ⟨hu₃U, hu₃L⟩ := Finset.mem_filter.mp hu₃
      rcases pos_slope_order (hslope L hL) hu₂L hu₃L (fun e => Finset.disjoint_left.mp hd23 hu₂U (e ▸ hu₃U)) with ⟨h0, h1'⟩ | ⟨h0, h1'⟩
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hL, u₁, hu₁U, u₂, hu₂U, u₃, hu₃U, hu₁L, hu₂L, hu₃L, h0, h1'⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hL, u₁, hu₁U, u₃, hu₃U, u₂, hu₂U, hu₁L, hu₃L, hu₂L, h0, h1'⟩)
    have hsum_dir : (Adir.card : ℝ) ≤ (Afwd.card : ℝ) + (Arev.card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hcov_dir).trans (Finset.card_union_le Afwd Arev)
    by_cases hfwd : (3 * ρ / 16) * (W.card : ℝ) ^ 2 ≤ (Afwd.card : ℝ)
    · exact run_ori U2 U3 Afwd hU2 hU3 hd12 hd13 hd23 hU2c hU3c hA12 hA13 hA23 hA2U hdeg (Finset.filter_subset _ _) hfwd fun _ hL => (Finset.mem_filter.mp hL).2
    · exact run_ori U3 U2 Arev hU3 hU2 hd13 hd12 hd23.symm hU3c hU2c hA13 hA12 (by rw [mul_comm]; exact hA23)
        (fun L hL => ⟨(hA2U L hL).1, (hA2U L hL).2.2, (hA2U L hL).2.1⟩) (fun p hp => hdeg p (by simp only [Finset.mem_union] at hp ⊢; tauto))
        (Finset.filter_subset _ _) (by linarith) fun _ hL => (Finset.mem_filter.mp hL).2
  · refine ⟨1, 1, zero_lt_one, 1, ?_⟩
    intro W B _ _ _ hW h5 hBW hB12 hBC _ _ _ _ _ _ _ _ _ A2 _ _ hA2c _ _ _ _ _ _ _ hA2
    exact False.elim (hthresh (strict_anchor_density (lt_of_lt_of_le zero_lt_one hW) hB12 hBW h5 hBC hA2c hA2))

end OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R3_H2_R2_H3_R1_H2_R1_H1_R1
