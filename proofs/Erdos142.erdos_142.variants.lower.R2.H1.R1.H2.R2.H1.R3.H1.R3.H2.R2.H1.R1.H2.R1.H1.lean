import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R3_H2_R2_H1_R1_H2_R1

-- Step Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1.R3.H1.R3.H2.R2.H1.R1.H2.R1.H1: hypothesis H1 of reduction Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1.R3.H1.R3.H2.R2.H1.R1.H2.R1
-- Credit: @josusanmartin
-- Repeatedly delete a point whose 3-APs are all blocked by at most t points; the deleted set X has at most 6t|X| 3-APs, and greedy max-degree deletion to 2R points followed by deleting one point per remaining AP yields an AP-free set, so rothNumber at most R forces |X|^2 at most 32 R^2 (1+3t).

open Finset

def oma_ap (X : Finset ℕ) : Finset (ℕ × ℕ) :=
  (X ×ˢ X).filter (fun q => q.1 < q.2 ∧ 2 * q.2 - q.1 ∈ X)

lemma oma_mem_ap {X : Finset ℕ} {q : ℕ × ℕ} :
    q ∈ oma_ap X ↔ q.1 ∈ X ∧ q.2 ∈ X ∧ q.1 < q.2 ∧ 2 * q.2 - q.1 ∈ X := by
  unfold oma_ap
  simp only [Finset.mem_filter, Finset.mem_product]
  tauto

lemma oma_ap_mono {X Y : Finset ℕ} (h : X ⊆ Y) : oma_ap X ⊆ oma_ap Y := by
  intro q hq
  rw [oma_mem_ap] at hq ⊢
  exact ⟨h hq.1, h hq.2.1, hq.2.2.1, h hq.2.2.2⟩

lemma oma_free_of_empty (Z : Finset ℕ) (h : oma_ap Z = ∅) : ThreeAPFree (Z : Set ℕ) := by
  intro a ha b hb c hc habc
  simp only [Finset.mem_coe] at ha hb hc
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have : (a, b) ∈ oma_ap Z := by
      rw [oma_mem_ap]
      refine ⟨ha, hb, hlt, ?_⟩
      have : 2 * b - a = c := by omega
      rw [this]; exact hc
    rw [h] at this; simp at this
  · have : (c, b) ∈ oma_ap Z := by
      rw [oma_mem_ap]
      refine ⟨hc, hb, by omega, ?_⟩
      have : 2 * b - c = a := by omega
      rw [this]; exact ha
    rw [h] at this; simp at this

lemma oma_extract : ∀ n : ℕ, ∀ Z : Finset ℕ, (oma_ap Z).card ≤ n →
    ∃ W ⊆ Z, ThreeAPFree (W : Set ℕ) ∧ Z.card ≤ W.card + (oma_ap Z).card := by
  intro n
  induction n with
  | zero =>
    intro Z hZ
    have h0 : oma_ap Z = ∅ := Finset.card_eq_zero.mp (by omega)
    exact ⟨Z, subset_refl _, oma_free_of_empty Z h0, by omega⟩
  | succ n ih =>
    intro Z hZ
    by_cases h0 : oma_ap Z = ∅
    · exact ⟨Z, subset_refl _, oma_free_of_empty Z h0, by omega⟩
    obtain ⟨q, hq⟩ := Finset.nonempty_iff_ne_empty.mpr h0
    have hq' := oma_mem_ap.mp hq
    have hsub : oma_ap (Z.erase q.1) ⊆ (oma_ap Z).erase q := by
      intro r hr
      have hr' := oma_mem_ap.mp hr
      rw [Finset.mem_erase]
      refine ⟨?_, oma_ap_mono (Finset.erase_subset _ _) hr⟩
      intro hrq
      rw [hrq] at hr'
      simp at hr'
    have hc1 := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hq] at hc1
    obtain ⟨W, hW, hfree, hcard⟩ := ih (Z.erase q.1) (by omega)
    have hpos : 0 < (oma_ap Z).card := Finset.card_pos.mpr ⟨q, hq⟩
    have he := Finset.card_erase_of_mem hq'.1
    have hZpos : 0 < Z.card := Finset.card_pos.mpr ⟨q.1, hq'.1⟩
    exact ⟨W, hW.trans (Finset.erase_subset _ _), hfree, by omega⟩

lemma oma_six (a b x f : ℕ) (hab : a < b) (hxf : x ≠ f) (hx : x = a ∨ x = b ∨ x = 2 * b - a)
    (hf : f = a ∨ f = b ∨ f = 2 * b - a) : (a, b) ∈
    ({(x, f), (f, x), (x, (x + f) / 2), (f, (x + f) / 2), (2 * x - f, x), (2 * f - x, f)} :
      Finset (ℕ × ℕ)) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  rcases hx with rfl | rfl | rfl <;> rcases hf with rfl | rfl | rfl
  · exact absurd rfl hxf
  · left; exact ⟨rfl, rfl⟩
  · right; right; left; omega
  · right; left; exact ⟨rfl, rfl⟩
  · exact absurd rfl hxf
  · right; right; right; right; left; omega
  · right; right; right; left; omega
  · right; right; right; right; right; omega
  · exact absurd rfl hxf

lemma oma_remove (t : ℕ) : ∀ n : ℕ, ∀ A : Finset ℕ, A.card ≤ n → ∃ U ⊆ A,
    (∀ x∈U, ∀ F : Finset ℕ, x∉F → F.card ≤ t →
      ∃ a d : ℕ, 0 < d ∧ a∈U\F ∧ a+d∈U\F ∧ a+2*d∈U\F ∧ (a=x ∨ a+d=x ∨ a+2*d=x)) ∧
    (oma_ap (A \ U)).card ≤ 6 * t * (A \ U).card := by
  intro n
  induction n with
  | zero =>
    intro A hA
    have : A = ∅ := Finset.card_eq_zero.mp (by omega)
    subst this
    refine ⟨∅, subset_refl _, ?_, ?_⟩
    · intro x hx; simp at hx
    · simp [oma_ap]
  | succ n ih =>
    intro A hA
    by_cases hR : ∀ x∈A, ∀ F : Finset ℕ, x∉F → F.card ≤ t →
      ∃ a d : ℕ, 0 < d ∧ a∈A\F ∧ a+d∈A\F ∧ a+2*d∈A\F ∧ (a=x ∨ a+d=x ∨ a+2*d=x)
    · refine ⟨A, subset_refl _, hR, ?_⟩
      simp [oma_ap]
    simp only [not_forall] at hR
    obtain ⟨x, hx, F, hxF, hF, hno⟩ := hR
    have hcard : (A.erase x).card ≤ n := by
      rw [Finset.card_erase_of_mem hx]; omega
    obtain ⟨U, hU, hRU, hE⟩ := ih (A.erase x) hcard
    refine ⟨U, hU.trans (Finset.erase_subset _ _), hRU, ?_⟩
    have hxU : x ∉ U := fun h => by simpa using hU h
    set Y := A.erase x \ U with hY
    have hxY : x ∉ Y := by simp [hY]
    have hAU : A \ U = insert x Y := by
      ext z
      simp only [hY, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro ⟨h1, h2⟩
        by_cases hz : z = x
        · exact Or.inl hz
        · exact Or.inr ⟨⟨hz, h1⟩, h2⟩
      · rintro (rfl | ⟨⟨_, h1⟩, h2⟩)
        · exact ⟨hx, hxU⟩
        · exact ⟨h1, h2⟩
    have hYA : insert x Y ⊆ A := by
      rw [← hAU]; exact Finset.sdiff_subset
    rw [hAU, Finset.card_insert_of_notMem hxY]
    have hsub : oma_ap (insert x Y) ⊆ oma_ap Y ∪ F.biUnion (fun f =>
        ({(x, f), (f, x), (x, (x + f) / 2), (f, (x + f) / 2), (2 * x - f, x), (2 * f - x, f)} :
          Finset (ℕ × ℕ))) := by
      intro q hq
      obtain ⟨a, b⟩ := q
      have hq' := oma_mem_ap.mp hq
      simp only at hq'
      obtain ⟨ha, hb, hab, hc⟩ := hq'
      by_cases hin : (a, b) ∈ oma_ap Y
      · exact Finset.mem_union_left _ hin
      apply Finset.mem_union_right
      have hxin : a = x ∨ b = x ∨ 2 * b - a = x := by
        by_contra hcon
        push_neg at hcon
        apply hin
        rw [oma_mem_ap]
        simp only [Finset.mem_insert] at ha hb hc
        refine ⟨?_, ?_, hab, ?_⟩
        · rcases ha with h | h
          · exact absurd h hcon.1
          · exact h
        · rcases hb with h | h
          · exact absurd h hcon.2.1
          · exact h
        · rcases hc with h | h
          · exact absurd h hcon.2.2
          · exact h
      have haA := hYA ha
      have hbA := hYA hb
      have hcA := hYA hc
      have hf : a ∈ F ∨ b ∈ F ∨ 2 * b - a ∈ F := by
        by_contra hcon
        push_neg at hcon
        apply hno
        refine ⟨a, b - a, by omega, ?_, ?_, ?_, ?_⟩
        · exact Finset.mem_sdiff.mpr ⟨haA, hcon.1⟩
        · have e : a + (b - a) = b := by omega
          rw [e]; exact Finset.mem_sdiff.mpr ⟨hbA, hcon.2.1⟩
        · have e : a + 2 * (b - a) = 2 * b - a := by omega
          rw [e]; exact Finset.mem_sdiff.mpr ⟨hcA, hcon.2.2⟩
        · omega
      rw [Finset.mem_biUnion]
      have key : ∀ f ∈ F, (f = a ∨ f = b ∨ f = 2 * b - a) → ∃ g ∈ F, (a, b) ∈
          ({(x, g), (g, x), (x, (x + g) / 2), (g, (x + g) / 2), (2 * x - g, x), (2 * g - x, g)} :
            Finset (ℕ × ℕ)) := by
        intro f hfF hfe
        have hfx : f ≠ x := fun h => hxF (h ▸ hfF)
        refine ⟨f, hfF, ?_⟩
        exact oma_six a b x f hab hfx.symm (by rcases hxin with h | h | h <;> omega) hfe
      rcases hf with h | h | h
      · exact key a h (Or.inl rfl)
      · exact key b h (Or.inr (Or.inl rfl))
      · exact key _ h (Or.inr (Or.inr rfl))
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_union_le (oma_ap Y) (F.biUnion (fun f =>
        ({(x, f), (f, x), (x, (x + f) / 2), (f, (x + f) / 2), (2 * x - f, x), (2 * f - x, f)} :
          Finset (ℕ × ℕ))))
    have h3 := Finset.card_biUnion_le (s := F) (t := fun f =>
        ({(x, f), (f, x), (x, (x + f) / 2), (f, (x + f) / 2), (2 * x - f, x), (2 * f - x, f)} :
          Finset (ℕ × ℕ)))
    have h4 : ∑ f ∈ F, (({(x, f), (f, x), (x, (x + f) / 2), (f, (x + f) / 2), (2 * x - f, x),
        (2 * f - x, f)} : Finset (ℕ × ℕ))).card ≤ ∑ f ∈ F, 6 :=
      Finset.sum_le_sum (fun f _ => Finset.card_le_six)
    rw [Finset.sum_const, smul_eq_mul] at h4
    have h5 : F.card * 6 ≤ 6 * t := by omega
    have h6 : 6 * t * Y.card + 6 * t ≤ 6 * t * (Y.card + 1) := by ring_nf; omega
    omega

lemma oma_maxdeg (Z : Finset ℕ) (hZ : Z.Nonempty) : ∃ x ∈ Z, 3 * (oma_ap Z).card ≤
    Z.card * ((oma_ap Z).filter (fun q => q.1 = x ∨ q.2 = x ∨ 2 * q.2 - q.1 = x)).card := by
  have hsum : 3 * (oma_ap Z).card ≤
      ∑ x ∈ Z, ((oma_ap Z).filter (fun q => q.1 = x ∨ q.2 = x ∨ 2 * q.2 - q.1 = x)).card := by
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_le_sum
    intro q hq
    rw [← Finset.card_filter]
    have hq' := oma_mem_ap.mp hq
    have hsub : ({q.1, q.2, 2 * q.2 - q.1} : Finset ℕ) ⊆
        Z.filter (fun x => q.1 = x ∨ q.2 = x ∨ 2 * q.2 - q.1 = x) := by
      intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rw [Finset.mem_filter]
      rcases hy with rfl | rfl | rfl
      · exact ⟨hq'.1, Or.inl rfl⟩
      · exact ⟨hq'.2.1, Or.inr (Or.inl rfl)⟩
      · exact ⟨hq'.2.2.2, Or.inr (Or.inr rfl)⟩
    have h3 : ({q.1, q.2, 2 * q.2 - q.1} : Finset ℕ).card = 3 :=
      Finset.card_eq_three.mpr ⟨_, _, _, by omega, by omega, by omega, rfl⟩
    rw [← h3]
    exact Finset.card_le_card hsub
  obtain ⟨x0, hx0, hmax⟩ := Finset.exists_max_image Z
    (fun x => ((oma_ap Z).filter (fun q => q.1 = x ∨ q.2 = x ∨ 2 * q.2 - q.1 = x)).card) hZ
  refine ⟨x0, hx0, hsum.trans ?_⟩
  calc ∑ x ∈ Z, ((oma_ap Z).filter (fun q => q.1 = x ∨ q.2 = x ∨ 2 * q.2 - q.1 = x)).card
      ≤ ∑ x ∈ Z, ((oma_ap Z).filter (fun q => q.1 = x0 ∨ q.2 = x0 ∨ 2 * q.2 - q.1 = x0)).card :=
        Finset.sum_le_sum hmax
    _ = _ := by rw [Finset.sum_const, smul_eq_mul]

lemma oma_erase_ap (Z : Finset ℕ) (x : ℕ) : (oma_ap (Z.erase x)).card +
    ((oma_ap Z).filter (fun q => q.1 = x ∨ q.2 = x ∨ 2 * q.2 - q.1 = x)).card ≤
    (oma_ap Z).card := by
  have hsub : oma_ap (Z.erase x) ⊆
      (oma_ap Z).filter (fun q => ¬ (q.1 = x ∨ q.2 = x ∨ 2 * q.2 - q.1 = x)) := by
    intro q hq
    have hq' := oma_mem_ap.mp hq
    rw [Finset.mem_filter]
    refine ⟨oma_ap_mono (Finset.erase_subset _ _) hq, ?_⟩
    simp only [Finset.mem_erase] at hq'
    omega
  have h := Finset.card_filter_add_card_filter_not (s := oma_ap Z)
    (fun q => q.1 = x ∨ q.2 = x ∨ 2 * q.2 - q.1 = x)
  have h2 := Finset.card_le_card hsub
  omega

lemma oma_descent (s : ℕ) : ∀ k : ℕ, ∀ Z : Finset ℕ, Z.card = s + 3 + k → ∃ W ⊆ Z,
    W.card = s + 3 ∧ (oma_ap W).card * ((s + 3 + k) * (s + 2 + k) * (s + 1 + k)) ≤
    (oma_ap Z).card * ((s + 3) * (s + 2) * (s + 1)) := by
  intro k
  induction k with
  | zero =>
    intro Z hZ
    exact ⟨Z, subset_refl _, hZ, le_refl _⟩
  | succ k ih =>
    intro Z hZ
    have hne : Z.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨x, hx, hdeg⟩ := oma_maxdeg Z hne
    have hc : (Z.erase x).card = s + 3 + k := by
      rw [Finset.card_erase_of_mem hx]; omega
    obtain ⟨W, hW, hWc, hWE⟩ := ih (Z.erase x) hc
    refine ⟨W, hW.trans (Finset.erase_subset _ _), hWc, ?_⟩
    have he := oma_erase_ap Z x
    rw [hZ] at hdeg
    set E := (oma_ap Z).card
    set E1 := (oma_ap (Z.erase x)).card
    set D := ((oma_ap Z).filter (fun q => q.1 = x ∨ q.2 = x ∨ 2 * q.2 - q.1 = x)).card
    set E' := (oma_ap W).card
    set Q := (s + 3) * (s + 2) * (s + 1)
    have h1 : E1 * (s + 3 + (k + 1)) ≤ E * (s + 1 + k) := by nlinarith
    have h2 : E' * ((s + 3 + (k + 1)) * (s + 2 + (k + 1)) * (s + 1 + (k + 1))) * (s + 1 + k) ≤
        E * Q * (s + 1 + k) := by
      calc E' * ((s + 3 + (k + 1)) * (s + 2 + (k + 1)) * (s + 1 + (k + 1))) * (s + 1 + k)
          = (E' * ((s + 3 + k) * (s + 2 + k) * (s + 1 + k))) * (s + 3 + (k + 1)) := by ring
        _ ≤ (E1 * Q) * (s + 3 + (k + 1)) := Nat.mul_le_mul_right _ hWE
        _ = (E1 * (s + 3 + (k + 1))) * Q := by ring
        _ ≤ (E * (s + 1 + k)) * Q := Nat.mul_le_mul_right _ h1
        _ = E * Q * (s + 1 + k) := by ring
    exact Nat.le_of_mul_le_mul_right h2 (by omega)

theorem oma_rooted_main (N R : ℕ) (A : Finset ℕ) (hA : A ⊆ range N) (hR : rothNumberNat N ≤ R)
    (hR2 : 2 ≤ R) (t : ℕ) : ∃ U⊆A, A.card ≤ U.card+Nat.sqrt (32*R^2*(1+3*t)) ∧
    (∀ x∈U, ∀ F : Finset ℕ, x∉F → F.card ≤ t →
      ∃ a d : ℕ, 0 < d ∧ a∈U\F ∧ a+d∈U\F ∧ a+2*d∈U\F ∧ (a=x ∨ a+d=x ∨ a+2*d=x)) := by
  obtain ⟨U, hU, hRU, hE⟩ := oma_remove t A.card A le_rfl
  refine ⟨U, hU, ?_, hRU⟩
  have hAc := Finset.card_sdiff_add_card_eq_card hU
  set X := A \ U with hX
  suffices hm : X.card ≤ Nat.sqrt (32*R^2*(1+3*t)) by omega
  rw [Nat.le_sqrt]
  by_contra hcon
  push_neg at hcon
  set m := X.card with hmdef
  have hm2 : 2 * R ≤ m := by
    by_contra h
    push_neg at h
    have : m * m ≤ (2 * R) * (2 * R) := Nat.mul_le_mul h.le h.le
    nlinarith
  obtain ⟨s, hs⟩ : ∃ s, 2 * R = s + 3 := ⟨2 * R - 3, by omega⟩
  obtain ⟨k, hk⟩ : ∃ k, m = s + 3 + k := ⟨m - (s + 3), by omega⟩
  obtain ⟨W, hWX, hWc, hWE⟩ := oma_descent s k X (by omega)
  obtain ⟨W', hW', hfree, hW'c⟩ := oma_extract _ W le_rfl
  have hroth : W'.card ≤ rothNumberNat N := by
    apply ThreeAPFree.le_rothNumberNat W' hfree _ rfl
    intro x hx
    exact Finset.mem_range.mp (hA (Finset.sdiff_subset (hWX (hW' hx))))
  have hEW : R ≤ (oma_ap W).card := by omega
  have hQ : (s + 3) * (s + 2) * (s + 1) ≤ (2 * R) * (2 * R) * (2 * R) := by
    rw [hs]; apply Nat.mul_le_mul; apply Nat.mul_le_mul <;> omega
    omega
  have hchain : R * ((s + 3 + k) * (s + 2 + k) * (s + 1 + k)) ≤
      (6 * t * m) * ((2 * R) * (2 * R) * (2 * R)) := by
    calc R * ((s + 3 + k) * (s + 2 + k) * (s + 1 + k))
        ≤ (oma_ap W).card * ((s + 3 + k) * (s + 2 + k) * (s + 1 + k)) :=
          Nat.mul_le_mul_right _ hEW
      _ ≤ (oma_ap X).card * ((s + 3) * (s + 2) * (s + 1)) := hWE
      _ ≤ (6 * t * m) * ((2 * R) * (2 * R) * (2 * R)) := Nat.mul_le_mul hE hQ
  rw [← hk] at hchain
  have hc2 : R * m * ((s + 2 + k) * (s + 1 + k)) ≤ R * m * (48 * t * R * R) := by
    have e1 : R * (m * (s + 2 + k) * (s + 1 + k)) = R * m * ((s + 2 + k) * (s + 1 + k)) := by ring
    have e2 : 6 * t * m * (2 * R * (2 * R) * (2 * R)) = R * m * (48 * t * R * R) := by ring
    rw [← e1, ← e2]; exact hchain
  have hRm : 0 < R * m := Nat.mul_pos (by omega) (by omega)
  have hc3 := Nat.le_of_mul_le_mul_left hc2 hRm
  have hm' : m * m > 32 * R ^ 2 * (1 + 3 * t) := hcon
  rw [hk] at hm'
  nlinarith

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R3_H2_R2_H1_R1_H2_R1.H1 := by
  intro N R A hA hR hR2 t
  exact oma_rooted_main N R A hA hR hR2 t
