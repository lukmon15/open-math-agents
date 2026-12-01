import OMAReductions.R_Erdos101_erdos_101_R10_H2_R1_H3_R2
import Mathlib
namespace OMAProof78022H2
open EuclideanGeometry
open scoped Classical
lemma hr_le {H : Finset ℝ} {hr : ℝ → ℕ} (hhr : ∀ t, hr t = (H.filter (· < t)).card)
    {t t' : ℝ} (h : t' ≤ t) : hr t' ≤ hr t := by
  rw [hhr, hhr]
  apply Finset.card_le_card
  intro x hx
  simp only [Finset.mem_filter] at hx ⊢
  exact ⟨hx.1, lt_of_lt_of_le hx.2 h⟩

lemma hr_lt {H : Finset ℝ} {hr : ℝ → ℕ} (hhr : ∀ t, hr t = (H.filter (· < t)).card)
    {t t' : ℝ} (h : t < t') (ht : t ∈ H) : hr t < hr t' := by
  rw [hhr, hhr]
  apply Finset.card_lt_card
  refine ⟨?_, ?_⟩
  · intro x hx
    simp only [Finset.mem_filter] at hx ⊢
    exact ⟨hx.1, hx.2.trans h⟩
  · intro hsub
    have := hsub (Finset.mem_filter.mpr ⟨ht, h⟩)
    simp at this

lemma hr_bound {H : Finset ℝ} {hr : ℝ → ℕ} (hhr : ∀ t, hr t = (H.filter (· < t)).card)
    {t : ℝ} (ht : t ∈ H) : hr t < H.card := by
  rw [hhr]
  apply Finset.card_lt_card
  refine ⟨Finset.filter_subset _ _, fun hsub => ?_⟩
  have := hsub ht
  simp at this

lemma band_sep {H : Finset ℝ} {hr : ℝ → ℕ} (hhr : ∀ t, hr t = (H.filter (· < t)).card)
    (m : ℕ) {t t' : ℝ} (h : hr t / m < hr t' / m) : t < t' := by
  by_contra h'
  push Not at h'
  have := Nat.div_le_div_right (c := m) (hr_le hhr h')
  omega

lemma band_card {H : Finset ℝ} {hr : ℝ → ℕ} (hhr : ∀ t, hr t = (H.filter (· < t)).card)
    {m : ℕ} (hm : 0 < m) (k : ℕ) : (H.filter (fun t => hr t / m = k)).card ≤ m := by
  have h1 : (H.filter (fun t => hr t / m = k)).card ≤ (Finset.Ico (k * m) (k * m + m)).card := by
    apply Finset.card_le_card_of_injOn hr
    · intro t ht
      have hk := (Finset.mem_filter.mp (Finset.mem_coe.mp ht)).2
      have a1 : k * m ≤ hr t := (Nat.le_div_iff_mul_le hm).mp hk.ge
      have a2 : hr t < (k + 1) * m := (Nat.div_lt_iff_lt_mul hm).mp (by omega)
      rw [Finset.mem_coe, Finset.mem_Ico]
      constructor
      · exact a1
      · rw [add_mul, one_mul] at a2; exact a2
    · intro t ht t' ht' he
      have ht1 := (Finset.mem_filter.mp (Finset.mem_coe.mp ht)).1
      have ht1' := (Finset.mem_filter.mp (Finset.mem_coe.mp ht')).1
      rcases lt_trichotomy t t' with h | h | h
      · exact absurd he (hr_lt hhr h ht1).ne
      · exact h
      · exact absurd he (hr_lt hhr h ht1').ne'
  rw [Nat.card_Ico] at h1
  omega

theorem main : OMA.R_Erdos101_erdos_101_R10_H2_R1_H3_R2.H2 := by
  intro ε hε
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = ⌈4 / ε⌉₊ := ⟨_, rfl⟩
  obtain ⟨Pc, hPcdef⟩ : ∃ Pc : ℕ, Pc = 2 ^ (K + 1) := ⟨_, rfl⟩
  have hPc : (0 : ℝ) < (Pc : ℝ) := by rw [hPcdef]; positivity
  refine ⟨ε / (2 * (Pc : ℝ)), div_pos hε (mul_pos two_pos hPc), ⌈8 / ε⌉₊ + 1, ?_⟩
  intro S L hM hinjS hL4 hLbig
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = S.card := ⟨_, rfl⟩
  rw [← hn] at hM hLbig ⊢
  have hnR : 8 / ε + 1 ≤ (n : ℝ) := by
    have h1 : ((⌈8 / ε⌉₊ + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hM
    push_cast at h1
    linarith [Nat.le_ceil (8 / ε)]
  have hεn : 8 < ε * n := by
    have h1 : ε * (8 / ε + 1) ≤ ε * n := mul_le_mul_of_nonneg_left hnR hε.le
    have e : ε * (8 / ε + 1) = 8 + ε := by field_simp
    linarith
  have hn0 : (0 : ℝ) < n := by
    by_contra h; push Not at h
    have : ε * n ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hε.le h
    linarith
  obtain ⟨B, hB⟩ : ∃ B : ℝ × ℝ → Finset (ℝ × ℝ), ∀ e, B e = S.filter (fun p => p.2 = e.1 * p.1 + e.2) :=
    ⟨_, fun _ => rfl⟩
  have hBS : ∀ e, B e ⊆ S := fun e => by rw [hB]; exact Finset.filter_subset _ _
  have hBuniq : ∀ e f p q, p ∈ B e → q ∈ B e → p ∈ B f → q ∈ B f → p = q ∨ e = f := by
    intro e f p q hpe hqe hpf hqf
    rw [hB] at hpe hqe hpf hqf
    obtain ⟨hpS, h1⟩ := Finset.mem_filter.mp hpe
    obtain ⟨hqS, h2⟩ := Finset.mem_filter.mp hqe
    obtain ⟨-, h3⟩ := Finset.mem_filter.mp hpf
    obtain ⟨-, h4⟩ := Finset.mem_filter.mp hqf
    by_cases hpq : p = q
    · exact Or.inl hpq
    · right
      have hx : p.1 - q.1 ≠ 0 := sub_ne_zero.mpr (fun h => hpq (hinjS hpS hqS h))
      have hs1 : e.1 * (p.1 - q.1) = f.1 * (p.1 - q.1) := by linarith
      have hs : e.1 = f.1 := mul_right_cancel₀ hx hs1
      have hi : e.2 = f.2 := by rw [hs] at h1; linarith
      exact Prod.ext hs hi
  have hfinj : ∀ p ∈ S, ∀ q ∈ S, p.1 = q.1 → p = q := fun p hp q hq h => hinjS hp hq h
  -- buckets
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = ⌊ε * n / 2⌋₊ := ⟨_, rfl⟩
  have hεn0 : 0 ≤ ε * (n : ℝ) / 2 := div_nonneg (mul_nonneg hε.le hn0.le) (by norm_num)
  have hm1 : (m : ℝ) ≤ ε * n / 2 := by rw [hm]; exact Nat.floor_le hεn0
  have hm2 : ε * n / 2 - 1 < (m : ℝ) := by rw [hm]; exact Nat.sub_one_lt_floor _
  have hm2' : ε * n / 4 < (m : ℝ) := by linarith
  have hmpos : 0 < m := by
    have : (0 : ℝ) < m := by linarith
    exact_mod_cast this
  have hKm : n ≤ K * m := by
    have h1 : 4 / ε ≤ (K : ℝ) := by rw [hK]; exact Nat.le_ceil _
    have h2 : (4 / ε) * (ε * n / 4) ≤ (K : ℝ) * m :=
      mul_le_mul h1 hm2'.le (div_nonneg (mul_nonneg hε.le hn0.le) (by norm_num)) (Nat.cast_nonneg _)
    have e : (4 / ε) * (ε * n / 4) = n := by field_simp
    have : (n : ℝ) ≤ K * m := by linarith
    exact_mod_cast this
  obtain ⟨Ht, hHt⟩ : ∃ Ht : Finset ℝ, Ht = S.image Prod.fst := ⟨_, rfl⟩
  obtain ⟨hr, hhr⟩ : ∃ hr : ℝ → ℕ, ∀ t, hr t = (Ht.filter (· < t)).card := ⟨_, fun _ => rfl⟩
  obtain ⟨bk, hbk⟩ : ∃ bk : ℝ × ℝ → ℕ, ∀ p, bk p = hr p.1 / m := ⟨_, fun _ => rfl⟩
  have hbkK : ∀ p ∈ S, bk p ≤ K := by
    intro p hp
    have h1 : p.1 ∈ Ht := by rw [hHt]; exact Finset.mem_image_of_mem _ hp
    have h2 := hr_bound hhr h1
    have h3 : Ht.card ≤ n := by rw [hHt, hn]; exact Finset.card_image_le
    rw [hbk]
    calc hr p.1 / m ≤ n / m := Nat.div_le_div_right (by omega)
      _ ≤ K := Nat.div_le_of_le_mul (by rw [mul_comm]; exact hKm)
  have hsep : ∀ p q : ℝ × ℝ, bk p < bk q → p.1 < q.1 := by
    intro p q h
    rw [hbk, hbk] at h
    exact band_sep hhr m h
  have hbkcard : ∀ k, (S.filter (fun p => bk p = k)).card ≤ m := by
    intro k
    refine le_trans ?_ (band_card hhr hmpos k)
    apply Finset.card_le_card_of_injOn Prod.fst
    · intro p hp
      obtain ⟨hpW, hpk⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hp)
      rw [Finset.mem_coe, Finset.mem_filter, hHt]
      exact ⟨Finset.mem_image_of_mem _ hpW, by rw [← hbk]; exact hpk⟩
    · intro p hp q hq h
      exact hfinj p (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).1 q
        (Finset.mem_filter.mp (Finset.mem_coe.mp hq)).1 h
  -- same-bucket pairs
  set P2 := (S ×ˢ S).filter (fun pq => pq.1 ≠ pq.2 ∧ bk pq.1 = bk pq.2) with hP2
  have hP2card : P2.card ≤ n * m := by
    have hmaps : ∀ pq ∈ P2, pq.1 ∈ S := fun pq h =>
      (Finset.mem_product.mp (Finset.mem_filter.mp h).1).1
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    calc ∑ p ∈ S, (P2.filter (fun pq => pq.1 = p)).card ≤ ∑ _p ∈ S, m := by
          apply Finset.sum_le_sum
          intro p hp
          refine le_trans ?_ (hbkcard (bk p))
          apply Finset.card_le_card_of_injOn Prod.snd
          · intro pq h
            obtain ⟨h1, h2⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp h)
            obtain ⟨h3, -, h4⟩ := Finset.mem_filter.mp h1
            rw [Finset.mem_coe, Finset.mem_filter]
            exact ⟨(Finset.mem_product.mp h3).2, by rw [← h4, h2]⟩
          · intro x hx y hy hxy
            have hx2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
            have hy2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).2
            exact Prod.ext (hx2.trans hy2.symm) hxy
      _ = n * m := by rw [Finset.sum_const, smul_eq_mul, hn]
  -- lines with two points in a bucket are charged to such a pair
  set Lb := L.filter (fun e => ∃ p ∈ B e, ∃ q ∈ B e, p ≠ q ∧ bk p = bk q) with hLb
  set Lg := L.filter (fun e => ¬ ∃ p ∈ B e, ∃ q ∈ B e, p ≠ q ∧ bk p = bk q) with hLg
  have hLbg : Lb.card + Lg.card = L.card := Finset.card_filter_add_card_filter_not _
  have hLb_le : Lb.card ≤ P2.card := by
    have hex : ∀ e ∈ Lb, ∃ pq, pq ∈ P2 ∧ pq.1 ∈ B e ∧ pq.2 ∈ B e := by
      intro e he
      obtain ⟨-, p, hp, q, hq, hpq, hb⟩ := Finset.mem_filter.mp he
      exact ⟨(p, q), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hBS e hp, hBS e hq⟩, hpq, hb⟩, hp, hq⟩
    choose! w hw1 hw2 hw3 using hex
    apply Finset.card_le_card_of_injOn w
    · intro e he
      exact Finset.mem_coe.mpr (hw1 e (Finset.mem_coe.mp he))
    · intro e he f hf hef
      have he' := Finset.mem_coe.mp he
      have hf' := Finset.mem_coe.mp hf
      have a1 : (w e).1 ∈ B f := by rw [hef]; exact hw2 f hf'
      have a2 : (w e).2 ∈ B f := by rw [hef]; exact hw3 f hf'
      rcases hBuniq e f (w e).1 (w e).2 (hw2 e he') (hw3 e he') a1 a2 with h | h
      · exact absurd h (Finset.mem_filter.mp (hw1 e he')).2.1
      · exact h
  have hLgR : ε * (n : ℝ) ^ 2 / 2 ≤ Lg.card := by
    have h1 : (P2.card : ℝ) ≤ n * m := by exact_mod_cast hP2card
    have h2 : (n : ℝ) * m ≤ n * (ε * n / 2) := mul_le_mul_of_nonneg_left hm1 hn0.le
    have h3 : (Lb.card : ℝ) ≤ P2.card := by exact_mod_cast hLb_le
    have h4 : (Lb.card : ℝ) + Lg.card = L.card := by exact_mod_cast hLbg
    have e : (n : ℝ) * (ε * n / 2) = ε * (n : ℝ) ^ 2 / 2 := by ring
    linarith
  -- pigeonhole on the buckets met
  obtain ⟨BL, hBL⟩ : ∃ BL : ℝ × ℝ → Finset ℕ, ∀ e, BL e = (B e).image bk := ⟨_, fun _ => rfl⟩
  have hmaps : ∀ e ∈ Lg, BL e ∈ (Finset.range (K + 1)).powerset := by
    intro e he
    rw [Finset.mem_powerset, hBL]
    intro b hb
    obtain ⟨p, hp, hpb⟩ := Finset.mem_image.mp hb
    rw [← hpb]
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hbkK p (hBS e hp)))
  have htne : ((Finset.range (K + 1)).powerset).Nonempty := ⟨∅, Finset.empty_mem_powerset _⟩
  have hpcard : ((Finset.range (K + 1)).powerset).card = Pc := by
    rw [Finset.card_powerset, Finset.card_range, hPcdef]
  obtain ⟨B0, -, hB0⟩ := Finset.exists_le_card_fiber_of_nsmul_le_card_of_maps_to hmaps htne
    (b := (Lg.card : ℝ) / Pc) (by rw [nsmul_eq_mul, hpcard, mul_div_cancel₀ _ hPc.ne'])
  set V := Lg.filter (fun e => BL e = B0) with hV
  have hVbig : ε / (2 * (Pc : ℝ)) * (n : ℝ) ^ 2 ≤ V.card := by
    have e : ε / (2 * (Pc : ℝ)) * (n : ℝ) ^ 2 = (ε * (n : ℝ) ^ 2 / 2) / Pc := by ring
    rw [e]
    exact ((div_le_div_iff_of_pos_right hPc).mpr hLgR).trans hB0
  have hVpos : 0 < V.card := by
    have h1 : (0 : ℝ) < ε / (2 * (Pc : ℝ)) * (n : ℝ) ^ 2 :=
      mul_pos (div_pos hε (mul_pos two_pos hPc)) (by positivity)
    have : (0 : ℝ) < V.card := lt_of_lt_of_le h1 hVbig
    exact_mod_cast this
  obtain ⟨e0, he0⟩ := Finset.card_pos.mp hVpos
  have hVmem : ∀ e ∈ V, e ∈ L ∧ (¬ ∃ p ∈ B e, ∃ q ∈ B e, p ≠ q ∧ bk p = bk q) ∧ BL e = B0 := by
    intro e he
    obtain ⟨heg, hpat⟩ := Finset.mem_filter.mp he
    obtain ⟨heL, hgood⟩ := Finset.mem_filter.mp heg
    exact ⟨heL, hgood, hpat⟩
  obtain ⟨he0L, he0g, he0B⟩ := hVmem e0 he0
  have hB04 : B0.card = 4 := by
    have h4 := hL4 e0 he0L
    rw [← hB e0] at h4
    rw [← he0B, hBL, Finset.card_image_of_injOn, h4]
    intro p hp q hq hpq
    by_contra hne
    exact he0g ⟨p, Finset.mem_coe.mp hp, q, Finset.mem_coe.mp hq, hne, hpq⟩
  obtain ⟨es, hes⟩ : ∃ es : Fin 4 → ℕ, ∀ i, es i = ((B0.orderIsoOfFin hB04) i : ℕ) :=
    ⟨_, fun _ => rfl⟩
  have hes_mem : ∀ i, es i ∈ B0 := fun i => by rw [hes]; exact ((B0.orderIsoOfFin hB04) i).2
  have hes_lt : ∀ i j, i < j → es i < es j := by
    intro i j hij
    rw [hes, hes]
    exact (B0.orderIsoOfFin hB04).strictMono hij
  refine ⟨fun i => S.filter (fun p => bk p = es i), V, ?_, ?_, ?_, hVbig, ?_⟩
  · intro i
    exact Finset.filter_subset _ _
  · intro i j hij p hp q hq
    have hp' := (Finset.mem_filter.mp hp).2
    have hq' := (Finset.mem_filter.mp hq).2
    exact hsep p q (by rw [hp', hq']; exact hes_lt i j hij)
  · intro e he
    exact (hVmem e he).1
  · intro e he i
    obtain ⟨heL, -, heB⟩ := hVmem e he
    have hi : es i ∈ BL e := by rw [heB]; exact hes_mem i
    rw [hBL] at hi
    obtain ⟨p, hp, hpe⟩ := Finset.mem_image.mp hi
    have hp' := hp
    rw [hB] at hp'
    exact ⟨p, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp').1, hpe⟩, (Finset.mem_filter.mp hp').2⟩

end OMAProof78022H2

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R10_H2_R1_H3_R2.H2 := OMAProof78022H2.main
