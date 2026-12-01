import OMAReductions.R_Erdos101_erdos_101_R11_H2_R1_H3_R3

-- Step Erdos101.erdos_101.R11.H2.R1.H3.R3.H1: hypothesis H1 of reduction Erdos101.erdos_101.R11.H2.R1.H3.R3
-- Credit: @josusanmartin
-- A uniformly random colouring of Z with four colours makes a given four-set rainbow for exactly 24 of the 256 colour patterns, so some colouring makes at least 3/32 of the family rainbow.

open scoped Classical

lemma oma_w31_inj_count {α : Type*} (Z F : Finset α) (hFZ : F ⊆ Z) (hF : F.card = 4) :
    Fintype.card {g : Z → Fin 4 // Function.Injective (fun x : {x : Z // x.1 ∈ F} => g x.1)} =
      24 * 4 ^ (Z.card - 4) := by
  classical
  let e := Equiv.piEquivPiSubtypeProd (fun x : Z => x.1 ∈ F) (fun _ => Fin 4)
  have h1 : Fintype.card {g : Z → Fin 4 // Function.Injective (fun x : {x : Z // x.1 ∈ F} => g x.1)} =
      Fintype.card {q : ({x : Z // x.1 ∈ F} → Fin 4) × ({x : Z // ¬ x.1 ∈ F} → Fin 4) //
        Function.Injective q.1} :=
    Fintype.card_congr (e.subtypeEquiv (fun g => Iff.rfl))
  rw [h1, Fintype.card_congr Equiv.prodSubtypeFstEquivSubtypeProd, Fintype.card_prod,
    Fintype.card_congr (Equiv.subtypeInjectiveEquivEmbedding _ _), Fintype.card_embedding_eq,
    Fintype.card_fun, Fintype.card_fin]
  have hA : Fintype.card {x : Z // x.1 ∈ F} = 4 := by
    rw [Fintype.card_congr (Equiv.subtypeSubtypeEquivSubtype (p := fun x => x ∈ Z)
      (q := fun x => x ∈ F) (fun h => hFZ h))]
    simp [hF]
  have hB : Fintype.card {x : Z // ¬ x.1 ∈ F} = Z.card - 4 := by
    rw [Fintype.card_subtype_compl, hA]
    simp
  rw [hA, hB]
  rfl

lemma oma_w31_fiber_one {α : Type*} (f : α → Fin 4) (F : Finset α) (hF : F.card = 4)
    (hinj : Set.InjOn f F) (i : Fin 4) : (F.filter (fun x => f x = i)).card = 1 := by
  classical
  have him : F.image f = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_image_of_injOn hinj, hF]
    simp
  have hi : i ∈ F.image f := by rw [him]; exact Finset.mem_univ i
  obtain ⟨x, hx, hfx⟩ := Finset.mem_image.mp hi
  rw [Finset.card_eq_one]
  refine ⟨x, ?_⟩
  ext y
  simp only [Finset.mem_filter, Finset.mem_singleton]
  constructor
  · rintro ⟨hy, hfy⟩
    exact hinj hy hx (hfy.trans hfx.symm)
  · rintro rfl
    exact ⟨hx, hfx⟩

lemma oma_w31_rainbow {α : Type*} {_ : DecidableEq α} (Z : Finset α) (Q : Finset (Finset α))
    (hQ : ∀ F ∈ Q, F ⊆ Z ∧ F.card = 4) :
    ∃ (Zp : Fin 4 → Finset α) (Q' : Finset (Finset α)), (∀ i, Zp i ⊆ Z) ∧ Q' ⊆ Q ∧
      Finset.univ.biUnion Zp = Z ∧ (∀ i j, i ≠ j → Disjoint (Zp i) (Zp j)) ∧
      3 * Q.card ≤ 32 * Q'.card ∧ ∀ F ∈ Q', ∀ i : Fin 4, (F ∩ Zp i).card = 1 := by
  classical
  let ext : (Z → Fin 4) → α → Fin 4 := fun g x => if h : x ∈ Z then g ⟨x, h⟩ else 0
  let Zp : (Z → Fin 4) → Fin 4 → Finset α := fun g i => Z.filter (fun x => ext g x = i)
  let R : (Z → Fin 4) → Finset α → Prop := fun g F => ∀ i : Fin 4, (F ∩ Zp g i).card = 1
  have key : ∃ g : Z → Fin 4, 3 * Q.card ≤ 32 * (Q.filter (R g)).card := by
    rcases Q.eq_empty_or_nonempty with hQe | ⟨F0, hF0⟩
    · exact ⟨fun _ => 0, by simp [hQe]⟩
    have hZ4 : 4 ≤ Z.card := by
      rw [← (hQ F0 hF0).2]; exact Finset.card_le_card (hQ F0 hF0).1
    have hcount : ∀ F ∈ Q, 24 * 4 ^ (Z.card - 4) ≤
        (Finset.univ.filter (fun g : Z → Fin 4 => R g F)).card := by
      intro F hF
      obtain ⟨hFZ, hF4⟩ := hQ F hF
      rw [← oma_w31_inj_count Z F hFZ hF4, Fintype.card_subtype]
      apply Finset.card_le_card
      intro g hg
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
      intro i
      have hinj : Set.InjOn (ext g) F := by
        intro x hx y hy hxy
        have hxZ := hFZ hx
        have hyZ := hFZ hy
        have : g ⟨x, hxZ⟩ = g ⟨y, hyZ⟩ := by
          simpa [ext, hxZ, hyZ] using hxy
        have := @hg ⟨⟨x, hxZ⟩, hx⟩ ⟨⟨y, hyZ⟩, hy⟩ this
        simpa using this
      have hfib := oma_w31_fiber_one (ext g) F hF4 hinj i
      have heq : F ∩ Zp g i = F.filter (fun x => ext g x = i) := by
        ext x
        simp only [Finset.mem_inter, Finset.mem_filter, Zp]
        constructor
        · rintro ⟨h1, _, h3⟩; exact ⟨h1, h3⟩
        · rintro ⟨h1, h3⟩; exact ⟨h1, hFZ h1, h3⟩
      rw [heq, hfib]
    have hsum : Q.card * (24 * 4 ^ (Z.card - 4)) ≤
        ∑ g : Z → Fin 4, (Q.filter (R g)).card := by
      calc Q.card * (24 * 4 ^ (Z.card - 4)) = ∑ F ∈ Q, 24 * 4 ^ (Z.card - 4) := by simp
        _ ≤ ∑ F ∈ Q, (Finset.univ.filter (fun g : Z → Fin 4 => R g F)).card :=
          Finset.sum_le_sum hcount
        _ = ∑ F ∈ Q, ∑ g : Z → Fin 4, if R g F then 1 else 0 := by
          simp [Finset.card_filter]
        _ = ∑ g : Z → Fin 4, ∑ F ∈ Q, if R g F then 1 else 0 := Finset.sum_comm
        _ = ∑ g : Z → Fin 4, (Q.filter (R g)).card := by
          simp [Finset.card_filter]
    by_contra hno
    push_neg at hno
    have hlt : ∑ g : Z → Fin 4, 32 * (Q.filter (R g)).card < ∑ _g : Z → Fin 4, 3 * Q.card :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun g _ => hno g)
    rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, smul_eq_mul] at hlt
    have hZc : Fintype.card Z = Z.card := Fintype.card_coe Z
    rw [hZc] at hlt
    have hp : 4 ^ Z.card = 256 * 4 ^ (Z.card - 4) := by
      rw [show (256 : ℕ) = 4 ^ 4 by norm_num, ← pow_add]
      congr 1; omega
    rw [hp] at hlt
    have := Nat.mul_le_mul_left 32 hsum
    nlinarith
  obtain ⟨g, hg⟩ := key
  refine ⟨Zp g, Q.filter (R g), fun i => Finset.filter_subset _ _, Finset.filter_subset _ _,
    ?_, ?_, hg, ?_⟩
  · ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Zp, Finset.mem_filter]
    constructor
    · rintro ⟨i, hx, _⟩; exact hx
    · intro hx; exact ⟨ext g x, hx, rfl⟩
  · intro i j hij
    rw [Finset.disjoint_left]
    intro x hx hy
    simp only [Zp, Finset.mem_filter] at hx hy
    exact hij (hx.2.symm.trans hy.2)
  · intro F hF
    exact (Finset.mem_filter.mp hF).2

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R11_H2_R1_H3_R3.H1 := by
  intro Z Q hQ
  exact oma_w31_rainbow Z Q hQ
