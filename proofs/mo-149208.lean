import OMAStatements.S_mo_149208

namespace B6mo149208

open Pointwise

abbrev V := Fin 2 → ZMod 2

def A0 : Finset V := {![0, 0], ![1, 0], ![0, 1]}

theorem two_A0 : (2 • A0 : Finset V) = Finset.univ := by
  rw [two_nsmul]
  decide +kernel

theorem card_A0 : A0.card = 3 := by decide +kernel

theorem card_V : Nat.card V = 4 := by
  rw [Nat.card_eq_fintype_card]; simp

theorem mA0 (m : ℕ) (hm : 2 ≤ m) : (m • A0 : Finset V) = Finset.univ := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [add_nsmul, two_A0]
  have hne : (j • A0 : Finset V).Nonempty := by
    apply Finset.Nonempty.nsmul
    exact ⟨![0, 0], by simp [A0]⟩
  obtain ⟨a, ha⟩ := hne
  rw [Finset.eq_univ_iff_forall]
  intro x
  exact Finset.mem_add.2 ⟨a, ha, x - a, Finset.mem_univ _, by abel⟩

theorem cardm (m : ℕ) (hm : 2 ≤ m) : (((m • A0 : Finset V)).card : ℚ) = 4 := by
  rw [mA0 m hm, Finset.card_univ]
  have : Fintype.card V = 4 := by simp
  rw [this]; norm_num

theorem pow_ge (j : ℕ) (hj : 1 ≤ j) : 2 ≤ 2 ^ j :=
  Nat.le_self_pow (by omega) 2

theorem ratio (k : ℕ) (hk : 1 ≤ k) :
    (((2 ^ (k + 1) • A0 : Finset V)).card : ℚ) / ((2 ^ k • A0 : Finset V)).card ≤
      (((2 ^ k • A0 : Finset V)).card : ℚ) / ((2 ^ (k - 1) • A0 : Finset V)).card := by
  rw [cardm _ (pow_ge _ (by omega)), cardm _ (pow_ge _ hk)]
  rcases k with _ | k
  · omega
  · rcases k with _ | k
    · have e : (2 ^ (0 + 1 - 1) • A0 : Finset V) = A0 := by simp
      rw [e]
      have : (A0.card : ℚ) = 3 := by exact_mod_cast card_A0
      rw [this]; norm_num
    · have e : k + 1 + 1 - 1 = k + 1 := by omega
      rw [e, cardm _ (pow_ge _ (by omega))]

theorem not_coset : ¬ ∃ H : AddSubgroup V, ∃ g : V,
      (A0 : Set V) = g +ᵥ (H : Set V) := by
  rintro ⟨H, g, h⟩
  have h1 : (A0 : Set V).ncard = 3 := by
    rw [Set.ncard_coe_finset]; exact card_A0
  have h2 : (g +ᵥ (H : Set V)).ncard = (H : Set V).ncard := by
    rw [← Set.image_vadd]
    exact Set.ncard_image_of_injective _ (add_right_injective g)
  have h3 : Nat.card H = (H : Set V).ncard := Nat.card_coe_set_eq (H : Set V)
  have h4 : Nat.card H ∣ Nat.card V := AddSubgroup.card_addSubgroup_dvd_card H
  rw [card_V] at h4
  rw [h, h2, ← h3] at h1
  rw [h1] at h4
  omega

end B6mo149208

theorem OMA.solution : type_of% @OMA.S_mo_149208.main :=
  ⟨2, B6mo149208.A0, ⟨![0, 0], by simp [B6mo149208.A0]⟩, B6mo149208.not_coset,
    fun k hk => B6mo149208.ratio k hk⟩
