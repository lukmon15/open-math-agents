import OMAReductions.R_opg_frankls_union_closed_sets_conjecture_R1_H2_R1
import Mathlib

/-!
# Low-average traces on a three-element member

Fix a three-element member and partition the family by its restriction to the complement.
Every nonempty fibre induces a union-closed family of traces containing the whole triple.
A finite check classifies the fibres whose average trace size is less than three halves.
Each is the power set of one or two coordinates, together with the whole triple. If a fixed
triple has no such fibre, double-counting incidences forces one of its coordinates to occur
in at least half of the members.
-/

namespace OMA.R_opg_frankls_union_closed_sets_conjecture_R1_H2_R1_H2_R1

open Finset

/-- The case with a three-element member having a low-average fibre of the classified form. -/
def H1 : Prop :=
  ∀ (α : Type) [DecidableEq α] (F : Finset (Finset α)),
    (∃ A ∈ F, A.Nonempty) → (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) →
    (∀ A ∈ F, A.card ≠ 1 ∧ A.card ≠ 2) → (∃ A ∈ F, ∃ B ∈ F, A ∩ B ∉ F) →
    ∀ (x : Fin 3 ↪ α), univ.map x ∈ F →
    (∃ (Y : Finset α) (J : Finset (Fin 3)), (J.card = 1 ∨ J.card = 2) ∧
      ((F.filter (fun S => S \ univ.map x = Y)).image
        (fun S => univ.filter (fun i => x i ∈ S))) = insert univ J.powerset) →
    ∃ z : α, F.card ≤ 2 * (F.filter (fun S => z ∈ S)).card

/-- The remaining families have no three-element member. -/
def H2 : Prop :=
  ∀ (α : Type) [DecidableEq α] (F : Finset (Finset α)),
    (∃ A ∈ F, A.Nonempty) → (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) →
    (∀ A ∈ F, A.card ≠ 1 ∧ A.card ≠ 2) → (∃ A ∈ F, ∃ B ∈ F, A ∩ B ∉ F) →
    (∀ x : Fin 3 ↪ α, univ.map x ∉ F) →
    ∃ z : α, F.card ≤ 2 * (F.filter (fun S => z ∈ S)).card

private lemma classify_traces : ∀ L : Finset (Finset (Fin 3)), univ ∈ L →
    (∀ P ∈ L, ∀ Q ∈ L, P ∪ Q ∈ L) →
    2 * (∑ P ∈ L, P.card) < 3 * L.card →
    ∃ J : Finset (Fin 3), (J.card = 1 ∨ J.card = 2) ∧ L = insert univ J.powerset := by
  decide +kernel

theorem classified_fibre {α : Type} [DecidableEq α] (F : Finset (Finset α))
    (hU : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) (x : Fin 3 ↪ α) (hx : univ.map x ∈ F)
    (rare : ∀ i, 2 * (F.filter (fun S => x i ∈ S)).card < F.card) :
    ∃ (Y : Finset α) (J : Finset (Fin 3)), (J.card = 1 ∨ J.card = 2) ∧
      ((F.filter (fun S => S \ univ.map x = Y)).image
        (fun S => univ.filter (fun i => x i ∈ S))) = insert univ J.powerset := by
  classical
  let tr (S : Finset α) := univ.filter (fun i => x i ∈ S)
  let out (S : Finset α) := S \ univ.map x
  let fibre (Y : Finset α) := F.filter (fun S => out S = Y)
  have count : (∑ S ∈ F, (tr S).card) = ∑ i, (F.filter (fun S => x i ∈ S)).card := by
    simp only [tr, card_filter]
    rw [sum_comm]
  have low : 2 * (∑ S ∈ F, (tr S).card) < 3 * F.card := by
    rw [count, Fin.sum_univ_three]
    have := rare 0
    have := rare 1
    have := rare 2
    omega
  obtain ⟨Y, hY, hy⟩ : ∃ Y ∈ F.image out,
      2 * (∑ S ∈ fibre Y, (tr S).card) < 3 * (fibre Y).card := by
    by_contra! h
    have hsum := sum_le_sum h
    rw [← mul_sum, ← mul_sum, ← card_eq_sum_card_image out F,
      sum_fiberwise_of_maps_to (fun i hi => mem_image_of_mem out hi)] at hsum
    omega
  let L := (fibre Y).image tr
  have inj : Set.InjOn tr (fibre Y) := by
    intro S hS T hT eq
    have e := (mem_filter.mp hS).2.trans (mem_filter.mp hT).2.symm
    ext a
    by_cases ha : a ∈ univ.map x
    · obtain ⟨i, _, rfl⟩ := mem_map.mp ha
      simpa [tr] using (Finset.ext_iff.mp eq i)
    · simpa [out, ha] using (Finset.ext_iff.mp e a)
  have hlow : 2 * (∑ P ∈ L, P.card) < 3 * L.card := by
    simpa only [L, sum_image inj, card_image_of_injOn inj] using hy
  have top : univ ∈ L := by
    obtain ⟨S, hS, rfl⟩ := mem_image.mp hY
    apply mem_image.mpr
    refine ⟨S ∪ univ.map x, mem_filter.mpr ⟨hU S hS _ hx, ?_⟩, ?_⟩
    · ext a
      simp [out]
      tauto
    · ext i
      simp [tr]
  have closed : ∀ P ∈ L, ∀ Q ∈ L, P ∪ Q ∈ L := by
    intro P hP Q hQ
    obtain ⟨S, hS, rfl⟩ := mem_image.mp hP
    obtain ⟨T, hT, rfl⟩ := mem_image.mp hQ
    obtain ⟨hSF, hSY⟩ := mem_filter.mp hS
    obtain ⟨hTF, hTY⟩ := mem_filter.mp hT
    refine mem_image.mpr ⟨S ∪ T, mem_filter.mpr ⟨hU S hSF T hTF, ?_⟩, ?_⟩
    · ext a
      have hs := Finset.ext_iff.mp hSY a
      have ht := Finset.ext_iff.mp hTY a
      simp only [out, mem_sdiff, mem_union] at hs ht ⊢
      tauto
    · ext i
      simp [tr]
  obtain ⟨J, hj, he⟩ := classify_traces L top closed hlow
  exact ⟨Y, J, hj, he⟩

theorem main : H1 → H2 → OMA.R_opg_frankls_union_closed_sets_conjecture_R1_H2_R1.H2 := by
  intro h1 h2 α _ F hF hU hs hm
  classical
  by_cases h : ∃ x : Fin 3 ↪ α, univ.map x ∈ F
  · obtain ⟨x, hx⟩ := h
    by_contra! rare
    have hf := classified_fibre F hU x hx (fun i => rare (x i))
    obtain ⟨z, hz⟩ := h1 α F hF hU hs hm x hx hf
    exact (rare z).not_ge hz
  · exact h2 α F hF hU hs hm (fun x hx => h ⟨x, hx⟩)

end OMA.R_opg_frankls_union_closed_sets_conjecture_R1_H2_R1_H2_R1

