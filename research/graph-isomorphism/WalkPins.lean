import VertexSignature
import Mathlib.Data.Finset.Card

/-! Select all but the first vertex in each walk-signature class. -/

namespace GraphIsomorphismResearch.WalkPins

variable {n : ℕ}

def representative (f : Fin n → List ℕ) (u : Fin n) : Fin n :=
  signatureCandidate f f u

theorem representative_congr {f : Fin n → List ℕ} {u v : Fin n}
    (h : f u = f v) : representative f u = representative f v := by
  have occurs : ((List.finRange n).find? fun w => decide (f w = f u)) ≠ none := by
    intro hnone
    exact (List.find?_eq_none.mp hnone u (List.mem_finRange u) (by simp))
  unfold representative signatureCandidate
  rw [← h]
  cases hfind : (List.finRange n).find? (fun w => decide (f w = f u)) with
  | none => exact (occurs hfind).elim
  | some w => rfl

theorem signature_representative (f : Fin n → List ℕ) (u : Fin n) :
    f (representative f u) = f u := by
  unfold representative signatureCandidate
  cases h : (List.finRange n).find? (fun w => decide (f w = f u)) with
  | none => rfl
  | some w =>
      exact of_decide_eq_true (List.find?_some (p := fun w => decide (f w = f u)) h)

def pins (f : Fin n → List ℕ) : List (Fin n) :=
  (List.finRange n).filter fun v => decide (v ≠ representative f v)

@[simp] theorem mem_pins (f : Fin n → List ℕ) (v : Fin n) :
    v ∈ pins f ↔ v ≠ representative f v := by
  simp [pins]

theorem injOn_unpinned (f : Fin n → List ℕ) : Set.InjOn f {v | v ∉ pins f} := by
  intro u hu v hv huv
  have hu' : u = representative f u := by simpa using hu
  have hv' : v = representative f v := by simpa using hv
  exact hu'.trans ((representative_congr huv).trans hv'.symm)

theorem pins_length (f : Fin n → List ℕ) :
    (pins f).length = n - (Finset.univ.image f).card := by
  let U : Finset (Fin n) := (pins f).toFinset
  let C : Finset (Fin n) := Finset.univ \ U
  have hp : U.card = (pins f).length :=
    List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)
  have hC (v : Fin n) : v ∈ C ↔ v ∉ pins f := by simp [C, U]
  have hi : Set.InjOn f ↑C :=
    fun v hv w hw h => injOn_unpinned f ((hC v).mp hv) ((hC w).mp hw) h
  have hImage : C.image f = Finset.univ.image f := by
    ext row
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨v, _, rfl⟩
      exact ⟨v, rfl⟩
    · rintro ⟨v, rfl⟩
      refine ⟨representative f v, (hC _).mpr ?_, signature_representative f v⟩
      rw [mem_pins, not_not]
      exact (representative_congr (signature_representative f v)).symm
  have hCard : C.card = (Finset.univ.image f).card := by
    rw [← hImage, Finset.card_image_of_injOn hi]
  have hTotal : C.card = n - U.card := by
    simp [C, Finset.card_sdiff_of_subset (Finset.subset_univ U)]
  have hle : U.card ≤ n := by
    simpa using Finset.card_le_card (Finset.subset_univ U)
  omega

end GraphIsomorphismResearch.WalkPins
