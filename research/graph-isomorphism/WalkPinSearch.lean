import RootWalkSearch

namespace GraphIsoResearch.WalkPinSearch

open GraphIsomorphismResearch RootWalkSearch

variable {n : ℕ} (G H : SimpleGraph (Fin n)) [DecidableRel G.Adj] [DecidableRel H.Adj]

/-- Enumerate images for just the marked vertices, in the source marking order. -/
def images (n : ℕ) : ℕ → List (List (Fin n))
  | 0 => [[]]
  | d+1 => (List.finRange n).flatMap fun v => (images n d).map (v :: ·)

theorem images_length (d : ℕ) : (images n d).length = n ^ d := by
  induction d with
  | zero => simp [images]
  | succ d ih => simp [images, List.length_flatMap, ih, pow_succ, Nat.mul_comm]

theorem mem_images (xs : List (Fin n)) : xs ∈ images n xs.length := by
  induction xs with
  | nil => simp [images]
  | cons v xs ih =>
    apply List.mem_flatMap.mpr
    exact ⟨v, List.mem_finRange _, List.mem_map.mpr ⟨xs, ih, rfl⟩⟩

def marked (r : Fin n) (pins : List (Fin n)) (u : Fin n) : List ℕ × ℕ :=
  (profile G r u, pins.idxOf u)

omit [DecidableRel G.Adj] [DecidableRel H.Adj] in
private theorem mapped_idx (e : G ≃g H) (pins : List (Fin n)) (u : Fin n) :
    (pins.map e).idxOf (e u) = pins.idxOf u := by
  induction pins with
  | nil => rfl
  | cons v vs ih =>
    by_cases h : v = u
    · subst v; simp
    · simp [e.injective.eq_iff, h, ih]

theorem marked_injective (r : Fin n) (pins : List (Fin n))
    (outside : ∀ u ∉ pins, ∀ v ∉ pins, profile G r u = profile G r v → u = v) :
    Function.Injective (marked G r pins) := by
  intro u v eq
  have ix := congrArg Prod.snd eq
  change pins.idxOf u = pins.idxOf v at ix
  by_cases hu : u ∈ pins
  · exact (List.idxOf_inj hu).mp ix
  by_cases hv : v ∈ pins
  · exact ((List.idxOf_inj hv).mp ix.symm).symm
  exact outside u hu v hv (congrArg Prod.fst eq)

def search (r : Fin n) (pins : List (Fin n)) : Bool :=
  (List.finRange n).any fun s => (images n pins.length).any fun ys =>
    signatureSearch G H (marked G r pins) (marked H s ys)

theorem search_correct (r : Fin n) (pins : List (Fin n))
    (outside : ∀ u ∉ pins, ∀ v ∉ pins, profile G r u = profile G r v → u = v) :
    search G H r pins = true ↔ Nonempty (G ≃g H) := by
  simp only [search, List.any_eq_true]
  constructor
  · rintro ⟨s,_,ys,_,ok⟩
    exact signatureSearch_sound G H _ _ ok
  · rintro ⟨e⟩
    let ys := pins.map e
    have inv (u) : marked H (e r) ys (e u) = marked G r pins u :=
      Prod.ext (profile_iso G H e r u) (mapped_idx G H e pins u)
    have unique : Function.Injective (marked H (e r) ys) := by
      intro x y h
      obtain ⟨u,rfl⟩ := e.surjective x
      obtain ⟨v,rfl⟩ := e.surjective y
      rw [inv, inv] at h
      exact congrArg e (marked_injective G r pins outside h)
    refine ⟨e r, List.mem_finRange _, ys, ?_, ?_⟩
    · simpa [ys] using mem_images ys
    · have matchAt (u) : signatureCandidate (marked G r pins) (marked H (e r) ys) u = e u :=
        signatureCandidate_eq unique (inv u)
      rw [signatureSearch, decide_eq_true_eq]
      simp only [matchAt]
      exact ⟨inv, fun _ _ h => e.injective h, fun _ _ => e.map_rel_iff.symm⟩

end GraphIsoResearch.WalkPinSearch
