import OMAStatements.S_oeis_a179269

open OMA.S_oeis_a179269

def F79 : ℕ → ℕ → List ℕ → List ℕ
  | _, _, [] => []
  | p, g, e :: es => (p + g + e + 1) :: F79 (p + g + e + 1) (g + e + 1) es

def T79 : ℕ → ℕ → List ℕ → List ℕ
  | _, _, [] => []
  | p, g, q :: qs => (q - p - g - 1) :: T79 q (q - p) qs

theorem v79 (es : List ℕ) : ∀ p g, valid p g (F79 p g es) ∧ T79 p g (F79 p g es) = es ∧
    (F79 p g es).sum = es.length * p + triangular es.length * g + tetra es.length + degree es := by
  induction es with
  | nil => simp [F79, T79, valid, triangular, tetra, degree]
  | cons e es ih =>
    intro p g
    obtain ⟨h1, h2, h3⟩ := ih (p + g + e + 1) (g + e + 1)
    simp only [F79, T79, valid, List.sum_cons, List.length_cons, degree, triangular, tetra,
      show p + g + e + 1 - p = g + e + 1 by omega, show g + e + 1 - g - 1 = e by omega, h2, h3]
    refine ⟨⟨by omega, h1⟩, trivial, ?_⟩
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]
    omega

theorem w79 (qs : List ℕ) : ∀ p g, valid p g qs → F79 p g (T79 p g qs) = qs := by
  induction qs with
  | nil => simp [T79, F79]
  | cons q qs ih =>
    rintro p g ⟨h, hv⟩
    simp only [T79, F79, show p + g + (q - p - g - 1) + 1 = q by omega,
      show g + (q - p - g - 1) + 1 = q - p by omega, ih _ _ hv]

theorem OMA.solution : type_of% @OMA.S_oeis_a179269.main := fun n => by
  symm; exact Set.ncard_congr (fun es _ => F79 0 0 es) (fun es h => ⟨(v79 es 0 0).1, by
    rw [(v79 es 0 0).2.2]; simpa using h⟩) (fun a b _ _ h => by
    rw [← (v79 a 0 0).2.1, h, (v79 b 0 0).2.1]) fun qs h => ⟨T79 0 0 qs, by
    simpa [w79 qs 0 0 h.1, h.2] using (v79 (T79 0 0 qs) 0 0).2.2.symm, w79 qs 0 0 h.1⟩
