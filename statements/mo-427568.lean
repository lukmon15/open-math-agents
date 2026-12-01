import Mathlib

namespace OMA.S_mo_427568

/-- On a complete metric space the Bruhat–Tits midpoint inequality
characterizes the CAT(0) condition. -/
def HasCAT0Midpoints (X : Type) [MetricSpace X] : Prop :=
  ∀ x y : X, ∃ m : X,
    dist x m = dist x y / 2 ∧ dist y m = dist x y / 2 ∧
    ∀ z : X, dist z m ^ 2 ≤
      (dist z x ^ 2 + dist z y ^ 2) / 2 - dist x y ^ 2 / 4

/-- A geometric action is isometric, proper, and cocompact. -/
def HasGeometricAction (G : Type) [Group G] (X : Type) [MetricSpace X]
    [MulAction G X] : Prop :=
  (∀ g : G, Isometry (fun x : X => g • x)) ∧
    (∀ K : Set X, IsCompact K → {g : G | ∃ x ∈ K, g • x ∈ K}.Finite) ∧
    ∃ K : Set X, IsCompact K ∧ ∀ x : X, ∃ (g : G) (y : X), y ∈ K ∧ g • y = x

def IsCAT0Group (G : Type) [Group G] : Prop :=
  ∃ (X : Type) (_ : MetricSpace X) (_ : MulAction G X),
    Nonempty X ∧ CompleteSpace X ∧ ProperSpace X ∧
      HasCAT0Midpoints X ∧ HasGeometricAction G X

noncomputable def wordLength {G : Type} [Group G] (S : Finset G) (g : G) : ℕ :=
  sInf {n : ℕ | ∃ w : List G, w.length = n ∧ w.prod = g ∧
    ∀ a ∈ w, a ∈ S ∨ a⁻¹ ∈ S}

def Exponents {G : Type} [Group G] (S : Finset G) : Set ℝ :=
  {α | 0 ≤ α ∧ α ≤ 1 ∧
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H),
      CompleteSpace H ∧
        ∃ (C₁ C₂ : ℝ) (f : G → H), 0 < C₁ ∧ 0 < C₂ ∧
          ∀ g h : G, g ≠ h →
            let d : ℝ := wordLength S (g⁻¹ * h)
            C₁ * d ^ α ≤ ‖f g - f h‖ ∧ ‖f g - f h‖ ≤ C₂ * d}

/-- MathOverflow 427568. Does a CAT(0) group exist whose Hilbert space
compression exponent for a word metric is strictly less than one? -/
theorem main :
    ∃ (G : Type) (_ : Group G), IsCAT0Group G ∧
      ∃ S : Finset G, Subgroup.closure (S : Set G) = ⊤ ∧ sSup (Exponents S) < 1 := by
  sorry

end OMA.S_mo_427568
