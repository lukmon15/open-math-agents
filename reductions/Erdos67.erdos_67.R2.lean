import FormalConjectures.ErdosProblems.«67»
import Mathlib

/-! A possible bounded sign sequence yields a limit whose finite patterns return
along all finite products of arbitrarily divisible scales. The bound is at
least two, and the limiting sign at one can be normalized to true. -/
namespace OMA.R_Erdos67_erdos_67_R2

/-- Pass to an idempotent dilation limit preserving all homogeneous bounds. -/
def H1 : Prop :=
  ∀ f : ℕ → Bool,∀ C : ℝ,(∀ d m : ℕ,0 < d → 0 < m → |∑ k∈Finset.Icc 1 m,(if f (k*d) then (1:ℝ) else -1)|≤C) →
    2≤C ∧ ∃ g : ℕ → Bool,g 1=true ∧ (∀ d m : ℕ,0 < d → 0 < m → |∑ k∈Finset.Icc 1 m,(if g (k*d) then (1:ℝ) else -1)|≤C) ∧ (∀ F : Finset ℕ,∀ D : ℕ,0 < D → ∃ b : ℕ → ℕ,
      (∀ j,2≤b j ∧ D∣b j) ∧ ∀ J : Finset ℕ,J.Nonempty → ∀ n∈F,g (n*∏ j∈J,b j)=g n) ∧ (∃ b : ℕ → ℕ,(∀ j,2*(∏ i∈Finset.range j,b i)≤b j ∧ (j+1).factorial∣b j) ∧
      ∀ (n : ℕ) (J : Finset ℕ),(∀ j∈J,n≤j+1) → g (n*∏ j∈J,b j)=g n)

/-- Prove unbounded discrepancy on normalized configurations with finite-product recurrence. -/
def H2 : Prop :=
  ∀ g : ℕ → Bool,g 1=true → (∃ b : ℕ → ℕ,(∀ j,2*(∏ i∈Finset.range j,b i)≤b j ∧ (j+1).factorial∣b j) ∧
      ∀ (n : ℕ) (J : Finset ℕ),(∀ j∈J,n≤j+1) → g (n*∏ j∈J,b j)=g n) →
    ∀ C : ℝ,2≤C → ∃ d m : ℕ,0 < d ∧ 0 < m ∧
      C < |∑ k∈Finset.Icc 1 m,(if g (k*d) then (1:ℝ) else -1)|

theorem main : H1 → H2 → type_of% @Erdos67.erdos_67 := by
  classical
  intro extract grow f C pos
  by_contra! avoid
  let w : ℕ → Bool := fun k => decide ((f k).1=1)
  have color (n : ℕ) : (if w n then (1:ℝ) else -1)=(f n).1 := by
    have mem := (f n).2
    simp only [Finset.mem_insert,Finset.mem_singleton] at mem
    rcases mem with left|right
    · norm_num [w,left]
    · simp [w,right]
  have hb : (∀ d m : ℕ,0 < d → 0 < m → |∑ k∈Finset.Icc 1 m,(if w (k*d) then (1:ℝ) else -1)|≤C) := by
    intro d m dp mp
    simp only [color]
    exact avoid d dp m mp
  obtain ⟨two,g,first,cap,_,tails⟩ := extract w C hb
  obtain ⟨d,m,dp,mp,big⟩ := grow g first tails C two
  exact (not_lt_of_ge (cap d m dp mp)) big
end OMA.R_Erdos67_erdos_67_R2
