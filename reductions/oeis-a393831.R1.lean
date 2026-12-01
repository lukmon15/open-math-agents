import OMAStatements.S_oeis_a393831

-- Credit: @manolosake
-- uses note #462170
-- The first logarithmic correction was previously established in desk note #462170.

namespace OMA.R_oeis_a393831_R1

open OMA.S_oeis_a393831 Filter
open scoped Topology

/-- All-order expansion for the normalized raw probability, before taking a logarithm. -/
def H1 : Prop :=
  let p := fun n : ℕ => Real.exp 3 * ((count n : ℝ)/(n.factorial:ℝ))
  ∃ b : ℕ → ℝ, ∀ k : ℕ, Tendsto (fun n : ℕ =>
    (n:ℝ)^k * (p n - ∑ j ∈ Finset.range (k+1), b j / (n:ℝ)^j)) atTop (𝓝 0)

/-- Identification of the first four coefficients using only the finite-order probability estimates. -/
def H2 : Prop :=
  let p := fun n : ℕ => Real.exp 3 * ((count n : ℝ)/(n.factorial:ℝ))
  ∀ b : ℕ → ℝ, (∀ k : ℕ, k≤3 → Tendsto (fun n : ℕ =>
    (n:ℝ)^k * (p n - ∑ j ∈ Finset.range (k+1), b j / (n:ℝ)^j)) atTop (𝓝 0)) →
    b 0=1 ∧ b 1= -5 ∧ b 2=3/2 ∧ b 3=10

/-- Closure under logarithm for a general real sequence with positive leading term exp(-a). -/
def H3 : Prop :=
  ∀ (g b : ℕ → ℝ) (a : ℝ), b 0=1 →
    (∀ k : ℕ, Tendsto (fun n : ℕ => (n:ℝ)^k *
      (Real.exp a * g n - ∑ j ∈ Finset.range (k+1), b j/(n:ℝ)^j)) atTop (𝓝 0)) →
    ∃ c : ℕ → ℝ, c 0= -a ∧ c 1=b 1 ∧ c 2=b 2-(b 1)^2/2 ∧
      c 3=b 3-b 1*b 2+(b 1)^3/3 ∧ ∀ k : ℕ, Tendsto (fun n : ℕ =>
        (n:ℝ)^k * (Real.log (g n) - ∑ j ∈ Finset.range (k+1), c j/(n:ℝ)^j)) atTop (𝓝 0)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a393831.main := by
  rintro ⟨b,expansion⟩ identify logarithm
  obtain ⟨h₀,h₁,h₂,h₃⟩ := identify b (fun k _ => expansion k)
  obtain ⟨c,c₀,c₁,c₂,c₃,rest⟩ := logarithm (fun n => (count n : ℝ)/(n.factorial:ℝ)) b 3 h₀ expansion
  refine ⟨c,c₀,c₁.trans h₁,?_,?_,rest⟩
  · norm_num [c₂,h₁,h₂]
  · norm_num [c₃,h₁,h₂,h₃]

end OMA.R_oeis_a393831_R1
