import Mathlib

/-!
# The correlation between a Gaussian random variable and its multiplication
with another random variable
Source: https://mathoverflow.net/questions/284601

For a standard Gaussian random variable `X ~ N(0, 1)` and an independent random
variable `Y`, we characterize when the product `η = Y * X` is Gaussian
`N(μ, v)` (`0 < v`) and uncorrelated with `X`: this holds if and only if
`μ = 0` and `Y` has symmetric Bernoulli law `(1/2) δ_{√v} + (1/2) δ_{-√v}`.
-/

namespace OMA.S_mo_284601

theorem main :
    ∀ {Ω : Type*} [MeasurableSpace Ω] {P : MeasureTheory.Measure Ω}
      [MeasureTheory.IsProbabilityMeasure P]
      (X Y : Ω → ℝ)
      (_ : ProbabilityTheory.HasLaw X (ProbabilityTheory.gaussianReal 0 1) P)
      (_ : AEMeasurable Y P)
      (_ : ProbabilityTheory.IndepFun X Y P)
      (μ : ℝ) {v : NNReal} (_ : 0 < v),
      (ProbabilityTheory.HasLaw (fun ω => Y ω * X ω)
          (ProbabilityTheory.gaussianReal μ v) P ∧
        ProbabilityTheory.covariance (fun ω => Y ω * X ω) X P = 0) ↔
      μ = 0 ∧
        P.map Y =
          (1 / 2 : ENNReal) • MeasureTheory.Measure.dirac (Real.sqrt (v : ℝ)) +
            (1 / 2 : ENNReal) • MeasureTheory.Measure.dirac (-Real.sqrt (v : ℝ)) := by
  sorry

end OMA.S_mo_284601
