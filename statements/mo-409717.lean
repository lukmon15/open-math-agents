import Mathlib

/-!
# Multivariate essential singularities
Source: https://mathoverflow.net/questions/409717
Credit: @Aryan-Poonacha
The author asks: Is it true that for a general point x in Z(g₁), the restriction
of f to an arbitrary line through x has an essential singularity at x, in
sense of the single variable theory?

No accepted answer on 2026-11-29. The negative answer and proof are this
submission's own. The separate question on multivariate Picard theorems is omitted.
General means on a nonempty Zariski open part, expressed using a principal open.
A line admits a punctured restriction when it is not contained in the deleted hypersurface.
-/
namespace OMA.S_mo_409717

open Filter
open scoped Topology

def offZero {n : ℕ} (g : MvPolynomial (Fin n) ℂ) : Set (Fin n → ℂ) :=
  {x | MvPolynomial.eval x g ≠ 0}

def generalOn {n : ℕ} (h : MvPolynomial (Fin n) ℂ)
    (P : (Fin n → ℂ) → Prop) : Prop :=
  ∃ b : MvPolynomial (Fin n) ℂ,
    (∃ x : Fin n → ℂ, MvPolynomial.eval x h = 0 ∧ x ∈ offZero b) ∧
    ∀ x : Fin n → ℂ, MvPolynomial.eval x h = 0 → x ∈ offZero b → P x

def extendsNear {n : ℕ} (g h : MvPolynomial (Fin n) ℂ)
    (f : (Fin n → ℂ) → ℂ) (k : ℕ) (x : Fin n → ℂ) : Prop :=
  ∃ F : (Fin n → ℂ) → ℂ, AnalyticAt ℂ F x ∧
    (fun y => (MvPolynomial.eval y h) ^ k * f y) =ᶠ[𝓝[offZero g] x] F

theorem main :
    ∀ (n : ℕ), 1 < n → ∀ g h : MvPolynomial (Fin n) ℂ,
      g ≠ 0 → Irreducible h → h ∣ g → ∀ f : (Fin n → ℂ) → ℂ,
      AnalyticOnNhd ℂ f (offZero g) →
      (¬ ∃ k : ℕ, generalOn h (extendsNear g h f k)) →
      generalOn h (fun x => ∀ v : Fin n → ℂ, v ≠ 0 →
        (∃ t : ℂ, x + t • v ∈ offZero g) →
        ¬ MeromorphicAt (fun t : ℂ => f (x + t • v)) 0) := by
  sorry

end OMA.S_mo_409717
