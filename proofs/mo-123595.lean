import OMAStatements.S_mo_123595

/-! Credit: @caa1982 (PR #86992).
Since local quotients yield an empty zero locus for the denominator ideal,
the Nullstellensatz puts 1 in its radical. -/

open MvPolynomial OMA.S_mo_123595

private def denominators {K : Type} [Field K] {n : ℕ}
    (J : Ideal (MvPolynomial (Fin n) K)) (f : zeroLocus K J → K) :
    Ideal (MvPolynomial (Fin n) K) where
  carrier := {q | ∃ p : MvPolynomial (Fin n) K, ∀ y : zeroLocus K J,
    aeval y.val q * f y = aeval y.val p}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro a b ⟨p, hp⟩ ⟨q, hq⟩
    exact ⟨p + q, fun y => by simp only [map_add, add_mul, hp y, hq y]⟩
  smul_mem' := by
    rintro a b ⟨p, hp⟩
    exact ⟨a * p, fun y => by simp only [smul_eq_mul, map_mul, mul_assoc, hp y]⟩

theorem OMA.solution : type_of% @OMA.S_mo_123595.main := by
  intro K _ _ n J f
  constructor
  · intro h
    let D := denominators J f
    have hr : (1 : MvPolynomial (Fin n) K) ∈ D.radical := by
      rw [← vanishingIdeal_zeroLocus_eq_radical (K := K)]
      intro x hx
      let y : zeroLocus K J := ⟨x, fun q hq => hx q ⟨0, fun z => by simp [z.property q hq]⟩⟩
      obtain ⟨h₀, p, q, hy, hloc⟩ := h y
      have hd : h₀ * q ∈ D := ⟨h₀ * p, by
        intro z
        by_cases hz : aeval z.val h₀ = 0
        · simp [map_mul, hz]
        · simp only [map_mul, mul_assoc, (hloc z hz).2]⟩
      exact ((mul_ne_zero hy (hloc y hy).1) (by simpa only [map_mul] using hx _ hd)).elim
    obtain ⟨m, hm⟩ := Ideal.mem_radical_iff.mp hr
    obtain ⟨p, hp⟩ := show (1 : MvPolynomial (Fin n) K) ∈ D by simpa using hm
    exact ⟨p, fun y => by simpa only [map_one, one_mul] using hp y⟩
  · rintro ⟨p, hp⟩ x
    exact ⟨1, p, 1, by simp, fun y _ => by simp [hp y]⟩
