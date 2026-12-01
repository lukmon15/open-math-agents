import FormalConjectures.Wikipedia.CohenLenstraHeuristics

/-!
# Order and conditional isomorphism type in the imaginary quadratic Cohen–Lenstra law

The finite product below is the reciprocal of Hall's mass at order p^r.
See Holmin, Jones, Kurlberg, McLeman and Petersen, Lemma 4.1.
Credit: @Atlascassiel (Syxtek).
-/

namespace OMA.R_CohenLenstraHeuristics_cohen_lenstra_imaginary_quadratic_p_sylow_conjecture_R1

open CohenLenstraHeuristics Filter
open scoped BigOperators Classical NumberField

/-- Marginal distribution of the p-adic valuation of the class number. -/
def H1 : Prop := ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∀ r : ℕ,
  let V : ℤ → Prop := fun d => ∃ (hsf : Squarefree d) (hne : d ≠ 1),
      letI : Fact (Squarefree d) := ⟨hsf⟩
      letI : Fact (d ≠ 1) := ⟨hne⟩
      (Nat.card (ClassGroup (𝓞 (QuadraticAlgebra ℚ d 0)))).factorization p = r
  let scale : ℝ := ∏ i ∈ Finset.range r, ((p : ℝ) - ((p : ℝ)⁻¹) ^ i)
  Tendsto (fun X => (((imagQuadRadicandsUpTo X).filter V).card : ℝ) /
    (imagQuadRadicandsUpTo X).card) atTop (nhds (cohenLenstraWeight p 0 Unit / scale))

/-- Conditional distribution of the group structure within a fixed order greater than p. -/
def H2 : Prop := ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 →
  ∀ (G : Type) [CommGroup G] [Fintype G], IsPGroup p G → Nat.card G ≠ 1 → Nat.card G ≠ p →
  let r := (Nat.card G).factorization p
  let V : ℤ → Prop := fun d => ∃ (hsf : Squarefree d) (hne : d ≠ 1),
      letI : Fact (Squarefree d) := ⟨hsf⟩
      letI : Fact (d ≠ 1) := ⟨hne⟩
      (Nat.card (ClassGroup (𝓞 (QuadraticAlgebra ℚ d 0)))).factorization p = r
  let scale : ℝ := ∏ i ∈ Finset.range r, ((p : ℝ) - ((p : ℝ)⁻¹) ^ i)
  Tendsto (fun X => (((imagQuadRadicandsUpTo X).filter (HasQuadPSylowIso p G)).card : ℝ) /
    ((imagQuadRadicandsUpTo X).filter V).card) atTop (nhds (scale / Nat.card (G ≃* G)))

lemma valuation_of_iso {p : ℕ} [Fact p.Prime] {G : Type*} [CommGroup G] {d : ℤ}
    (h : HasQuadPSylowIso p G d) :
    ∃ (hsf : Squarefree d) (hne : d ≠ 1),
      letI : Fact (Squarefree d) := ⟨hsf⟩
      letI : Fact (d ≠ 1) := ⟨hne⟩
      (Nat.card (ClassGroup (𝓞 (QuadraticAlgebra ℚ d 0)))).factorization p =
        (Nat.card G).factorization p := by
  obtain ⟨hsf, hne, P, ⟨e⟩⟩ := h
  let : Fact (Squarefree d) := ⟨hsf⟩
  let : Fact (d ≠ 1) := ⟨hne⟩
  refine ⟨hsf, hne, ?_⟩
  rw [← Nat.card_congr e.toEquiv, P.card_eq_multiplicity, Nat.factorization_pow_self Fact.out]

lemma iso_of_small_order {p : ℕ} [Fact p.Prime] {G : Type*} [CommGroup G] [Fintype G]
    (hG : IsPGroup p G) (small : Nat.card G = 1 ∨ Nat.card G = p) {d : ℤ}
    (hsf : Squarefree d) (hne : d ≠ 1) [Fact (Squarefree d)] [Fact (d ≠ 1)]
    (hv : (Nat.card (ClassGroup (𝓞 (QuadraticAlgebra ℚ d 0)))).factorization p =
      (Nat.card G).factorization p) : HasQuadPSylowIso p G d := by
  let P : Sylow p (ClassGroup (𝓞 (QuadraticAlgebra ℚ d 0))) := default
  have hc : Nat.card P = Nat.card G := by
    rw [P.card_eq_multiplicity, hv]
    obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hG
    rw [hk, Nat.factorization_pow_self Fact.out]
  refine ⟨hsf, hne, P, ?_⟩
  rcases small with h | h
  · let : Subsingleton P := (Nat.card_eq_one_iff_unique.mp (hc.trans h)).1
    let : Subsingleton G := (Nat.card_eq_one_iff_unique.mp h).1
    exact ⟨MulEquiv.ofBijective (1 : P →* G)
      ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨1, Subsingleton.elim _ _⟩⟩⟩
  · exact ⟨mulEquivOfPrimeCardEq (hc.trans h) h⟩

lemma small_aut_mass {p : ℕ} [Fact p.Prime] {G : Type*} [CommGroup G] [Fintype G]
    (small : Nat.card G = 1 ∨ Nat.card G = p) :
    (Nat.card (G ≃* G) : ℝ) =
      ∏ i ∈ Finset.range ((Nat.card G).factorization p), ((p : ℝ) - ((p : ℝ)⁻¹) ^ i) := by
  rcases small with h | h
  · let : Subsingleton G := (Nat.card_eq_one_iff_unique.mp h).1
    let : Subsingleton (G ≃* G) := ⟨fun f g => DFunLike.ext f g fun _ => Subsingleton.elim _ _⟩
    rw [h, Nat.card_unique (α := G ≃* G)]
    simp
  · let : IsCyclic G := isCyclic_of_prime_card h
    have ha : Nat.card (G ≃* G) = p - 1 := by
      rw [IsCyclic.card_mulAut G, h, Nat.totient_prime Fact.out]
    have hprime : p.Prime := Fact.out
    rw [ha, h, hprime.factorization_self]
    simp [Nat.cast_sub hprime.one_le]

lemma recover_small (h1 : H1) (h2 : H2) (p : ℕ) [Fact p.Prime] (hp : p ≠ 2)
    (G : Type) [CommGroup G] [Fintype G] (hG : IsPGroup p G) :
    Tendsto (fun X => (((imagQuadRadicandsUpTo X).filter (HasQuadPSylowIso p G)).card : ℝ) /
      (imagQuadRadicandsUpTo X).card) atTop (nhds (cohenLenstraWeight p 0 G)) := by
  let r := (Nat.card G).factorization p
  let V : ℤ → Prop := fun d => ∃ (hsf : Squarefree d) (hne : d ≠ 1),
      let : Fact (Squarefree d) := ⟨hsf⟩
      let : Fact (d ≠ 1) := ⟨hne⟩
      (Nat.card (ClassGroup (𝓞 (QuadraticAlgebra ℚ d 0)))).factorization p = r
  let scale : ℝ := ∏ i ∈ Finset.range r, ((p : ℝ) - ((p : ℝ)⁻¹) ^ i)
  let W := cohenLenstraWeight p 0 Unit
  let a : ℝ := Nat.card (G ≃* G)
  let n (X : ℕ) : ℝ := (imagQuadRadicandsUpTo X).card
  let s (X : ℕ) : ℝ := ((imagQuadRadicandsUpTo X).filter V).card
  let m (X : ℕ) : ℝ := ((imagQuadRadicandsUpTo X).filter (HasQuadPSylowIso p G)).card
  have hsize : Tendsto (fun X => s X / n X) atTop (nhds (W / scale)) := h1 p hp r
  have hw : cohenLenstraWeight p 0 G = W / a := by simp [W, a, cohenLenstraWeight]
  rw [hw]
  change Tendsto (fun X => m X / n X) atTop (nhds (W / a))
  by_cases small : Nat.card G = 1 ∨ Nat.card G = p
  · have hV : HasQuadPSylowIso p G = V := by
      funext d
      apply propext
      refine ⟨valuation_of_iso, ?_⟩
      rintro ⟨hsf, hne, hv⟩
      letI : Fact (Squarefree d) := ⟨hsf⟩
      letI : Fact (d ≠ 1) := ⟨hne⟩
      exact iso_of_small_order hG small hsf hne hv
    have ha : a = scale := small_aut_mass small
    simpa only [m, s, hV, ha] using hsize
  · have ht : Tendsto (fun X => m X / s X) atTop (nhds (scale / a)) :=
      h2 p hp G hG (fun h => small (Or.inl h)) (fun h => small (Or.inr h))
    have hscl : 0 < scale := by
      have hprime : p.Prime := Fact.out
      have hlt : (1 : ℝ) < p := by exact_mod_cast hprime.one_lt
      apply Finset.prod_pos
      intro i hi
      exact sub_pos.mpr ((pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hlt.le)).trans_lt hlt)
    have subset (X : ℕ) : m X ≤ s X := by
      apply Nat.cast_le.mpr
      apply Finset.card_le_card
      intro d hd
      obtain ⟨hmem, hiso⟩ := Finset.mem_filter.mp hd
      exact Finset.mem_filter.mpr ⟨hmem, valuation_of_iso hiso⟩
    have split (X : ℕ) : m X / s X * (s X / n X) = m X / n X := by
      by_cases hz : s X = 0
      · have hm : m X = 0 := le_antisymm ((subset X).trans_eq hz) (by dsimp [m]; positivity)
        simp [hm]
      · by_cases hn : n X = 0
        · simp [hn]
        · field_simp [hz, hn]
    have mass : scale / a * (W / scale) = W / a := by
      rw [div_mul_div_comm]
      field_simp [hscl.ne']
    simpa only [split, mass] using ht.mul hsize

lemma iso_congr {p : ℕ} {A B : Type*} [CommGroup A] [CommGroup B] (e : A ≃* B) :
    HasQuadPSylowIso p A = HasQuadPSylowIso p B := by
  funext d
  apply propext
  constructor
  · rintro ⟨hsf, hne, P, ⟨f⟩⟩
    exact ⟨hsf, hne, P, ⟨f.trans e⟩⟩
  · rintro ⟨hsf, hne, P, ⟨f⟩⟩
    exact ⟨hsf, hne, P, ⟨f.trans e.symm⟩⟩

theorem main : H1 → H2 → type_of% @CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture := by
  intro h1 h2 p inst hp G comm fin hG
  let A := Shrink.{0} G
  let e : A ≃* G := Shrink.mulEquiv
  let : Fintype A := Fintype.ofEquiv G e.symm.toEquiv
  have h := recover_small h1 h2 p hp A (hG.of_equiv e.symm)
  have hw : cohenLenstraWeight p 0 A = cohenLenstraWeight p 0 G := by
    have ha := Nat.card_congr (MulAut.congr e).toEquiv
    simpa only [cohenLenstraWeight, pow_zero, one_mul] using
      congrArg (fun k : ℕ => (∏' i : ℕ, (1 - (p : ℝ) ^ (-((i + 0 + 1 : ℕ) : ℤ)))) / (k : ℝ)) ha
  simpa only [iso_congr e, hw] using h

end OMA.R_CohenLenstraHeuristics_cohen_lenstra_imaginary_quadratic_p_sylow_conjecture_R1
