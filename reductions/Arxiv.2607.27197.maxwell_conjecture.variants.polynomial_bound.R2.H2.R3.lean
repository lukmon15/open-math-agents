import OMAReductions.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R2

/-! Classify equilibria by the signs and directions of the charges with
significant inverse-cube weight. -/
namespace OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R2_H2_R3

open Arxiv.«2607.27197»
open scoped RealInnerProductSpace

/-- Count equilibria where all significant directions lie in one narrow
double cone and the corresponding charges have a common sign. -/
def H1 : Prop :=
  ∃ C d : ℕ, ∀ (n : ℕ), 0 < n → ∀ (q : Fin n → ℝ)
    (a : Fin n → EuclideanSpace ℝ (Fin 3)), (∀ j, q j ≠ 0) →
    {x ∈ equilibria q a |
      ∃ (p : Fin n) (v : EuclideanSpace ℝ (Fin 3)) (sg : ℝ), ‖v‖ = 1 ∧ |sg| = 1 ∧
        ((1/1024 : ℝ)/n)*(|q p|/‖x-a p‖^3) ≤ |q p|/‖x-a p‖^3 ∧
        ∀ i, ((1/1024 : ℝ)/n)*(|q p|/‖x-a p‖^3) ≤ |q i|/‖x-a i‖^3 →
          0 ≤ sg*q i ∧ (15/16 : ℝ)*‖x-a i‖ ≤ |inner ℝ v (x-a i)|}.encard ≤
      (C*n^d : ℕ)

/-- Count equilibria where a significant direction makes an angle outside
the narrow double cone about a maximal-weight source displacement. -/
def H2 : Prop :=
  ∃ C d : ℕ, ∀ (n : ℕ), 0 < n → ∀ (q : Fin n → ℝ)
    (a : Fin n → EuclideanSpace ℝ (Fin 3)), Function.Injective a → (∀ j, q j ≠ 0) →
    (∀ x ∈ equilibria q a, HasNondegenerateHessianAt (potential q a) x) →
    affineSpan ℝ (Set.range a) = ⊤ →
    ∀ (k : ℕ) (T : Finset (EuclideanSpace ℝ (Fin 3))), T.card = k →
    (∀ x ∈ T, x ∈ equilibria q a) →
    (∀ (m : ℕ), 0 < m → m < n → ∀ (p : Fin m → ℝ) (b : Fin m → EuclideanSpace ℝ (Fin 3)),
      Function.Injective b → (∀ j, p j ≠ 0) →
      (∀ x ∈ equilibria p b, HasNondegenerateHessianAt (potential p b) x) →
      affineSpan ℝ (Set.range b) = ⊤ → (equilibria p b).encard < (k : ℕ∞)) →
    {x ∈ (T : Set (EuclideanSpace ℝ (Fin 3))) | ∃ p : Fin n,
      (∀ j, |q j|/‖x-a j‖^3 ≤ |q p|/‖x-a p‖^3) ∧
      ∃ i : Fin n, ((1/1024 : ℝ)/n)*(|q p|/‖x-a p‖^3) ≤ |q i|/‖x-a i‖^3 ∧
        |inner ℝ (‖x-a p‖⁻¹ • (x-a p)) (x-a i)| < (15/16 : ℝ)*‖x-a i‖}.encard ≤
      (C*n^d : ℕ)

/-- Count equilibria where significant directions lie in the narrow double
cone about a maximal-weight source, with both charge signs represented. -/
def H3 : Prop :=
  ∃ C d : ℕ, ∀ (n : ℕ), 0 < n → ∀ (q : Fin n → ℝ)
    (a : Fin n → EuclideanSpace ℝ (Fin 3)), Function.Injective a → (∀ j, q j ≠ 0) →
    (∀ x ∈ equilibria q a, HasNondegenerateHessianAt (potential q a) x) →
    affineSpan ℝ (Set.range a) = ⊤ →
    ∀ (k : ℕ) (T : Finset (EuclideanSpace ℝ (Fin 3))), T.card = k →
    (∀ x ∈ T, x ∈ equilibria q a) →
    (∀ (m : ℕ), 0 < m → m < n → ∀ (p : Fin m → ℝ) (b : Fin m → EuclideanSpace ℝ (Fin 3)),
      Function.Injective b → (∀ j, p j ≠ 0) →
      (∀ x ∈ equilibria p b, HasNondegenerateHessianAt (potential p b) x) →
      affineSpan ℝ (Set.range b) = ⊤ → (equilibria p b).encard < (k : ℕ∞)) →
    {x ∈ (T : Set (EuclideanSpace ℝ (Fin 3))) | ∃ p : Fin n,
      (∀ j, |q j|/‖x-a j‖^3 ≤ |q p|/‖x-a p‖^3) ∧
      (∀ i, ((1/1024 : ℝ)/n)*(|q p|/‖x-a p‖^3) ≤ |q i|/‖x-a i‖^3 →
        (15/16 : ℝ)*‖x-a i‖ ≤ |inner ℝ (‖x-a p‖⁻¹ • (x-a p)) (x-a i)|) ∧
      ∃ i : Fin n, ((1/1024 : ℝ)/n)*(|q p|/‖x-a p‖^3) ≤ |q i|/‖x-a i‖^3 ∧
        q p * q i < 0}.encard ≤ (C*n^d : ℕ)

section Proof

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → H3 →
    OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R2.H2 := by
  rintro ⟨C1,d1,h1⟩ ⟨C2,d2,h2⟩ ⟨C3,d3,h3⟩
  let d := max d1 (max d2 d3)
  refine ⟨C1+C2+C3,d,?_⟩
  classical
  intro N hN Q a₀ ha₀ hQ hm₀ hspan₀
  let K := (C1+C2+C3)*N^d
  by_contra! hcontra
  have hk : ((K+1 : ℕ) : ℕ∞) ≤ (equilibria Q a₀).encard :=
    ENat.natCast_add_one_le_iff.mpr hcontra
  let witness (m : ℕ) : Prop := 0 < m ∧
    ∃ (p : Fin m → ℝ) (b : Fin m → EuclideanSpace ℝ (Fin 3)),
      Function.Injective b ∧ (∀ j, p j ≠ 0) ∧
      (∀ x ∈ equilibria p b, HasNondegenerateHessianAt (potential p b) x) ∧
      affineSpan ℝ (Set.range b) = ⊤ ∧ ((K+1 : ℕ) : ℕ∞) ≤ (equilibria p b).encard
  have hNw : witness N := ⟨hN,Q,a₀,ha₀,hQ,hm₀,hspan₀,hk⟩
  have hex : ∃ m, witness m := ⟨N,hNw⟩
  let n := Nat.find hex
  have hle : n ≤ N := Nat.find_min' hex hNw
  obtain ⟨hn,q,a,ha,hq,hm,hspan,hncount⟩ := Nat.find_spec hex
  have hleast (m : ℕ) (hmpos : 0 < m) (hlt : m < n)
      (p : Fin m → ℝ) (b : Fin m → EuclideanSpace ℝ (Fin 3))
      (hb : Function.Injective b) (hp : ∀ j,p j ≠ 0)
      (hm' : ∀ x ∈ equilibria p b, HasNondegenerateHessianAt (potential p b) x)
      (hs : affineSpan ℝ (Set.range b) = ⊤) :
      (equilibria p b).encard < ((K+1 : ℕ) : ℕ∞) := by
    by_contra! h
    exact (Nat.not_le_of_gt hlt) (Nat.find_min' hex ⟨hmpos,p,b,hb,hp,hm',hs,h⟩)
  obtain ⟨S,hS,hcard⟩ := Set.exists_subset_encard_eq hncount
  have hfin := Set.finite_of_encard_eq_coe hcard
  let T := hfin.toFinset
  have hT : T.card = K+1 := by
    exact_mod_cast hfin.encard_eq_coe_toFinset_card.symm.trans hcard
  have hsub : ∀ x ∈ T,x ∈ equilibria q a := fun x hx => hS (hfin.mem_toFinset.mp hx)
  let W (x : EuclideanSpace ℝ (Fin 3)) (j : Fin n) := |q j|/‖x-a j‖^3
  let sig x p i := ((1/1024 : ℝ)/n)*W x p ≤ W x i
  let u (x : EuclideanSpace ℝ (Fin 3)) (p : Fin n) := ‖x-a p‖⁻¹ • (x-a p)
  let cone x (v : EuclideanSpace ℝ (Fin 3)) i :=
    (15/16 : ℝ)*‖x-a i‖ ≤ |inner ℝ v (x-a i)|
  let A := {x ∈ equilibria q a | ∃ (p : Fin n) (v : EuclideanSpace ℝ (Fin 3)) (sg : ℝ),
      ‖v‖=1 ∧ |sg|=1 ∧ sig x p p ∧ ∀ i,sig x p i → 0 ≤ sg * q i ∧ cone x v i}
  let B := {x ∈ (T : Set (EuclideanSpace ℝ (Fin 3))) | ∃ p : Fin n, (∀ j, W x j ≤ W x p) ∧
      ∃ i : Fin n, sig x p i ∧ |inner ℝ (u x p) (x-a i)| < (15/16 : ℝ)*‖x-a i‖}
  let C := {x ∈ (T : Set (EuclideanSpace ℝ (Fin 3))) | ∃ p : Fin n, (∀ j, W x j ≤ W x p) ∧
      (∀ i, sig x p i → cone x (u x p) i) ∧ ∃ i, sig x p i ∧ q p*q i<0}
  have hcover : (T : Set (EuclideanSpace ℝ (Fin 3))) ⊆ A ∪ B ∪ C := by
    intro x hx
    have hxe := hsub x hx
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    let _ : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
    obtain ⟨p,_,hp⟩ := Finset.exists_max_image Finset.univ (W x) Finset.univ_nonempty
    have hpmax (j : Fin n) : W x j ≤ W x p := hp j (Finset.mem_univ j)
    have hself : sig x p p := by
      have hdiv : ((1/1024 : ℝ)/n) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
      have hW : 0 ≤ W x p := by dsimp [W]; positivity
      exact (mul_le_mul_of_nonneg_right hdiv hW).trans_eq (one_mul _)
    by_cases hcone : ∀ i, sig x p i → cone x (u x p) i
    · by_cases hmix : ∃ i, sig x p i ∧ q p*q i<0
      · exact Or.inr ⟨hx,p,hpmax,hcone,hmix⟩
      · apply Or.inl ∘ Or.inl
        have haway : x ≠ a p := fun he => hxe.1 ⟨p,he.symm⟩
        have hnrm : 0 < ‖x-a p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr haway)
        have hv : ‖u x p‖ = 1 := by
          rw [show u x p = ‖x-a p‖⁻¹ • (x-a p) from rfl, norm_smul, Real.norm_eq_abs,
            abs_of_pos (inv_pos.mpr hnrm), inv_mul_cancel₀ hnrm.ne']
        have hnon (i : Fin n) (hi : sig x p i) : 0 ≤ q p*q i :=
          le_of_not_gt (fun h => hmix ⟨i,hi,h⟩)
        rcases lt_or_gt_of_ne (hq p) with hneg | hpos
        · refine ⟨hxe,p,u x p,-1,hv,by norm_num,hself,?_⟩
          intro i hi
          refine ⟨?_,hcone i hi⟩
          have hqle : q i ≤ 0 := le_of_not_gt (fun h =>
            (not_lt_of_ge (hnon i hi)) (mul_neg_of_neg_of_pos hneg h))
          linarith
        · refine ⟨hxe,p,u x p,1,hv,by norm_num,hself,?_⟩
          intro i hi
          exact ⟨by simpa using (nonneg_of_mul_nonneg_right (hnon i hi) hpos),hcone i hi⟩
    · push Not at hcone
      obtain ⟨i,hi,hang⟩ := hcone
      exact Or.inl (Or.inr ⟨hx,p,hpmax,i,hi,lt_of_not_ge hang⟩)
  have ha' : A.encard ≤ ((C1*n^d1 : ℕ) : ℕ∞) := h1 n hn q a hq
  have hb' : B.encard ≤ ((C2*n^d2 : ℕ) : ℕ∞) := h2 n hn q a ha hq hm hspan _ T hT hsub hleast
  have hc' : C.encard ≤ ((C3*n^d3 : ℕ) : ℕ∞) := h3 n hn q a ha hq hm hspan _ T hT hsub hleast
  have hpowers : ∀ j ≤ d, n^j ≤ n^d :=
    fun j hj => Nat.pow_le_pow_right (by omega) hj
  have hd1 : d1 ≤ d := le_max_left _ _
  have hd2 : d2 ≤ d := (le_max_left _ _).trans (le_max_right _ _)
  have hd3 : d3 ≤ d := (le_max_right _ _).trans (le_max_right _ _)
  have hx1 := Nat.mul_le_mul_left C1 (hpowers _ hd1)
  have hx2 := Nat.mul_le_mul_left C2 (hpowers _ hd2)
  have hx3 := Nat.mul_le_mul_left C3 (hpowers _ hd3)
  have ha'' : A.encard ≤ ((C1*n^d : ℕ) : ℕ∞) := ha'.trans (by exact_mod_cast hx1)
  have hb'' : B.encard ≤ ((C2*n^d : ℕ) : ℕ∞) := hb'.trans (by exact_mod_cast hx2)
  have hc'' : C.encard ≤ ((C3*n^d : ℕ) : ℕ∞) := hc'.trans (by exact_mod_cast hx3)
  have hcCount : (T : Set (EuclideanSpace ℝ (Fin 3))).encard ≤
      (((C1+C2+C3)*n^d : ℕ) : ℕ∞) := by
    calc
      _ ≤ (A ∪ B ∪ C).encard := Set.encard_mono hcover
      _ ≤ A.encard+B.encard+C.encard :=
        (Set.encard_union_le _ _).trans (add_le_add_left (Set.encard_union_le _ _) _)
      _ ≤ ((C1*n^d : ℕ) : ℕ∞)+((C2*n^d : ℕ) : ℕ∞)+((C3*n^d : ℕ) : ℕ∞) :=
        add_le_add (add_le_add ha'' hb'') hc''
      _ = _ := by rw [add_mul,add_mul]; simp
  have hmono : (C1+C2+C3)*n^d ≤ K :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hle d)
  have hbad := hcCount.trans (show (((C1+C2+C3)*n^d : ℕ) : ℕ∞) ≤ (K : ℕ∞) by
    exact_mod_cast hmono)
  have hbadN : T.card ≤ K := by exact_mod_cast hbad
  omega

end Proof

end OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R2_H2_R3
