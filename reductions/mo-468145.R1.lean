import OMAStatements.S_mo_468145

/-! View the Manin relations as the vanishing of the coefficients of the
commutator of two linear matrix pencils. Once the two coefficients A,B of the
first pencil are fixed, the remaining pencil belongs to a vector subspace.
Thus its contribution is q to the nullity, not a count over four-tuples.
Separate the commuting locus of (A,B) from its complement. -/
namespace OMA.R_mo_468145_R1
open OMA.S_mo_468145 Classical
universe u
noncomputable section

/-- Nullity-weighted enumeration on the commuting locus. -/
def H1 : Prop := ∀ n : ℕ, ∃ P : Polynomial ℚ, ∀ (K : Type) [Field K] [Fintype K],
    let V := Matrix (Fin n) (Fin n) K
    (↑(∑ X : V × V, if X.1*X.2 = X.2*X.1 then (Fintype.card K) ^
      Module.finrank K (Submodule.span K {Y : V × V | X.1*Y.1=Y.1*X.1 ∧
        X.2*Y.2=Y.2*X.2 ∧ X.1*Y.2-Y.2*X.1=Y.1*X.2-X.2*Y.1}) else 0) : ℚ) =
      P.eval (Fintype.card K : ℚ)

/-- Nullity-weighted enumeration off the commuting locus. -/
def H2 : Prop := ∀ n : ℕ, ∃ P : Polynomial ℚ, ∀ (K : Type) [Field K] [Fintype K],
    let V := Matrix (Fin n) (Fin n) K
    (↑(∑ X : V × V, if X.1*X.2 = X.2*X.1 then 0 else (Fintype.card K) ^
      Module.finrank K (Submodule.span K {Y : V × V | X.1*Y.1=Y.1*X.1 ∧
        X.2*Y.2=Y.2*X.2 ∧ X.1*Y.2-Y.2*X.1=Y.1*X.2-X.2*Y.1})) : ℚ) =
      P.eval (Fintype.card K : ℚ)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem main : H1 → H2 → type_of% @OMA.S_mo_468145.main := by
  intro h₁ h₂ n
  obtain ⟨P,hP⟩ := h₁ n
  obtain ⟨Q,hQ⟩ := h₂ n
  refine ⟨P+Q,?_⟩
  intro F _ _
  classical
  let K := Shrink.{0} F
  let E : K ≃+* F := Shrink.ringEquiv.{0,_} F
  letI : Fintype K := Fintype.ofEquiv F E.symm.toEquiv
  let R := E.mapMatrix (m := Fin n)
  have transport : Nat.card {M : Fin 4 → Matrix (Fin n) (Fin n) F // ManinRelations M} =
      Nat.card {M : Fin 4 → Matrix (Fin n) (Fin n) K // ManinRelations M} := by
    apply Nat.card_congr
    refine Equiv.subtypeEquiv (Equiv.piCongrRight fun _ : Fin 4 => R.symm.toEquiv) ?_
    intro M
    change ManinRelations M ↔ ManinRelations (fun i => R.symm (M i))
    unfold ManinRelations
    simp only [← map_mul, ← map_sub, EmbeddingLike.apply_eq_iff_eq]
  rw [transport, ← Fintype.card_congr E.toEquiv]
  let V := Matrix (Fin n) (Fin n) K
  let S (X : V × V) := {Y : V × V | X.1*Y.1=Y.1*X.1 ∧
    X.2*Y.2=Y.2*X.2 ∧ X.1*Y.2-Y.2*X.1=Y.1*X.2-X.2*Y.1}
  let W (X : V × V) : Submodule K (V × V) := {
    carrier := S X
    zero_mem' := by simp [S]
    add_mem' := by
      rintro Y Z ⟨h₁,h₂,h₃⟩ ⟨k₁,k₂,k₃⟩
      change X.1*(Y.1+Z.1)=(Y.1+Z.1)*X.1 ∧ X.2*(Y.2+Z.2)=(Y.2+Z.2)*X.2 ∧ _
      refine ⟨by rw [mul_add,add_mul,h₁,k₁],by rw [mul_add,add_mul,h₂,k₂],?_⟩
      change X.1*(Y.2+Z.2)-(Y.2+Z.2)*X.1=(Y.1+Z.1)*X.2-X.2*(Y.1+Z.1)
      simp only [mul_add,add_mul]
      rw [show X.1*Y.2 + X.1*Z.2 - (Y.2*X.1 + Z.2*X.1) =
          (X.1*Y.2-Y.2*X.1)+(X.1*Z.2-Z.2*X.1) by abel,h₃,k₃]
      abel
    smul_mem' := by
      rintro s Y ⟨h₁,h₂,h₃⟩
      change X.1*(s • Y.1)=(s • Y.1)*X.1 ∧ X.2*(s • Y.2)=(s • Y.2)*X.2 ∧ _
      refine ⟨by rw [mul_smul_comm,smul_mul_assoc,h₁],by rw [mul_smul_comm,smul_mul_assoc,h₂],?_⟩
      change X.1*(s • Y.2)-(s • Y.2)*X.1=(s • Y.1)*X.2-X.2*(s • Y.1)
      rw [mul_smul_comm,smul_mul_assoc,smul_mul_assoc,mul_smul_comm,← smul_sub,← smul_sub,h₃] }
  have hspan (X : V × V) : Submodule.span K (S X) = W X := by
    change Submodule.span K (W X : Set (V × V)) = W X
    exact Submodule.span_eq (W X)
  let equiv : {M : Fin 4 → V // ManinRelations M} ≃ (Σ X : V × V, W X) := {
    toFun := fun M => ⟨(M.1 0,M.1 1),⟨(M.1 2,M.1 3),M.2⟩⟩
    invFun := fun Y => ⟨![Y.1.1,Y.1.2,Y.2.1.1,Y.2.1.2],Y.2.2⟩
    left_inv := by intro M; apply Subtype.ext; funext i; fin_cases i <;> rfl
    right_inv := by rintro ⟨⟨A,B⟩,⟨⟨C,D⟩,h⟩⟩; rfl }
  let f (X : V × V) := Fintype.card K ^ Module.finrank K (Submodule.span K (S X))
  have total : Nat.card {M : Fin 4 → V // ManinRelations M} = ∑ X, f X := by
    rw [Nat.card_congr equiv, Nat.card_sigma]
    apply Finset.sum_congr rfl
    intro X _
    change Nat.card (W X) = Fintype.card K ^ Module.finrank K (Submodule.span K (S X))
    rw [hspan, Module.natCard_eq_pow_finrank (K := K) (V := W X), Nat.card_eq_fintype_card]
  have split : ∑ X, f X = (∑ X : V × V, if X.1*X.2=X.2*X.1 then f X else 0) +
      (∑ X : V × V, if X.1*X.2=X.2*X.1 then 0 else f X) := by
    rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl
    intro X _; split_ifs <;> simp
  rw [total,split,Nat.cast_add,Polynomial.eval_add]
  exact congrArg₂ (·+·) (hP K) (hQ K)
end
end OMA.R_mo_468145_R1
