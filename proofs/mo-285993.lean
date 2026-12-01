import OMAStatements.S_mo_285993

namespace OMA.S_mo_285993

open scoped BigOperators Classical
open Representation

variable {G V : Type*} [Group G] [Fintype G] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ G V)

private lemma phi_apply_eq_sum (f : G → ℂ) (x : G) :
    phi G f x = ∑ g : G, f g := by
  exact ((Group.mulRight_bijective x).comp inv_involutive.bijective).sum_comp f

private lemma sum_by_class (rep : (K : ConjClasses G) → K.carrier) :
    (∑ K : ConjClasses G, (Fintype.card K.carrier : ℂ) * ρ.character (rep K)) =
      ∑ x : G, ρ.character x := by
  rw [← Fintype.sum_fiberwise ConjClasses.mk ρ.character]
  refine Finset.sum_congr rfl fun K _ => ?_
  have hc := Fintype.card_congr (Equiv.subtypeEquivRight
    (fun x : G => ConjClasses.mem_carrier_iff_mk_eq (a := x) (b := K)))
  rw [hc]
  have heq (x : {x : G // ConjClasses.mk x = K}) :
      ρ.character x.val = ρ.character (rep K) := by
    have h := x.property.trans (ConjClasses.mem_carrier_iff_mk_eq.mp (rep K).property).symm
    obtain ⟨t, ht⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp h)
    rw [← ht, ρ.char_conj]
  simp [heq, nsmul_eq_mul]

/-- Schur's lemma applied to the sum of all representing matrices. Taking traces
after right multiplication by ρ(x) identifies the same total with c χ(x) for every x. -/
private lemma exists_scalar [ρ.IsIrreducible] :
    ∃ c : ℂ, ∀ x : G, (∑ g : G, ρ.character g) = c * ρ.character x := by
  let A : Module.End ℂ V := ∑ g : G, ρ g
  have hR (x : G) : A * ρ x = A := by
    simp only [A, Finset.sum_mul, ← ρ.map_mul]
    exact (Group.mulRight_bijective x).sum_comp ρ
  have hL (x : G) : ρ x * A = A := by
    simp only [A, Finset.mul_sum, ← ρ.map_mul]
    exact (Group.mulLeft_bijective x).sum_comp ρ
  let T : IntertwiningMap ρ ρ := ⟨A, fun x => (hR x).trans (hL x).symm⟩
  obtain ⟨c, hc⟩ :=
    IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed.2 T
  have hA : c • (1 : Module.End ℂ V) = A :=
    congrArg (fun F : IntertwiningMap ρ ρ => F.toLinearMap) hc
  refine ⟨c, fun x => ?_⟩
  calc
    (∑ g : G, ρ.character g) = LinearMap.trace ℂ V A := by
      simp [A, Representation.character]
    _ = LinearMap.trace ℂ V (A * ρ x) := congrArg _ (hR x).symm
    _ = c * ρ.character x := by rw [← hA]; simp [Representation.character]

end OMA.S_mo_285993

open OMA.S_mo_285993 in
theorem OMA.solution : type_of% @OMA.S_mo_285993.main := by
  intro G V _ _ _ _ _ ρ _ rep
  classical
  letI : Nontrivial V := IsSimpleModule.nontrivial (MonoidAlgebra ℂ G) ρ.asModule
  have hd : ρ.character 1 ≠ 0 := by
    rw [ρ.char_one]
    exact_mod_cast (Module.finrank_pos (R := ℂ) (M := V)).ne'
  obtain ⟨c, hc⟩ := exists_scalar ρ
  refine ⟨fun h => hd (congrFun h 1), ?_, ?_⟩
  · have hcoef : (∑ K : ConjClasses G,
        (Fintype.card K.carrier : ℂ) * ρ.character (rep K) / ρ.character 1) = c := by
      rw [← Finset.sum_div, sum_by_class ρ rep, hc 1, mul_div_cancel_right₀ _ hd]
    funext x
    simpa only [hcoef, Pi.smul_apply, smul_eq_mul, phi_apply_eq_sum] using hc x
  · intro g h
    simp only [phi_apply_eq_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hn : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    field_simp

