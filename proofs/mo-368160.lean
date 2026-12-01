import OMAStatements.S_mo_368160

namespace OMA.S_mo_368160

open MonoidAlgebra

/-- A subgroup which is a group retract of the ambient group does inherit
the normal complement property. -/
theorem hasRetraction_of_retract {F G H : Type*} [Field F] [Group G] [Group H]
    (i : H →* G) (r : G →* H) (hr : ∀ t, r (i t) = t)
    (hG : HasRetraction F G) : HasRetraction F H := by
  obtain ⟨f, hf⟩ := hG
  let m := mapDomainAlgHom F F i
  have hm (z : MonoidAlgebra F H) : augmentation F G (m z) = augmentation F H z := by
    induction z using induction_linear with
    | zero => simp
    | add _ _ h₁ h₂ => simp [h₁, h₂]
    | single g c => simp [m, augmentation]
  let s := (Units.map m.toMonoidHom).comp (normalizedUnits F H).subtype
  let n := s.codRestrict (normalizedUnits F G) (fun u => by
    apply Units.ext
    exact (hm (u.val : MonoidAlgebra F H)).trans (congrArg Units.val u.property))
  refine ⟨r.comp (f.comp n), fun t => ?_⟩
  have ht : n (basisUnits F H t) = basisUnits F G (i t) := by
    apply Subtype.ext
    apply Units.ext
    change m (single t 1) = single (i t) 1
    simp [m]
  change r (f (n (basisUnits F H t))) = t
  rw [ht, hf, hr]

private abbrev K := ZMod 2
private abbrev D := DihedralGroup 8
private abbrev R := MonoidAlgebra K D

private instance finiteRing : Finite R :=
  Finite.of_injective (fun x : R => (x.coeff : D → K))
    (fun _ _ h => coeff_injective (Finsupp.ext fun g => congrFun h g))

private theorem dihedralTwoGroup : IsPGroup 2 D :=
  IsPGroup.of_card (n := 4) (by rw [DihedralGroup.nat_card]; decide)

/-- A left-translation-invariant vector has constant coefficients.
Right multiplication therefore acts on it by the augmentation. -/
private theorem fixed_mul (v : R) (hv : ∀ g, of K D g * v = v) (z : R) :
    v * z = augmentation K D z • v := by
  have hc (g : D) : v.coeff g = v.coeff 1 := by
    have h := congrArg (fun t : R => t.coeff 1) (hv g⁻¹)
    change (single g⁻¹ (1 : K) * v).coeff 1 = v.coeff 1 at h
    simpa using h
  induction z using induction_linear with
  | zero => simp
  | add a b ha hb => simp [mul_add, ha, hb, add_smul]
  | single g c =>
    ext i
    simp [augmentation, hc (i * g⁻¹), hc i, mul_comm]

/-- A nonzero kernel of right multiplication would have a nonzero fixed
vector under the left action of the dihedral 2-group. -/
private theorem unit_of_aug_one (z : R) (hz : augmentation K D z = 1) : IsUnit z := by
  classical
  apply IsUnit.isUnit_iff_mulRight_bijective.mpr
  apply Finite.injective_iff_bijective.mp
  change Function.Injective (LinearMap.mulRight K z)
  apply LinearMap.ker_eq_bot.mp
  let W := (LinearMap.mulRight K z).ker
  by_contra hn
  have : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr hn
  let act : MulAction D W := {
    smul g w := ⟨of K D g * w.val, by
      change (of K D g * w.val) * z = 0
      rw [mul_assoc, show w.val * z = 0 from w.property, mul_zero]⟩
    one_smul w := Subtype.ext (by
      change of K D 1 * w.val = w.val
      rw [map_one, one_mul])
    mul_smul g h w := Subtype.ext (by
      change of K D (g * h) * w.val = of K D g * (of K D h * w.val)
      rw [map_mul, mul_assoc]) }
  have hc : 2 ∣ Nat.card W := by
    rw [Module.natCard_eq_pow_finrank (K := K), Nat.card_zmod]
    exact dvd_pow_self _ (Module.finrank_pos (R := K) (M := W)).ne'
  obtain ⟨v, hv, hne⟩ := dihedralTwoGroup.exists_fixed_point_of_prime_dvd_card_of_fixed_point
    W hc (a := (0 : W)) (fun g => Subtype.ext (mul_zero _))
  have hfix (g : D) : of K D g * v.val = v.val := congrArg Subtype.val (hv g)
  have h := fixed_mul v.val hfix z
  rw [hz, one_smul, show v.val * z = 0 from v.property] at h
  exact hne (Subtype.ext h)

private theorem aug_unit (u : Rˣ) : augmentation K D (u : R) = 1 := by
  exact (by decide : ∀ c : K, c ≠ 0 → c = 1) _
    (u.isUnit.map (augmentation K D).toRingHom).ne_zero

/-- Translation by one identifies the units, as a set, with the
augmentation kernel, a finite vector space over the two-element field. -/
private noncomputable def unitsEquivKer : Rˣ ≃ (augmentation K D).toLinearMap.ker where
  toFun u := ⟨(u : R) - 1, by
    change augmentation K D ((u : R) - 1) = 0
    simp [aug_unit]⟩
  invFun v := (unit_of_aug_one (v.val + 1) (by
    rw [map_add, show augmentation K D v.val = 0 from v.property, map_one, zero_add])).unit
  left_inv u := Units.ext (by simp)
  right_inv v := Subtype.ext (by simp)

private theorem ambientTwoGroup : IsPGroup 2 Rˣ := by
  apply IsPGroup.of_card (n := Module.finrank K (augmentation K D).toLinearMap.ker)
  rw [Nat.card_congr unitsEquivKer, Module.natCard_eq_pow_finrank (K := K), Nat.card_zmod]

/-- Evaluation at actual units extends linearly to their group algebra. -/
private theorem ambientSplits : HasRetraction K Rˣ := by
  let e := MonoidAlgebra.lift K R Rˣ (Units.coeHom R)
  refine ⟨(Units.map e.toMonoidHom).comp (normalizedUnits K Rˣ).subtype, fun u => ?_⟩
  apply Units.ext
  exact MonoidAlgebra.lift_of (Units.coeHom R) u

private abbrev a : D := DihedralGroup.r 1
private abbrev b : D := DihedralGroup.sr 0
private noncomputable abbrev A : R := MonoidAlgebra.single a 1
private noncomputable abbrev B : R := MonoidAlgebra.single b 1
private noncomputable abbrev X : R := 1 + A + B

private theorem augX : augmentation K D X = 1 := by
  simp [X, A, B, augmentation]
  decide

/-- Compute one coefficient at a time using right translation by a basis
element. The resulting finite identities involve only D and ZMod 2. -/
private theorem ringRelations :
    X * B * X * B = B * X * B * X ∧
    B * A * X * X * A = A * X * X * A * B ∧
    X * A * X * B * A = A * B * X * A * X := by
  refine ⟨?_, ?_, ?_⟩ <;> ext i <;>
    simp only [X, A, B, mul_add, mul_one, coeff_add, Finsupp.add_apply,
      coeff_mul_single_apply, MonoidAlgebra.one_def, coeff_single, Finsupp.single_apply] <;>
    revert i <;> decide

private theorem dihedralFails : ¬ HasRetraction K D := by
  rintro ⟨f, hf⟩
  let x : normalizedUnits K D := ⟨(unit_of_aug_one X augX).unit, Units.ext augX⟩
  let a' := basisUnits K D a
  let b' := basisUnits K D b
  obtain ⟨rel₁, rel₂, rel₃⟩ := ringRelations
  have h₁ : x * b' * x * b' = b' * x * b' * x :=
    Subtype.ext (Units.ext rel₁)
  have h₂ : b' * a' * x * x * a' = a' * x * x * a' * b' :=
    Subtype.ext (Units.ext rel₂)
  have h₃ : x * a' * x * b' * a' = a' * b' * x * a' * x :=
    Subtype.ext (Units.ext rel₃)
  replace h₁ := congrArg f h₁
  replace h₂ := congrArg f h₂
  replace h₃ := congrArg f h₃
  simp only [map_mul, a', b', hf] at h₁ h₂ h₃
  exact (by decide : ∀ y : D,
    y*b*y*b = b*y*b*y → b*a*y*y*a = a*y*y*a*b → y*a*y*b*a = a*b*y*a*y → False)
    (f x) h₁ h₂ h₃

end OMA.S_mo_368160

open OMA.S_mo_368160 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_368160.main) := by
  intro h
  apply dihedralFails
  exact h 2 K (Nat.card_zmod 2) Rˣ ambientTwoGroup ambientSplits D
    (MonoidAlgebra.of K D).toHomUnits (fun _ _ e => MonoidAlgebra.of_injective
      (congrArg Units.val e))
