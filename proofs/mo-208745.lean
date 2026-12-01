import OMAStatements.S_mo_208745

/-
Adapted for Lean 4.33.1 from Naganori Yamaguchi's NYLL, commit 6db4fce.
https://github.com/n-yamaguchi-0729/NYLL/tree/6db4fce/Nyll/GaloisCohomology/GroupTheory
The Augmentation, Transfer.RelativeAugmentation and Transfer.Witt modules
are combined below, followed by the specialization to a finite group.

Copyright (c) 2026 Naganori Yamaguchi. All rights reserved.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
Released under the Apache License, Version 2.0, reproduced here.

Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "{}"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright {yyyy} {name of copyright owner}

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.
-/

/-!
# Integral group-ring augmentation

This file develops the actual augmentation quotient `I_G / I_G²` used in
the transfer/augmentation comparison. It is kept separate from the transfer calculation so
that the group-ring identities can be reused in the proof of Witt's
transfer theorem.
-/

open scoped Pointwise

noncomputable section

namespace GroupTheory
namespace Augmentation

variable (G : Type*) [Group G]

/-- The integral group ring `ℤ[G]`. -/
abbrev IntegralGroupRing := MonoidAlgebra ℤ G

/-- The augmentation homomorphism `ℤ[G] → ℤ`. -/
def augmentation : IntegralGroupRing G →+* ℤ :=
  MonoidAlgebra.liftNCRingHom
    (RingHom.id ℤ) (1 : G →* ℤ)
    (fun _ _ => mul_comm _ _)

@[simp]
theorem augmentation_single (g : G) (n : ℤ) :
    augmentation G (MonoidAlgebra.single g n) = n := by
  change MonoidAlgebra.liftNC (RingHom.id ℤ : ℤ →+ ℤ)
    (1 : G → ℤ) (MonoidAlgebra.single g n) = n
  rw [MonoidAlgebra.liftNC_single]
  simp only [Pi.one_apply, mul_one]
  rfl

/-- The augmentation is the sum of the coefficients. -/
theorem augmentation_apply (x : IntegralGroupRing G) :
    augmentation G x = x.coeff.sum (fun _ n => n) := by
  classical
  conv_lhs => rw [← MonoidAlgebra.sum_coeff_single x]
  rw [map_finsuppSum]
  simp

/-- The augmentation ideal `I_G`. -/
def ideal : TwoSidedIdeal (IntegralGroupRing G) :=
  TwoSidedIdeal.ker (augmentation G)

theorem mem_ideal_iff (x : IntegralGroupRing G) :
    x ∈ ideal G ↔ augmentation G x = 0 := by
  rfl

/-- The underlying additive subgroup of a two-sided ideal. -/
def underlyingAddSubgroup
    {R : Type*} [NonUnitalNonAssocRing R]
    (I : TwoSidedIdeal R) : AddSubgroup R where
  carrier := I
  zero_mem' := I.zero_mem
  add_mem' := I.add_mem
  neg_mem' := I.neg_mem

/-- The product ideal `I_G²`, generated by products of two augmentation
elements. -/
def square : TwoSidedIdeal (IntegralGroupRing G) :=
  TwoSidedIdeal.span
    {z | ∃ x ∈ ideal G, ∃ y ∈ ideal G, z = x * y}

theorem square_le_ideal :
    square G ≤ ideal G := by
  rw [square, TwoSidedIdeal.span_le]
  rintro z ⟨x, hx, y, hy, rfl⟩
  exact (ideal G).mul_mem_right x y hx

/-- `I_G²` as an additive subgroup of `I_G`. -/
def squareInIdeal : AddSubgroup (ideal G) where
  carrier := {x | (x : IntegralGroupRing G) ∈ square G}
  zero_mem' := (square G).zero_mem
  add_mem' := (square G).add_mem
  neg_mem' := (square G).neg_mem

/-- Membership in `I_G²`, expressed after forgetting the ambient
augmentation-ideal subtype. -/
@[simp]
theorem mem_squareInIdeal_iff (x : ideal G) :
    x ∈ squareInIdeal G ↔
      (x : IntegralGroupRing G) ∈ square G :=
  Iff.rfl

/-- The augmentation quotient `I_G / I_G²`. -/
abbrev Quotient :=
  (ideal G) ⧸ squareInIdeal G

/-- The element `g - 1` of the augmentation ideal. -/
def deltaElement (g : G) : ideal G :=
  ⟨MonoidAlgebra.single g 1 -
      MonoidAlgebra.single (1 : G) 1, by
    rw [mem_ideal_iff, map_sub]
    simp⟩

@[simp]
theorem deltaElement_val (g : G) :
    (deltaElement G g : IntegralGroupRing G) =
      MonoidAlgebra.single g 1 -
        MonoidAlgebra.single (1 : G) 1 :=
  rfl

/-- The canonical expression of an augmentation-zero group-ring element
as a finite integral linear combination of the differences `g - 1`. -/
def deltaCombination (x : IntegralGroupRing G) :
    IntegralGroupRing G :=
  ∑ g ∈ x.coeff.support,
    x.coeff g •
      (MonoidAlgebra.single g 1 -
        MonoidAlgebra.single (1 : G) 1)

theorem deltaCombination_eq_of_mem_ideal
    (x : IntegralGroupRing G) (hx : x ∈ ideal G) :
    deltaCombination G x = x := by
  classical
  have hsum : x.coeff.sum (fun _ n => n) = 0 := by
    rw [← augmentation_apply]
    exact hx
  have hcoeff :
      ∑ g ∈ x.coeff.support, x.coeff g = 0 := by
    simpa [Finsupp.sum] using hsum
  have hfirst :
      ∑ g ∈ x.coeff.support,
          x.coeff g • MonoidAlgebra.single g (1 : ℤ) =
        x := by
    calc
      ∑ g ∈ x.coeff.support,
          x.coeff g • MonoidAlgebra.single g (1 : ℤ) =
          x.coeff.sum MonoidAlgebra.single := by
            rw [Finsupp.sum]
            apply Finset.sum_congr rfl
            intro g _
            simp [MonoidAlgebra.smul_single]
      _ = x := MonoidAlgebra.sum_coeff_single x
  unfold deltaCombination
  simp_rw [smul_sub]
  rw [Finset.sum_sub_distrib, hfirst]
  calc
    x -
        ∑ g ∈ x.coeff.support,
          x.coeff g •
            MonoidAlgebra.single (1 : G) (1 : ℤ) =
      x -
        (∑ g ∈ x.coeff.support, x.coeff g) •
          MonoidAlgebra.single (1 : G) (1 : ℤ) := by
            rw [Finset.sum_smul]
    _ = x := by rw [hcoeff, zero_smul, sub_zero]

/-- The same finite combination, now intrinsically valued in `I_G`. -/
def deltaCombinationElement (x : IntegralGroupRing G) :
    ideal G :=
  ∑ g ∈ x.coeff.support, x.coeff g • deltaElement G g

@[simp]
theorem deltaCombinationElement_val
    (x : IntegralGroupRing G) :
    (deltaCombinationElement G x : IntegralGroupRing G) =
      deltaCombination G x :=
  by
    simp [deltaCombinationElement, deltaCombination]

theorem deltaCombinationElement_eq_of_mem_ideal
    (x : IntegralGroupRing G) (hx : x ∈ ideal G) :
    deltaCombinationElement G x = ⟨x, hx⟩ := by
  apply Subtype.ext
  rw [deltaCombinationElement_val]
  exact deltaCombination_eq_of_mem_ideal G x hx

/-- The class of `g - 1` in `I_G / I_G²`. -/
def deltaClass (g : G) : Quotient G :=
  QuotientAddGroup.mk' (squareInIdeal G) (deltaElement G g)

@[simp]
theorem deltaClass_one :
    deltaClass G 1 = 0 := by
  apply (QuotientAddGroup.eq_zero_iff _).2
  rw [mem_squareInIdeal_iff]
  simpa only [deltaElement_val, sub_self] using (square G).zero_mem

/-- Modulo `I_G²`, the identity `δ(gh)=δg+δh` makes the augmentation
class a homomorphism from `G` to the additive quotient. -/
theorem deltaClass_mul (g h : G) :
    deltaClass G (g * h) =
      deltaClass G g + deltaClass G h := by
  apply (QuotientAddGroup.eq_iff_sub_mem).2
  rw [mem_squareInIdeal_iff]
  have hg : (deltaElement G g : IntegralGroupRing G) ∈ ideal G :=
    (deltaElement G g).property
  have hh : (deltaElement G h : IntegralGroupRing G) ∈ ideal G :=
    (deltaElement G h).property
  have hprod :
      (deltaElement G g : IntegralGroupRing G) *
          (deltaElement G h : IntegralGroupRing G) ∈
        square G :=
    TwoSidedIdeal.subset_span ⟨_, hg, _, hh, rfl⟩
  convert hprod using 1
  change
    (deltaElement G (g * h) : IntegralGroupRing G) -
        ((deltaElement G g : IntegralGroupRing G) +
          (deltaElement G h : IntegralGroupRing G)) =
      (deltaElement G g : IntegralGroupRing G) *
        (deltaElement G h : IntegralGroupRing G)
  simp only [deltaElement_val]
  have hsingle :
      MonoidAlgebra.single (g * h) (1 : ℤ) =
        MonoidAlgebra.single g 1 *
          MonoidAlgebra.single h 1 := by
    simp
  rw [hsingle]
  rw [← MonoidAlgebra.one_def]
  noncomm_ring

/-- Multiplicative spelling of `g ↦ δg`, convenient for passage through
the abelianization. -/
def deltaMonoidHom :
    G →* Multiplicative (Quotient G) where
  toFun g := Multiplicative.ofAdd (deltaClass G g)
  map_one' := by
    apply Multiplicative.toAdd.injective
    exact deltaClass_one G
  map_mul' g h := by
    apply Multiplicative.toAdd.injective
    exact deltaClass_mul G g h

/-- The augmentation class factors canonically through `Gᵃᵇ`. -/
def deltaAbelianization :
    Abelianization G →* Multiplicative (Quotient G) :=
  Abelianization.lift (deltaMonoidHom G)

@[simp]
theorem deltaAbelianization_of (g : G) :
    deltaAbelianization G (Abelianization.of g) =
      Multiplicative.ofAdd (deltaClass G g) :=
  rfl

/-- A finite preimage in `Gᵃᵇ` for the coefficient combination attached
to a group-ring element. -/
def deltaPreimage (x : IntegralGroupRing G) :
    Abelianization G :=
  ∏ g ∈ x.coeff.support,
    Abelianization.of g ^ x.coeff g

theorem deltaAbelianization_deltaPreimage
    (x : IntegralGroupRing G) (hx : x ∈ ideal G) :
    deltaAbelianization G (deltaPreimage G x) =
      Multiplicative.ofAdd
        (QuotientAddGroup.mk' (squareInIdeal G) ⟨x, hx⟩) := by
  apply Multiplicative.toAdd.injective
  change
    Multiplicative.toAdd
        (deltaAbelianization G (deltaPreimage G x)) =
      QuotientAddGroup.mk' (squareInIdeal G) ⟨x, hx⟩
  rw [deltaPreimage, map_prod]
  simp_rw [map_zpow, deltaAbelianization_of]
  change
    ∑ g ∈ x.coeff.support,
        x.coeff g • deltaClass G g =
      QuotientAddGroup.mk' (squareInIdeal G) ⟨x, hx⟩
  change
    ∑ g ∈ x.coeff.support,
        x.coeff g •
          QuotientAddGroup.mk' (squareInIdeal G)
            (deltaElement G g) =
      QuotientAddGroup.mk' (squareInIdeal G) ⟨x, hx⟩
  simp_rw [← map_zsmul]
  rw [← map_sum]
  change
    QuotientAddGroup.mk' (squareInIdeal G)
        (deltaCombinationElement G x) =
      QuotientAddGroup.mk' (squareInIdeal G) ⟨x, hx⟩
  rw [deltaCombinationElement_eq_of_mem_ideal G x hx]

/-- The augmentation map `Gᵃᵇ → I_G/I_G²` is surjective. -/
theorem deltaAbelianization_surjective :
    Function.Surjective (deltaAbelianization G) := by
  intro q
  change
    ∃ a : Abelianization G,
      deltaAbelianization G a =
        Multiplicative.ofAdd (Multiplicative.toAdd q)
  refine
    QuotientAddGroup.induction_on
      (Multiplicative.toAdd q) ?_
  intro x
  exact
    ⟨deltaPreimage G x.1,
      deltaAbelianization_deltaPreimage
        G x.1 x.2⟩

/-- A coefficient at `g` contributes that many copies of the class of
`g` in the abelianization. -/
def coefficientToAbelianization (g : G) :
    ℤ →+ Additive (Abelianization G) where
  toFun n := n • Additive.ofMul (Abelianization.of g)
  map_zero' := zero_zsmul _
  map_add' m n := add_zsmul _ m n

/-- Linearization of the integral group ring in the abelianization. -/
def linearization :
    IntegralGroupRing G →+ Additive (Abelianization G) :=
  ((Finsupp.liftAddHom
      (α := G) (M := ℤ)
      (N := Additive (Abelianization G)))
      (coefficientToAbelianization G)).comp
    MonoidAlgebra.coeffAddEquiv.toAddMonoidHom

@[simp]
theorem linearization_single (g : G) (n : ℤ) :
    linearization G (MonoidAlgebra.single g n) =
      n • Additive.ofMul (Abelianization.of g) := by
  simp [linearization, coefficientToAbelianization]

@[simp]
theorem linearization_deltaElement (g : G) :
    linearization G (deltaElement G g) =
      Additive.ofMul (Abelianization.of g) := by
  simp [deltaElement, linearization_single]

/-- Products of two basic augmentation differences vanish after
linearization. -/
theorem linearization_deltaElement_mul_deltaElement
    (g h : G) :
    linearization G
        ((deltaElement G g : IntegralGroupRing G) *
          (deltaElement G h : IntegralGroupRing G)) =
      0 := by
  simp [deltaElement, map_sub,
    MonoidAlgebra.single_mul_single, mul_sub, sub_mul]

/-- Linearization kills a product of two augmentation-zero elements. -/
theorem linearization_mul_eq_zero_of_mem_ideal
    (x y : IntegralGroupRing G)
    (hx : x ∈ ideal G) (hy : y ∈ ideal G) :
    linearization G (x * y) = 0 := by
  rw [← deltaCombination_eq_of_mem_ideal G x hx,
    ← deltaCombination_eq_of_mem_ideal G y hy]
  simp only [deltaCombination]
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro g hg
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro h hh
  rw [smul_mul_smul_comm, map_zsmul,
    ← deltaElement_val, ← deltaElement_val,
    linearization_deltaElement_mul_deltaElement, smul_zero]

/-- Linearization vanishes on the square of the augmentation ideal. -/
theorem linearization_eq_zero_of_mem_square
    (z : IntegralGroupRing G) (hz : z ∈ square G) :
    linearization G z = 0 := by
  have hstrong :
      ∀ z : IntegralGroupRing G,
        z ∈ square G →
          ∀ a b : IntegralGroupRing G,
            linearization G (a * z * b) = 0 := by
    intro z hz
    rw [square] at hz
    refine TwoSidedIdeal.span_induction
      (s :=
        {z | ∃ x ∈ ideal G, ∃ y ∈ ideal G, z = x * y})
      (p := fun z _ =>
        ∀ a b : IntegralGroupRing G,
          linearization G (a * z * b) = 0)
      ?_ ?_ ?_ ?_ ?_ ?_ hz
    · rintro z ⟨x, hx, y, hy, rfl⟩ a b
      simpa only [mul_assoc] using
        linearization_mul_eq_zero_of_mem_ideal G
          (a * x) (y * b)
          ((ideal G).mul_mem_left a x hx)
          ((ideal G).mul_mem_right y b hy)
    · intro a b
      simp
    · intro x y hx hy hlinx hliny a b
      simp [mul_add, add_mul, hlinx a b, hliny a b]
    · intro x hx hlin a b
      simp [hlin a b]
    · intro c x hx hlin a b
      simpa only [mul_assoc] using hlin (a * c) b
    · intro c x hx hlin a b
      simpa only [mul_assoc] using hlin a (c * b)
  simpa using hstrong z hz 1 1

/-- Linearization restricted to the augmentation ideal. -/
def linearizationOnIdeal :
    ideal G →+ Additive (Abelianization G) where
  toFun x := linearization G (x : IntegralGroupRing G)
  map_zero' := (linearization G).map_zero
  map_add' x y := (linearization G).map_add x y

/-- The inverse linearization map on `I_G/I_G²`. -/
def quotientLinearization :
    Quotient G →+ Additive (Abelianization G) :=
  QuotientAddGroup.lift
    (squareInIdeal G) (linearizationOnIdeal G) (by
      intro x hx
      apply AddMonoidHom.mem_ker.2
      exact linearization_eq_zero_of_mem_square G x hx)

@[simp]
theorem quotientLinearization_deltaClass (g : G) :
    quotientLinearization G (deltaClass G g) =
      Additive.ofMul (Abelianization.of g) := by
  exact linearization_deltaElement G g

/-- Multiplicative spelling of inverse linearization. -/
def quotientLinearizationMonoidHom :
    Multiplicative (Quotient G) →* Abelianization G :=
  (quotientLinearization G).toMultiplicativeLeft

@[simp]
theorem quotientLinearizationMonoidHom_deltaClass (g : G) :
    quotientLinearizationMonoidHom G
        (Multiplicative.ofAdd (deltaClass G g)) =
      Abelianization.of g := by
  exact congrArg Additive.toMul
    (quotientLinearization_deltaClass G g)

/-- Inverse linearization is a left inverse to the augmentation-class
map. -/
theorem quotientLinearizationMonoidHom_deltaAbelianization
    (a : Abelianization G) :
    quotientLinearizationMonoidHom G
        (deltaAbelianization G a) =
      a := by
  refine QuotientGroup.induction_on a ?_
  intro g
  exact quotientLinearizationMonoidHom_deltaClass G g

/-- The canonical augmentation-class map is injective. -/
theorem deltaAbelianization_injective :
    Function.Injective (deltaAbelianization G) := by
  intro a b hab
  have h := congrArg (quotientLinearizationMonoidHom G) hab
  rw [quotientLinearizationMonoidHom_deltaAbelianization G a,
    quotientLinearizationMonoidHom_deltaAbelianization G b] at h
  exact h

/-- The classical canonical isomorphism
`Gᵃᵇ ≃ I_G/I_G²`, in multiplicative notation on the target. -/
noncomputable def deltaAbelianizationEquiv :
    Abelianization G ≃* Multiplicative (Quotient G) :=
  MulEquiv.ofBijective (deltaAbelianization G)
    ⟨deltaAbelianization_injective G,
      deltaAbelianization_surjective G⟩

@[simp]
theorem deltaAbelianizationEquiv_apply (a : Abelianization G) :
    deltaAbelianizationEquiv G a =
      deltaAbelianization G a :=
  rfl

@[simp]
theorem deltaAbelianizationEquiv_of (g : G) :
    deltaAbelianizationEquiv G (Abelianization.of g) =
      Multiplicative.ofAdd (deltaClass G g) :=
  rfl

/-- Every commutator has zero augmentation class modulo `I_G²`. -/
theorem deltaClass_eq_zero_of_mem_commutator
    {g : G} (hg : g ∈ commutator G) :
    deltaClass G g = 0 := by
  have hker :
      g ∈ (deltaMonoidHom G).ker :=
    Abelianization.commutator_subset_ker
      (deltaMonoidHom G) hg
  have hone : deltaMonoidHom G g = 1 :=
    MonoidHom.mem_ker.mp hker
  exact congrArg Multiplicative.toAdd hone

end Augmentation
end GroupTheory

end

/-!
# Transfer and relative augmentation quotients

This file constructs the transfer on abelianizations and the concrete
relative augmentation quotient

`(I_H + I_G I_H) / I_G I_H`.

The two vertical augmentation maps in the transfer square are developed
from the integral group rings themselves.
-/

open scoped Pointwise

noncomputable section

namespace GroupTheory
namespace Transfer
namespace RelativeAugmentation

open GroupTheory.Augmentation
open Subgroup

variable {G : Type*} [Group G]

/-- Transfer from `G` to the abelianization of a finite-index subgroup. -/
noncomputable def transferToAbelianization
    (H : Subgroup G) [H.FiniteIndex] :
    G →* Abelianization H :=
  MonoidHom.transfer (Abelianization.of : H →* Abelianization H)

/-- The transfer factors through the abelianization of `G`. -/
noncomputable def abelianizedTransfer
    (H : Subgroup G) [H.FiniteIndex] :
    Abelianization G →* Abelianization H :=
  Abelianization.lift (transferToAbelianization H)

@[simp]
theorem abelianizedTransfer_of
    (H : Subgroup G) [H.FiniteIndex] (g : G) :
    abelianizedTransfer H (Abelianization.of g) =
      transferToAbelianization H g :=
  rfl

/-- The explicit transversal formula for the top horizontal map in
the relative augmentation construction. -/
theorem abelianizedTransfer_of_eq_diff
    (H : Subgroup G) [H.FiniteIndex]
    (T : H.LeftTransversal) (g : G) :
    abelianizedTransfer H (Abelianization.of g) =
      Subgroup.leftTransversals.diff
        (Abelianization.of : H →* Abelianization H)
        T (g • T) := by
  exact MonoidHom.transfer_def
    (Abelianization.of : H →* Abelianization H) T g

/-- The inclusion of the subgroup ring `ℤ[H]` into `ℤ[G]`. -/
def subgroupRingMap (H : Subgroup G) :
    IntegralGroupRing H →+* IntegralGroupRing G :=
  MonoidAlgebra.mapDomainRingHom ℤ H.subtype

@[simp]
theorem subgroupRingMap_single
    (H : Subgroup G) (h : H) (n : ℤ) :
    subgroupRingMap H (MonoidAlgebra.single h n) =
      MonoidAlgebra.single (h : G) n := by
  simp [subgroupRingMap]

theorem subgroupRingMap_injective
    (H : Subgroup G) :
    Function.Injective (subgroupRingMap H) :=
  MonoidAlgebra.mapDomain_injective H.subtype_injective

/-- The additive embedding `I_H → ℤ[G]`. -/
def subgroupIdealEmbedding (H : Subgroup G) :
    ideal H →+ IntegralGroupRing G where
  toFun x := subgroupRingMap H (x : IntegralGroupRing H)
  map_zero' := (subgroupRingMap H).map_zero
  map_add' x y := (subgroupRingMap H).map_add x y

theorem subgroupIdealEmbedding_injective
    (H : Subgroup G) :
    Function.Injective (subgroupIdealEmbedding H) := by
  intro x y hxy
  apply Subtype.ext
  exact subgroupRingMap_injective H hxy

/-- Evaluation of the subgroup-ideal embedding in the ambient group ring. -/
@[simp]
theorem subgroupIdealEmbedding_apply
    (H : Subgroup G) (x : ideal H) :
    subgroupIdealEmbedding H x =
      subgroupRingMap H (x : IntegralGroupRing H) :=
  rfl

/-- The embedded copy of `I_H` in `ℤ[G]`. -/
def embeddedSubgroupIdeal (H : Subgroup G) :
    AddSubgroup (IntegralGroupRing G) :=
  (subgroupIdealEmbedding H).range

/-- The additive product `I_G I_H` occurring in the relative augmentation construction. -/
def mixedAugmentationProduct (H : Subgroup G) :
    AddSubgroup (IntegralGroupRing G) :=
  AddSubgroup.closure
    {z | ∃ x ∈ ideal G, ∃ y ∈ embeddedSubgroupIdeal H,
      z = x * y}

/-- The numerator `I_H + I_G I_H`. -/
def relativeAugmentationNumerator (H : Subgroup G) :
    AddSubgroup (IntegralGroupRing G) :=
  embeddedSubgroupIdeal H ⊔ mixedAugmentationProduct H

/-- The denominator, viewed inside the numerator. -/
def mixedProductInNumerator (H : Subgroup G) :
    AddSubgroup (relativeAugmentationNumerator H) where
  carrier :=
    {x | (x : IntegralGroupRing G) ∈ mixedAugmentationProduct H}
  zero_mem' := (mixedAugmentationProduct H).zero_mem
  add_mem' := (mixedAugmentationProduct H).add_mem
  neg_mem' := (mixedAugmentationProduct H).neg_mem

/-- Membership in the mixed product after forgetting the relative-numerator
subtype. -/
@[simp]
theorem mem_mixedProductInNumerator_iff
    (H : Subgroup G) (x : relativeAugmentationNumerator H) :
    x ∈ mixedProductInNumerator H ↔
      (x : IntegralGroupRing G) ∈ mixedAugmentationProduct H :=
  Iff.rfl

/-- The lower-right group in the diagram of the relative augmentation construction. -/
abbrev RelativeAugmentationQuotient (H : Subgroup G) :=
  relativeAugmentationNumerator H ⧸ mixedProductInNumerator H

/-- The element `h - 1`, embedded from `ℤ[H]` into `ℤ[G]`. -/
def embeddedDelta (H : Subgroup G) (h : H) :
    IntegralGroupRing G :=
  subgroupRingMap H (deltaElement H h : IntegralGroupRing H)

@[simp]
theorem embeddedDelta_eq (H : Subgroup G) (h : H) :
    embeddedDelta H h =
      (deltaElement G (h : G) : IntegralGroupRing G) := by
  simp [embeddedDelta, deltaElement]

theorem embeddedDelta_mem_ideal
    (H : Subgroup G) (h : H) :
    embeddedDelta H h ∈ ideal G := by
  rw [embeddedDelta_eq]
  exact (deltaElement G (h : G)).property

theorem embeddedDelta_mem_embeddedSubgroupIdeal
    (H : Subgroup G) (h : H) :
    embeddedDelta H h ∈ embeddedSubgroupIdeal H :=
  ⟨deltaElement H h, rfl⟩

/-- The relative augmentation element in the numerator. -/
def relativeDeltaElement (H : Subgroup G) (h : H) :
    relativeAugmentationNumerator H :=
  ⟨embeddedDelta H h,
    AddSubgroup.mem_sup_left
      (embeddedDelta_mem_embeddedSubgroupIdeal H h)⟩

/-- The class of `h - 1` in
`(I_H + I_G I_H) / I_G I_H`. -/
def relativeDeltaClass (H : Subgroup G) (h : H) :
    RelativeAugmentationQuotient H :=
  QuotientAddGroup.mk' (mixedProductInNumerator H)
    (relativeDeltaElement H h)

@[simp]
theorem relativeDeltaClass_one (H : Subgroup G) :
    relativeDeltaClass H 1 = 0 := by
  apply (QuotientAddGroup.eq_zero_iff _).2
  rw [mem_mixedProductInNumerator_iff]
  change embeddedDelta H 1 ∈ mixedAugmentationProduct H
  rw [embeddedDelta_eq]
  simp

/-- The relative identity `δ(hk)=δh+δk` modulo `I_G I_H`. -/
theorem relativeDeltaClass_mul
    (H : Subgroup G) (h k : H) :
    relativeDeltaClass H (h * k) =
      relativeDeltaClass H h + relativeDeltaClass H k := by
  apply (QuotientAddGroup.eq_iff_sub_mem).2
  rw [mem_mixedProductInNumerator_iff]
  change
    embeddedDelta H (h * k) -
        (embeddedDelta H h + embeddedDelta H k) ∈
      mixedAugmentationProduct H
  have hprod :
      embeddedDelta H h * embeddedDelta H k ∈
        mixedAugmentationProduct H :=
    AddSubgroup.subset_closure
      ⟨embeddedDelta H h,
        embeddedDelta_mem_ideal H h,
        embeddedDelta H k,
        embeddedDelta_mem_embeddedSubgroupIdeal H k,
        rfl⟩
  convert hprod using 1
  simp only [embeddedDelta_eq, deltaElement_val]
  have hsingle :
      MonoidAlgebra.single ((h * k : H) : G) (1 : ℤ) =
        MonoidAlgebra.single (h : G) 1 *
          MonoidAlgebra.single (k : G) 1 := by
    simp
  rw [hsingle, ← MonoidAlgebra.one_def]
  noncomm_ring

/-- Multiplicative form of the relative augmentation map. -/
def relativeDeltaMonoidHom (H : Subgroup G) :
    H →* Multiplicative (RelativeAugmentationQuotient H) where
  toFun h := Multiplicative.ofAdd (relativeDeltaClass H h)
  map_one' := by
    apply Multiplicative.toAdd.injective
    exact relativeDeltaClass_one H
  map_mul' h k := by
    apply Multiplicative.toAdd.injective
    exact relativeDeltaClass_mul H h k

/-- The right vertical augmentation map in the relative augmentation construction. -/
def relativeDeltaAbelianization (H : Subgroup G) :
    Abelianization H →*
      Multiplicative (RelativeAugmentationQuotient H) :=
  Abelianization.lift (relativeDeltaMonoidHom H)

@[simp]
theorem relativeDeltaAbelianization_of
    (H : Subgroup G) (h : H) :
    relativeDeltaAbelianization H (Abelianization.of h) =
      Multiplicative.ofAdd (relativeDeltaClass H h) :=
  rfl

/-- The `H`-component of `g` with respect to a left transversal. -/
def transversalComponent
    (H : Subgroup G) (T : H.LeftTransversal) (g : G) : H :=
  ⟨((T.2.toLeftFun g : G)⁻¹ * g),
    T.2.inv_toLeftFun_mul_mem g⟩

theorem transversalComponent_mul_right
    (H : Subgroup G) (T : H.LeftTransversal)
    (g : G) (h : H) :
    transversalComponent H T (g * (h : G)) =
      transversalComponent H T g * h := by
  have hcoset :
      (QuotientGroup.mk (g * (h : G)) : G ⧸ H) =
        QuotientGroup.mk g := by
    apply Quotient.sound'
    rw [QuotientGroup.leftRel_apply]
    simp [mul_assoc, H.inv_mem h.property]
  have hrep :
      T.2.toLeftFun (g * (h : G)) =
        T.2.toLeftFun g := by
    exact congrArg T.2.leftQuotientEquiv hcoset
  apply Subtype.ext
  change
    (T.2.toLeftFun (g * (h : G)) : G)⁻¹ *
        (g * (h : G)) =
      ((T.2.toLeftFun g : G)⁻¹ * g) * (h : G)
  rw [hrep]
  exact
    (mul_assoc ((T.2.toLeftFun g : G)⁻¹) g (h : G)).symm

/-- A coefficient at `g` records its transversal `H`-component in
`Hᵃᵇ`. -/
def transversalCoefficientToAbelianization
    (H : Subgroup G) (T : H.LeftTransversal) (g : G) :
    ℤ →+ Additive (Abelianization H) where
  toFun n :=
    n • Additive.ofMul
      (Abelianization.of (transversalComponent H T g))
  map_zero' := zero_zsmul _
  map_add' _ _ := add_zsmul _ _ _

/-- Transversal linearization of `ℤ[G]` in `Hᵃᵇ`. -/
def transversalLinearization
    (H : Subgroup G) (T : H.LeftTransversal) :
    IntegralGroupRing G →+ Additive (Abelianization H) :=
  ((Finsupp.liftAddHom
      (α := G) (M := ℤ)
      (N := Additive (Abelianization H)))
      (transversalCoefficientToAbelianization H T)).comp
    MonoidAlgebra.coeffAddEquiv.toAddMonoidHom

@[simp]
theorem transversalLinearization_single
    (H : Subgroup G) (T : H.LeftTransversal)
    (g : G) (n : ℤ) :
    transversalLinearization H T
        (MonoidAlgebra.single g n) =
      n • Additive.ofMul
        (Abelianization.of (transversalComponent H T g)) := by
  simp [transversalLinearization,
    transversalCoefficientToAbelianization]

/-- On the embedded subgroup ideal, transversal linearization is the
ordinary abelianization linearization. -/
@[simp]
theorem transversalLinearization_embeddedDelta
    (H : Subgroup G) (T : H.LeftTransversal) (h : H) :
    transversalLinearization H T (embeddedDelta H h) =
      Additive.ofMul (Abelianization.of h) := by
  have hc :=
    transversalComponent_mul_right H T (1 : G) h
  rw [embeddedDelta_eq]
  simp only [deltaElement_val, map_sub,
    transversalLinearization_single, one_zsmul]
  rw [show transversalComponent H T (h : G) =
      transversalComponent H T 1 * h by simpa using hc]
  simp

/-- A basic generator of `I_G I_H` is killed by transversal
linearization. -/
theorem transversalLinearization_delta_mul_embeddedDelta
    (H : Subgroup G) (T : H.LeftTransversal)
    (g : G) (h : H) :
    transversalLinearization H T
        ((deltaElement G g : IntegralGroupRing G) *
          embeddedDelta H h) =
      0 := by
  have hcg :=
    transversalComponent_mul_right H T g h
  have hc1 :=
    transversalComponent_mul_right H T (1 : G) h
  rw [embeddedDelta_eq]
  simp only [deltaElement_val, mul_sub, sub_mul, map_sub,
    MonoidAlgebra.single_mul_single,
    transversalLinearization_single, one_mul, one_zsmul]
  rw [show transversalComponent H T (g * (h : G)) =
      transversalComponent H T g * h by
        simpa using hcg]
  rw [show transversalComponent H T (h : G) =
      transversalComponent H T 1 * h by
        simpa using hc1]
  simp

/-- Transversal linearization kills a product of an augmentation-zero
element of `ℤ[G]` with an embedded augmentation-zero element of
`ℤ[H]`. -/
theorem transversalLinearization_mul_eq_zero
    (H : Subgroup G) (T : H.LeftTransversal)
    (x : IntegralGroupRing G) (hx : x ∈ ideal G)
    (y : IntegralGroupRing G) (hy : y ∈ embeddedSubgroupIdeal H) :
    transversalLinearization H T (x * y) = 0 := by
  rcases hy with ⟨yH, rfl⟩
  rw [← deltaCombination_eq_of_mem_ideal G x hx]
  have hycomb :=
    deltaCombination_eq_of_mem_ideal H
      (yH : IntegralGroupRing H) yH.property
  rw [subgroupIdealEmbedding_apply, ← hycomb]
  simp only [deltaCombination, map_sum, map_zsmul]
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro g hg
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro h hh
  change
    transversalLinearization H T
        ((x.coeff g •
            (deltaElement G g : IntegralGroupRing G)) *
          (yH.1.coeff h • embeddedDelta H h)) =
      0
  rw [smul_mul_smul_comm, map_zsmul,
    transversalLinearization_delta_mul_embeddedDelta, smul_zero]

/-- Transversal linearization vanishes on `I_G I_H`. -/
theorem transversalLinearization_eq_zero_of_mem_mixed
    (H : Subgroup G) (T : H.LeftTransversal)
    (z : IntegralGroupRing G)
    (hz : z ∈ mixedAugmentationProduct H) :
    transversalLinearization H T z = 0 := by
  rw [mixedAugmentationProduct] at hz
  refine AddSubgroup.closure_induction
    (p := fun z _ => transversalLinearization H T z = 0)
    ?_ ?_ ?_ ?_ hz
  · rintro z ⟨x, hx, y, hy, rfl⟩
    exact transversalLinearization_mul_eq_zero
      H T x hx y hy
  · exact map_zero (transversalLinearization H T)
  · intro x y hx hy hlinx hliny
    rw [map_add, hlinx, hliny, add_zero]
  · intro x hx hlin
    rw [map_neg, hlin, neg_zero]

/-- Transversal linearization restricted to
`I_H + I_G I_H`. -/
def relativeLinearizationOnNumerator
    (H : Subgroup G) (T : H.LeftTransversal) :
    relativeAugmentationNumerator H →+
      Additive (Abelianization H) where
  toFun x :=
    transversalLinearization H T
      (x : IntegralGroupRing G)
  map_zero' := (transversalLinearization H T).map_zero
  map_add' x y := (transversalLinearization H T).map_add x y

/-- The inverse linearization on the relative augmentation quotient. -/
def relativeQuotientLinearization
    (H : Subgroup G) (T : H.LeftTransversal) :
    RelativeAugmentationQuotient H →+
      Additive (Abelianization H) :=
  QuotientAddGroup.lift
    (mixedProductInNumerator H)
    (relativeLinearizationOnNumerator H T) (by
      intro x hx
      apply AddMonoidHom.mem_ker.2
      exact transversalLinearization_eq_zero_of_mem_mixed
        H T x hx)

@[simp]
theorem relativeQuotientLinearization_deltaClass
    (H : Subgroup G) (T : H.LeftTransversal) (h : H) :
    relativeQuotientLinearization H T
        (relativeDeltaClass H h) =
      Additive.ofMul (Abelianization.of h) := by
  exact transversalLinearization_embeddedDelta H T h

/-- Multiplicative form of inverse relative linearization. -/
def relativeQuotientLinearizationMonoidHom
    (H : Subgroup G) (T : H.LeftTransversal) :
    Multiplicative (RelativeAugmentationQuotient H) →*
      Abelianization H :=
  (relativeQuotientLinearization H T).toMultiplicativeLeft

@[simp]
theorem relativeQuotientLinearizationMonoidHom_deltaClass
    (H : Subgroup G) (T : H.LeftTransversal) (h : H) :
    relativeQuotientLinearizationMonoidHom H T
        (Multiplicative.ofAdd (relativeDeltaClass H h)) =
      Abelianization.of h := by
  exact congrArg Additive.toMul
    (relativeQuotientLinearization_deltaClass H T h)

theorem relativeQuotientLinearizationMonoidHom_deltaAbelianization
    (H : Subgroup G) (T : H.LeftTransversal)
    (a : Abelianization H) :
    relativeQuotientLinearizationMonoidHom H T
        (relativeDeltaAbelianization H a) =
      a := by
  refine QuotientGroup.induction_on a ?_
  intro h
  exact
    relativeQuotientLinearizationMonoidHom_deltaClass
      H T h

/-- The right vertical augmentation map is injective. -/
theorem relativeDeltaAbelianization_injective
    (H : Subgroup G) :
    Function.Injective (relativeDeltaAbelianization H) := by
  let T : H.LeftTransversal := default
  intro a b hab
  have h :=
    congrArg
      (relativeQuotientLinearizationMonoidHom H T) hab
  rw [
    relativeQuotientLinearizationMonoidHom_deltaAbelianization
      H T a,
    relativeQuotientLinearizationMonoidHom_deltaAbelianization
      H T b] at h
  exact h

/-- An embedded augmentation-ideal element, intrinsically valued in the
relative numerator. -/
def embeddedIdealElement
    (H : Subgroup G) (x : IntegralGroupRing H)
    (hx : x ∈ ideal H) :
    relativeAugmentationNumerator H :=
  ⟨subgroupRingMap H x,
    AddSubgroup.mem_sup_left
      (show subgroupRingMap H x ∈ embeddedSubgroupIdeal H from
        ⟨⟨x, hx⟩, rfl⟩)⟩

/-- The coefficient expression supplies a preimage for every embedded
augmentation-ideal element. -/
theorem relativeDeltaAbelianization_deltaPreimage
    (H : Subgroup G) (x : IntegralGroupRing H)
    (hx : x ∈ ideal H) :
    relativeDeltaAbelianization H (deltaPreimage H x) =
      Multiplicative.ofAdd
        (QuotientAddGroup.mk' (mixedProductInNumerator H)
          (embeddedIdealElement H x hx)) := by
  apply Multiplicative.toAdd.injective
  change
    Multiplicative.toAdd
        (relativeDeltaAbelianization H (deltaPreimage H x)) =
      QuotientAddGroup.mk' (mixedProductInNumerator H)
        (embeddedIdealElement H x hx)
  rw [deltaPreimage, map_prod]
  simp_rw [map_zpow, relativeDeltaAbelianization_of]
  change
    ∑ h ∈ x.coeff.support,
        x.coeff h • relativeDeltaClass H h =
      QuotientAddGroup.mk' (mixedProductInNumerator H)
        (embeddedIdealElement H x hx)
  change
    ∑ h ∈ x.coeff.support,
        x.coeff h •
          QuotientAddGroup.mk' (mixedProductInNumerator H)
            (relativeDeltaElement H h) =
      QuotientAddGroup.mk' (mixedProductInNumerator H)
        (embeddedIdealElement H x hx)
  simp_rw [← map_zsmul]
  rw [← map_sum]
  apply congrArg
    (QuotientAddGroup.mk' (mixedProductInNumerator H))
  apply Subtype.ext
  calc
    (↑(∑ h ∈ x.coeff.support,
          x.coeff h • relativeDeltaElement H h) :
        IntegralGroupRing G) =
        ∑ h ∈ x.coeff.support,
          x.coeff h • embeddedDelta H h := by
            simp [relativeDeltaElement]
    _ = subgroupRingMap H (deltaCombination H x) := by
      simp [deltaCombination, embeddedDelta]
    _ = subgroupRingMap H x := by
      rw [deltaCombination_eq_of_mem_ideal H x hx]
    _ = (embeddedIdealElement H x hx :
        IntegralGroupRing G) :=
      rfl

/-- The right vertical augmentation map is surjective. -/
theorem relativeDeltaAbelianization_surjective
    (H : Subgroup G) :
    Function.Surjective (relativeDeltaAbelianization H) := by
  intro q
  change
    ∃ a : Abelianization H,
      relativeDeltaAbelianization H a =
        Multiplicative.ofAdd (Multiplicative.toAdd q)
  refine
    QuotientAddGroup.induction_on
      (Multiplicative.toAdd q) ?_
  intro z
  rcases (AddSubgroup.mem_sup.mp z.property) with
    ⟨e, he, m, hm, hem⟩
  rcases he with ⟨yH, rfl⟩
  refine
    ⟨deltaPreimage H (yH : IntegralGroupRing H), ?_⟩
  rw [relativeDeltaAbelianization_deltaPreimage
    H (yH : IntegralGroupRing H) yH.property]
  apply Multiplicative.toAdd.injective
  apply (QuotientAddGroup.eq_iff_sub_mem).2
  rw [mem_mixedProductInNumerator_iff]
  change
    subgroupRingMap H (yH : IntegralGroupRing H) -
        (z : IntegralGroupRing G) ∈
      mixedAugmentationProduct H
  have hem' :
      subgroupRingMap H (yH : IntegralGroupRing H) + m =
        (z : IntegralGroupRing G) := by
    exact hem
  rw [← hem']
  simpa using (mixedAugmentationProduct H).neg_mem hm

/-- The right vertical isomorphism in the diagram of the relative augmentation construction. -/
noncomputable def relativeDeltaAbelianizationEquiv
    (H : Subgroup G) :
    Abelianization H ≃*
      Multiplicative (RelativeAugmentationQuotient H) :=
  MulEquiv.ofBijective (relativeDeltaAbelianization H)
    ⟨relativeDeltaAbelianization_injective H,
      relativeDeltaAbelianization_surjective H⟩

@[simp]
theorem relativeDeltaAbelianizationEquiv_apply
    (H : Subgroup G) (a : Abelianization H) :
    relativeDeltaAbelianizationEquiv H a =
      relativeDeltaAbelianization H a :=
  rfl

@[simp]
theorem relativeDeltaAbelianizationEquiv_of
    (H : Subgroup G) (h : H) :
    relativeDeltaAbelianizationEquiv H
        (Abelianization.of h) =
      Multiplicative.ofAdd (relativeDeltaClass H h) :=
  rfl

/-- The lower horizontal map in the relative augmentation construction, obtained from transfer
through
the two canonical augmentation isomorphisms. -/
noncomputable def augmentationTransfer
    (H : Subgroup G) [H.FiniteIndex] :
    Multiplicative (Quotient G) →*
      Multiplicative (RelativeAugmentationQuotient H) :=
  (relativeDeltaAbelianization H).comp
    ((abelianizedTransfer H).comp
      (deltaAbelianizationEquiv G).symm.toMonoidHom)

/-- Evaluation of the lower transfer map before using the augmentation
isomorphism. -/
@[simp]
theorem augmentationTransfer_apply
    (H : Subgroup G) [H.FiniteIndex]
    (q : Multiplicative (Quotient G)) :
    augmentationTransfer H q =
      relativeDeltaAbelianization H
        (abelianizedTransfer H
          ((deltaAbelianizationEquiv G).symm q)) :=
  rfl

/-- Commutativity of the transfer/augmentation square. -/
theorem augmentationTransfer_deltaAbelianization
    (H : Subgroup G) [H.FiniteIndex]
    (a : Abelianization G) :
    augmentationTransfer H (deltaAbelianization G a) =
      relativeDeltaAbelianization H
        (abelianizedTransfer H a) := by
  rw [augmentationTransfer_apply,
    ← deltaAbelianizationEquiv_apply G a,
    MulEquiv.symm_apply_apply]

@[simp]
theorem augmentationTransfer_deltaClass
    (H : Subgroup G) [H.FiniteIndex] (g : G) :
    augmentationTransfer H
        (Multiplicative.ofAdd (deltaClass G g)) =
      relativeDeltaAbelianization H
        (transferToAbelianization H g) := by
  rw [← deltaAbelianization_of]
  exact augmentationTransfer_deltaAbelianization H
    (Abelianization.of g)

/-- The representative of a left coset selected by `T`. -/
def leftRepresentative
    (H : Subgroup G) (T : H.LeftTransversal)
    (q : G ⧸ H) : G :=
  T.2.leftQuotientEquiv q

/-- The `H`-factor comparing `T` with its translate by `g`. -/
def transferComponent
    (H : Subgroup G) (T : H.LeftTransversal)
    (g : G) (q : G ⧸ H) : H :=
  ⟨(leftRepresentative H T q)⁻¹ *
      leftRepresentative H (g • T) q,
    QuotientGroup.leftRel_apply.mp <|
      Quotient.exact' <|
        (T.2.leftQuotientEquiv.symm_apply_apply q).trans
          ((g • T).2.leftQuotientEquiv.symm_apply_apply q).symm⟩

theorem leftRepresentative_mul_transferComponent
    (H : Subgroup G) (T : H.LeftTransversal)
    (g : G) (q : G ⧸ H) :
    leftRepresentative H T q *
        (transferComponent H T g q : G) =
      leftRepresentative H (g • T) q := by
  simp [transferComponent, leftRepresentative]

/-- The transfer is the product of the transversal components. -/
theorem abelianizedTransfer_of_eq_prod_transferComponent
    (H : Subgroup G) [H.FiniteIndex]
    (T : H.LeftTransversal) (g : G) :
    abelianizedTransfer H (Abelianization.of g) =
      letI := H.fintypeQuotientOfFiniteIndex
      ∏ q : G ⧸ H,
        Abelianization.of (transferComponent H T g q) := by
  let := H.fintypeQuotientOfFiniteIndex
  rw [abelianizedTransfer_of_eq_diff H T g]
  rfl

/-- The group-ring norm element attached to a left transversal. -/
def transversalNormElement
    (H : Subgroup G) [H.FiniteIndex]
    (T : H.LeftTransversal) :
    IntegralGroupRing G :=
  letI := H.fintypeQuotientOfFiniteIndex
  ∑ q : G ⧸ H,
    MonoidAlgebra.single (leftRepresentative H T q) 1

/-- Translating a transversal translates its group-ring sum. -/
theorem sum_shifted_leftRepresentatives
    (H : Subgroup G) [H.FiniteIndex]
    (T : H.LeftTransversal) (g : G) :
    letI := H.fintypeQuotientOfFiniteIndex
    ∑ q : G ⧸ H,
        MonoidAlgebra.single
          (leftRepresentative H (g • T) q) (1 : ℤ) =
      MonoidAlgebra.single g 1 *
        transversalNormElement H T := by
  let := H.fintypeQuotientOfFiniteIndex
  calc
    ∑ q : G ⧸ H,
        MonoidAlgebra.single
          (leftRepresentative H (g • T) q) (1 : ℤ) =
        ∑ q : G ⧸ H,
          MonoidAlgebra.single
            (leftRepresentative H (g • T) (g • q)) 1 := by
              exact
                (Equiv.sum_comp (MulAction.toPerm g)
                  (fun q : G ⧸ H =>
                    MonoidAlgebra.single
                      (leftRepresentative H (g • T) q)
                      (1 : ℤ))).symm
    _ = ∑ q : G ⧸ H,
          MonoidAlgebra.single
            (g * leftRepresentative H T q) 1 := by
              apply Finset.sum_congr rfl
              intro q _
              congr 2
              exact
                (Subgroup.smul_leftQuotientEquiv
                  g T q).symm
    _ = MonoidAlgebra.single g 1 *
        transversalNormElement H T := by
          simp [transversalNormElement,
            Finset.mul_sum]

/-- Multiplying an embedded augmentation difference by a transversal
representative stays in `I_H + I_G I_H`. -/
theorem single_mul_embeddedDelta_mem_numerator
    (H : Subgroup G) (r : G) (h : H) :
    MonoidAlgebra.single r 1 * embeddedDelta H h ∈
      relativeAugmentationNumerator H := by
  have hmixed :
      (deltaElement G r : IntegralGroupRing G) *
          embeddedDelta H h ∈
        mixedAugmentationProduct H :=
    AddSubgroup.subset_closure
      ⟨(deltaElement G r : IntegralGroupRing G),
        (deltaElement G r).property,
        embeddedDelta H h,
        embeddedDelta_mem_embeddedSubgroupIdeal H h,
        rfl⟩
  have hsum :
      embeddedDelta H h +
          (deltaElement G r : IntegralGroupRing G) *
            embeddedDelta H h ∈
        relativeAugmentationNumerator H :=
    (relativeAugmentationNumerator H).add_mem
      (AddSubgroup.mem_sup_left
        (embeddedDelta_mem_embeddedSubgroupIdeal H h))
      (AddSubgroup.mem_sup_right hmixed)
  convert hsum using 1
  simp only [deltaElement_val]
  rw [← MonoidAlgebra.one_def]
  noncomm_ring

/-- The group-ring element `δg · ∑ρ` belongs to the relative
augmentation numerator. -/
theorem delta_mul_transversalNormElement_mem_numerator
    (H : Subgroup G) [H.FiniteIndex]
    (T : H.LeftTransversal) (g : G) :
    (deltaElement G g : IntegralGroupRing G) *
        transversalNormElement H T ∈
      relativeAugmentationNumerator H := by
  let := H.fintypeQuotientOfFiniteIndex
  have hsum :
      ∑ q : G ⧸ H,
          MonoidAlgebra.single
              (leftRepresentative H T q) 1 *
            embeddedDelta H (transferComponent H T g q) ∈
        relativeAugmentationNumerator H := by
    apply AddSubgroup.sum_mem
    intro q _
    exact single_mul_embeddedDelta_mem_numerator H
      (leftRepresentative H T q)
      (transferComponent H T g q)
  convert hsum using 1
  simp only [embeddedDelta_eq, deltaElement_val]
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib]
  simp_rw [MonoidAlgebra.single_mul_single]
  simp only [mul_one]
  simp_rw [leftRepresentative_mul_transferComponent H T g]
  rw [sum_shifted_leftRepresentatives H T g]
  simp [transversalNormElement, sub_mul, Finset.mul_sum]

/-- The group-ring identity underlying the norm-element formula. -/
theorem delta_mul_transversalNormElement_eq_sum
    (H : Subgroup G) [H.FiniteIndex]
    (T : H.LeftTransversal) (g : G) :
    letI := H.fintypeQuotientOfFiniteIndex
    (deltaElement G g : IntegralGroupRing G) *
        transversalNormElement H T =
      ∑ q : G ⧸ H,
        MonoidAlgebra.single
            (leftRepresentative H T q) 1 *
          embeddedDelta H (transferComponent H T g q) := by
  let := H.fintypeQuotientOfFiniteIndex
  simp only [embeddedDelta_eq, deltaElement_val]
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib]
  simp_rw [MonoidAlgebra.single_mul_single]
  simp only [mul_one]
  simp_rw [leftRepresentative_mul_transferComponent H T g]
  rw [sum_shifted_leftRepresentatives H T g]
  simp [transversalNormElement, sub_mul, Finset.mul_sum]

/-- A single summand in the norm formula, intrinsically valued in the
relative numerator. -/
def singleMulEmbeddedDeltaElement
    (H : Subgroup G) (r : G) (h : H) :
    relativeAugmentationNumerator H :=
  ⟨MonoidAlgebra.single r 1 * embeddedDelta H h,
    single_mul_embeddedDelta_mem_numerator H r h⟩

/-- Multiplying by a representative does not change an embedded
augmentation class modulo `I_G I_H`. -/
theorem mk_singleMulEmbeddedDeltaElement_eq_relativeDeltaClass
    (H : Subgroup G) (r : G) (h : H) :
    QuotientAddGroup.mk' (mixedProductInNumerator H)
        (singleMulEmbeddedDeltaElement H r h) =
      relativeDeltaClass H h := by
  apply (QuotientAddGroup.eq_iff_sub_mem).2
  rw [mem_mixedProductInNumerator_iff]
  change
    MonoidAlgebra.single r 1 * embeddedDelta H h -
        embeddedDelta H h ∈
      mixedAugmentationProduct H
  have hmixed :
      (deltaElement G r : IntegralGroupRing G) *
          embeddedDelta H h ∈
        mixedAugmentationProduct H :=
    AddSubgroup.subset_closure
      ⟨(deltaElement G r : IntegralGroupRing G),
        (deltaElement G r).property,
        embeddedDelta H h,
        embeddedDelta_mem_embeddedSubgroupIdeal H h,
        rfl⟩
  convert hmixed using 1
  simp only [deltaElement_val]
  rw [← MonoidAlgebra.one_def]
  noncomm_ring

/-- The element `δg · ∑ρ`, intrinsically in the relative numerator. -/
def deltaNormElement
    (H : Subgroup G) [H.FiniteIndex]
    (T : H.LeftTransversal) (g : G) :
    relativeAugmentationNumerator H :=
  ⟨(deltaElement G g : IntegralGroupRing G) *
      transversalNormElement H T,
    delta_mul_transversalNormElement_mem_numerator H T g⟩

/-- Its class in the lower-right quotient. -/
def deltaNormClass
    (H : Subgroup G) [H.FiniteIndex]
    (T : H.LeftTransversal) (g : G) :
    RelativeAugmentationQuotient H :=
  QuotientAddGroup.mk' (mixedProductInNumerator H)
    (deltaNormElement H T g)

/-- Evaluation of vanishing for the norm class in the concrete mixed
augmentation product. -/
theorem deltaNormClass_eq_zero_iff
    (H : Subgroup G) [H.FiniteIndex]
    (T : H.LeftTransversal) (g : G) :
    deltaNormClass H T g = 0 ↔
      (deltaElement G g : IntegralGroupRing G) *
          transversalNormElement H T ∈
        mixedAugmentationProduct H :=
  QuotientAddGroup.eq_zero_iff _

/-- The sum of transfer-component augmentation classes is the class of
`δg · ∑ρ`. -/
theorem sum_relativeDeltaClass_transferComponent_eq_deltaNormClass
    (H : Subgroup G) [H.FiniteIndex]
    (T : H.LeftTransversal) (g : G) :
    letI := H.fintypeQuotientOfFiniteIndex
    ∑ q : G ⧸ H,
        relativeDeltaClass H (transferComponent H T g q) =
      deltaNormClass H T g := by
  let := H.fintypeQuotientOfFiniteIndex
  calc
    ∑ q : G ⧸ H,
        relativeDeltaClass H (transferComponent H T g q) =
        ∑ q : G ⧸ H,
          QuotientAddGroup.mk' (mixedProductInNumerator H)
            (singleMulEmbeddedDeltaElement H
              (leftRepresentative H T q)
              (transferComponent H T g q)) := by
                apply Finset.sum_congr rfl
                intro q _
                exact
                  (mk_singleMulEmbeddedDeltaElement_eq_relativeDeltaClass
                    H (leftRepresentative H T q)
                    (transferComponent H T g q)).symm
    _ = QuotientAddGroup.mk' (mixedProductInNumerator H)
          (∑ q : G ⧸ H,
            singleMulEmbeddedDeltaElement H
              (leftRepresentative H T q)
              (transferComponent H T g q)) := by
            rw [map_sum]
    _ = deltaNormClass H T g := by
      apply congrArg
        (QuotientAddGroup.mk' (mixedProductInNumerator H))
      apply Subtype.ext
      simpa [singleMulEmbeddedDeltaElement,
        deltaNormElement] using
          (delta_mul_transversalNormElement_eq_sum
            H T g).symm

/-- **The norm-element formula.**
On the class of `g-1`, the lower horizontal map is multiplication by
the sum of a left transversal. -/
theorem augmentationTransfer_deltaClass_eq_deltaNorm
    (H : Subgroup G) [H.FiniteIndex]
    (T : H.LeftTransversal) (g : G) :
    augmentationTransfer H
        (Multiplicative.ofAdd (deltaClass G g)) =
      Multiplicative.ofAdd (deltaNormClass H T g) := by
  rw [augmentationTransfer_deltaClass]
  rw [← abelianizedTransfer_of H g,
    abelianizedTransfer_of_eq_prod_transferComponent H T g,
    map_prod]
  let := H.fintypeQuotientOfFiniteIndex
  exact congrArg Multiplicative.ofAdd
    (sum_relativeDeltaClass_transferComponent_eq_deltaNormClass H T g)

/-- Multiplication of an arbitrary augmentation-zero group-ring element
by the transversal norm stays in the relative numerator. -/
theorem ideal_mul_transversalNormElement_mem_numerator
    (H : Subgroup G) [H.FiniteIndex]
    (T : H.LeftTransversal)
    (x : IntegralGroupRing G) (hx : x ∈ ideal G) :
    x * transversalNormElement H T ∈
      relativeAugmentationNumerator H := by
  rw [← deltaCombination_eq_of_mem_ideal G x hx]
  unfold deltaCombination
  rw [Finset.sum_mul]
  apply AddSubgroup.sum_mem
  intro g hg
  rw [smul_mul_assoc]
  exact
    (relativeAugmentationNumerator H).zsmul_mem
      (delta_mul_transversalNormElement_mem_numerator
        H T g) (x.coeff g)

/-- The group-ring norm multiple of `x`, intrinsically in the relative
numerator. -/
def idealNormElement
    (H : Subgroup G) [H.FiniteIndex]
    (T : H.LeftTransversal)
    (x : IntegralGroupRing G) (hx : x ∈ ideal G) :
    relativeAugmentationNumerator H :=
  ⟨x * transversalNormElement H T,
    ideal_mul_transversalNormElement_mem_numerator
      H T x hx⟩

/-- The class of `x · ∑ρ` in the relative augmentation quotient. -/
def idealNormClass
    (H : Subgroup G) [H.FiniteIndex]
    (T : H.LeftTransversal)
    (x : IntegralGroupRing G) (hx : x ∈ ideal G) :
    RelativeAugmentationQuotient H :=
  QuotientAddGroup.mk' (mixedProductInNumerator H)
    (idealNormElement H T x hx)

/-- The coefficient decomposition of the general norm-element class. -/
theorem sum_deltaNormClass_eq_idealNormClass
    (H : Subgroup G) [H.FiniteIndex]
    (T : H.LeftTransversal)
    (x : IntegralGroupRing G) (hx : x ∈ ideal G) :
    ∑ g ∈ x.coeff.support,
        x.coeff g • deltaNormClass H T g =
      idealNormClass H T x hx := by
  calc
    ∑ g ∈ x.coeff.support,
        x.coeff g • deltaNormClass H T g =
        QuotientAddGroup.mk' (mixedProductInNumerator H)
          (∑ g ∈ x.coeff.support,
            x.coeff g • deltaNormElement H T g) := by
              simp_rw [deltaNormClass, ← map_zsmul]
              rw [← map_sum]
    _ = idealNormClass H T x hx := by
      apply congrArg
        (QuotientAddGroup.mk' (mixedProductInNumerator H))
      apply Subtype.ext
      calc
        (↑(∑ g ∈ x.coeff.support,
              x.coeff g • deltaNormElement H T g) :
            IntegralGroupRing G) =
            ∑ g ∈ x.coeff.support,
              x.coeff g •
                ((deltaElement G g : IntegralGroupRing G) *
                  transversalNormElement H T) := by
                    simp [deltaNormElement]
        _ = deltaCombination G x *
              transversalNormElement H T := by
                simp_rw [← smul_mul_assoc]
                rw [← Finset.sum_mul]
                rfl
        _ = x * transversalNormElement H T := by
          rw [deltaCombination_eq_of_mem_ideal G x hx]
        _ = (idealNormElement H T x hx :
            IntegralGroupRing G) :=
          rfl

/-- **The full transfer/augmentation formula.**
For every `x ∈ I_G`,

`S(x mod I_G²) = x · (∑ρ) mod I_G I_H`.
-/
theorem augmentationTransfer_apply_quotientMk
    (H : Subgroup G) [H.FiniteIndex]
    (T : H.LeftTransversal)
    (x : IntegralGroupRing G) (hx : x ∈ ideal G) :
    augmentationTransfer H
        (Multiplicative.ofAdd
          (QuotientAddGroup.mk' (squareInIdeal G) ⟨x, hx⟩)) =
      Multiplicative.ofAdd (idealNormClass H T x hx) := by
  rw [← deltaAbelianization_deltaPreimage G x hx]
  unfold deltaPreimage
  rw [map_prod, map_prod]
  simp_rw [map_zpow, deltaAbelianization_of]
  simp_rw [
    augmentationTransfer_deltaClass_eq_deltaNorm H T]
  apply Multiplicative.toAdd.injective
  exact sum_deltaNormClass_eq_idealNormClass
    H T x hx

end RelativeAugmentation
end Transfer
end GroupTheory

end

/-!
# Witt's transfer theorem

For a finitely generated group `G` with finite abelianization, the transfer
from `G / G'` to `G' / G''` is trivial.

The proof follows Witt's group-ring argument. This file first
constructs the required right Fox coefficients directly from free words; no
presentation relations are assumed as extra input.
-/

open scoped BigOperators Pointwise

noncomputable section

namespace GroupTheory
namespace Transfer
namespace Witt

open GroupTheory.Augmentation
open Subgroup
open GroupTheory.Transfer.RelativeAugmentation

variable {G : Type*} [Group G]

/-- Finite index of the commutator gives finiteness of the
abelianization. -/
noncomputable instance finiteAbelianizationOfFiniteIndex
    [FiniteIndex (commutator G)] :
    Finite (Abelianization G) := by
  let : Fintype (Abelianization G) :=
    (commutator G).fintypeQuotientOfFiniteIndex
  exact Finite.of_fintype _

/-- The transfer between the successive commutator abelianizations
`G / G'` and `G' / G''`. -/
noncomputable def commutatorTransfer
    [FiniteIndex (commutator G)] :
    Abelianization G →* Abelianization (commutator G) :=
  Abelianization.lift
    (MonoidHom.transfer
      (Abelianization.of :
        commutator G →* Abelianization (commutator G)))

@[simp]
theorem commutatorTransfer_of
    [FiniteIndex (commutator G)] (g : G) :
    commutatorTransfer (G := G) (Abelianization.of g) =
      MonoidHom.transfer
        (Abelianization.of :
          commutator G →* Abelianization (commutator G)) g :=
  rfl

/-- The integral group-ring element `[g] - 1`. -/
def groupRingDelta (g : G) : IntegralGroupRing G :=
  MonoidAlgebra.single g 1 -
    MonoidAlgebra.single (1 : G) 1

@[simp]
theorem groupRingDelta_one :
    groupRingDelta (1 : G) = 0 := by
  simp [groupRingDelta]

theorem groupRingDelta_mul (g h : G) :
    groupRingDelta (g * h) =
      groupRingDelta g * MonoidAlgebra.single h 1 +
        groupRingDelta h := by
  have hs :
      MonoidAlgebra.single (g * h) (1 : ℤ) =
        MonoidAlgebra.single g 1 *
          MonoidAlgebra.single h 1 := by
    simp
  rw [groupRingDelta, groupRingDelta, groupRingDelta, hs,
    ← MonoidAlgebra.one_def]
  noncomm_ring

theorem groupRingDelta_mul_left (g h : G) :
    groupRingDelta (g * h) =
      MonoidAlgebra.single g 1 * groupRingDelta h +
        groupRingDelta g := by
  have hs :
      MonoidAlgebra.single (g * h) (1 : ℤ) =
        MonoidAlgebra.single g 1 *
          MonoidAlgebra.single h 1 := by
    simp
  rw [groupRingDelta, groupRingDelta, groupRingDelta, hs,
    ← MonoidAlgebra.one_def]
  noncomm_ring

theorem groupRingDelta_inv (g : G) :
    groupRingDelta g⁻¹ =
      groupRingDelta g *
        (-MonoidAlgebra.single g⁻¹ 1) := by
  let x : IntegralGroupRing G :=
    MonoidAlgebra.single g 1
  let y : IntegralGroupRing G :=
    MonoidAlgebra.single g⁻¹ 1
  have hs :
      x * y =
        (1 : IntegralGroupRing G) := by
    simp [x, y, ← MonoidAlgebra.one_def]
  calc
    groupRingDelta g⁻¹ = y - 1 := rfl
    _ = y - x * y := by rw [hs]
    _ = (x - 1) * (-y) := by noncomm_ring
    _ = groupRingDelta g *
        (-MonoidAlgebra.single g⁻¹ 1) := rfl

theorem groupRingDelta_inv_left (g : G) :
    groupRingDelta g⁻¹ =
      (-MonoidAlgebra.single g⁻¹ 1) *
        groupRingDelta g := by
  let x : IntegralGroupRing G :=
    MonoidAlgebra.single g 1
  let y : IntegralGroupRing G :=
    MonoidAlgebra.single g⁻¹ 1
  have hyx : y * x = (1 : IntegralGroupRing G) := by
    simp [x, y, ← MonoidAlgebra.one_def]
  calc
    groupRingDelta g⁻¹ = y - 1 := rfl
    _ = y - y * x := by rw [hyx]
    _ = (-y) * (x - 1) := by noncomm_ring
    _ = (-MonoidAlgebra.single g⁻¹ 1) *
        groupRingDelta g := rfl

@[simp]
theorem augmentation_groupRingDelta (g : G) :
    augmentation G (groupRingDelta g) = 0 := by
  simp [groupRingDelta]

/-- The exponent-sum vector of a free word. -/
def wordExponent {X : Type*} (w : FreeGroup X) : X →₀ ℤ :=
  FreeAbelianGroup.toFinsupp
    (Additive.ofMul (Abelianization.of w))

@[simp]
theorem wordExponent_one {X : Type*} :
    wordExponent (1 : FreeGroup X) = 0 := by
  exact map_zero FreeAbelianGroup.toFinsupp

@[simp]
theorem wordExponent_of {X : Type*} (x : X) :
    wordExponent (FreeGroup.of x) =
      Finsupp.single x 1 := by
  exact FreeAbelianGroup.toFinsupp_of x

@[simp]
theorem wordExponent_inv {X : Type*} (w : FreeGroup X) :
    wordExponent w⁻¹ = -wordExponent w := by
  change
    FreeAbelianGroup.toFinsupp
        (-Additive.ofMul (Abelianization.of w)) =
      -FreeAbelianGroup.toFinsupp
        (Additive.ofMul (Abelianization.of w))
  exact map_neg FreeAbelianGroup.toFinsupp _

@[simp]
theorem wordExponent_mul {X : Type*} (u v : FreeGroup X) :
    wordExponent (u * v) =
      wordExponent u + wordExponent v := by
  change
    FreeAbelianGroup.toFinsupp
        (Additive.ofMul (Abelianization.of u) +
          Additive.ofMul (Abelianization.of v)) =
      FreeAbelianGroup.toFinsupp
          (Additive.ofMul (Abelianization.of u)) +
        FreeAbelianGroup.toFinsupp
          (Additive.ofMul (Abelianization.of v))
  exact map_add FreeAbelianGroup.toFinsupp _ _

/-- A right Fox expansion of a free word, together with the fact that the
augmentation of each coefficient is the corresponding exponent sum.

This is the source-producing form needed for Witt's relation matrix. -/
theorem exists_rightFoxExpansion
    {X : Type*} [Fintype X]
    (φ : FreeGroup X →* G) (w : FreeGroup X) :
    ∃ μ : X → IntegralGroupRing G,
      groupRingDelta (φ w) =
          ∑ i : X,
            groupRingDelta (φ (FreeGroup.of i)) * μ i ∧
      ∀ i : X,
        augmentation G (μ i) =
          wordExponent w i := by
  classical
  induction w using FreeGroup.induction_on with
  | C1 =>
      refine ⟨0, ?_, ?_⟩
      · simp
      · intro i
        rw [wordExponent_one]
        rfl
  | of x =>
      refine
        ⟨Pi.single x 1, ?_, ?_⟩
      · rw [Finset.sum_eq_single x]
        · simp
        · intro y _ hy
          simp [Pi.single_eq_of_ne hy]
        · simp
      · intro i
        by_cases hxi : x = i
        · subst i
          simp
        · rw [Pi.single_eq_of_ne (Ne.symm hxi), map_zero,
            wordExponent_of,
            Finsupp.single_eq_of_ne (Ne.symm hxi)]
  | inv_of x hx =>
      refine
        ⟨Pi.single x
            (-MonoidAlgebra.single
              (φ (FreeGroup.of x))⁻¹ 1),
          ?_, ?_⟩
      · rw [Finset.sum_eq_single x]
        · simpa using
            groupRingDelta_inv
              (φ (FreeGroup.of x))
        · intro y _ hy
          simp [Pi.single_eq_of_ne hy]
        · simp
      · intro i
        by_cases hxi : x = i
        · subst i
          simp
        · rw [Pi.single_eq_of_ne (Ne.symm hxi), map_zero,
            wordExponent_inv]
          change 0 = -(wordExponent (FreeGroup.of x) i)
          rw [wordExponent_of,
            Finsupp.single_eq_of_ne (Ne.symm hxi), neg_zero]
  | mul u v hu hv =>
      obtain ⟨μ, hμ, haugμ⟩ := hu
      obtain ⟨ν, hν, haugν⟩ := hv
      refine
        ⟨fun i =>
            μ i * MonoidAlgebra.single (φ v) 1 + ν i,
          ?_, ?_⟩
      · rw [map_mul, groupRingDelta_mul, hμ, hν,
          Finset.sum_mul, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        rw [mul_add, mul_assoc]
      · intro i
        rw [map_add, map_mul, haugμ, haugν]
        simp only [augmentation_single, mul_one]
        rw [wordExponent_mul]
        rfl

/-- The map on free abelianizations induced by a free presentation. -/
def presentationMap
    {X : Type*} (φ : FreeGroup X →* G) :
    FreeAbelianGroup X →+
      Additive (Abelianization G) :=
  (Abelianization.map φ).toAdditive

@[simp]
theorem presentationMap_of
    {X : Type*} (φ : FreeGroup X →* G) (x : X) :
    presentationMap φ (FreeAbelianGroup.of x) =
      Additive.ofMul
        (Abelianization.of (φ (FreeGroup.of x))) :=
  rfl

theorem presentationMap_surjective
    {X : Type*} (φ : FreeGroup X →* G)
    (hφ : Function.Surjective φ) :
    Function.Surjective (presentationMap φ) := by
  change
    ∀ a : Abelianization G,
      ∃ b : FreeAbelianGroup X,
        presentationMap φ b = Additive.ofMul a
  intro a
  refine QuotientGroup.induction_on a ?_
  intro g
  obtain ⟨w, rfl⟩ := hφ g
  exact
    ⟨Additive.ofMul (Abelianization.of w), rfl⟩

/-- The same presentation map, regarded as a `ℤ`-linear map. -/
def presentationLinearMap
    {X : Type*} (φ : FreeGroup X →* G) :
    FreeAbelianGroup X →ₗ[ℤ]
      Additive (Abelianization G) :=
  (presentationMap φ).toIntLinearMap

@[simp]
theorem presentationLinearMap_apply
    {X : Type*} (φ : FreeGroup X →* G)
    (a : FreeAbelianGroup X) :
    presentationLinearMap φ a =
      presentationMap φ a :=
  rfl

/-- Finite abelianization makes the relation lattice of a finite free
presentation have full rank. -/
theorem presentationKernel_finrank_eq
    {X : Type*} [Finite X]
    (φ : FreeGroup X →* G)
    [FiniteIndex (commutator G)] :
    Module.finrank ℤ (presentationLinearMap φ).ker =
      Module.finrank ℤ (FreeAbelianGroup X) := by
  let : Fintype (Abelianization G) :=
    (commutator G).fintypeQuotientOfFiniteIndex
  let f := presentationLinearMap φ
  let e := f.quotKerEquivRange
  let : Finite f.range :=
    Finite.of_injective
      ((↑) : f.range →
        Additive (Abelianization G))
      Subtype.coe_injective
  have ht :
      Module.IsTorsion ℤ f.range :=
    isAddTorsion_iff_isTorsion_int.mp
      isAddTorsion_of_finite
  have hrange :
      Module.finrank ℤ f.range = 0 :=
    Module.finrank_eq_zero_iff_isTorsion.mpr ht
  have hzero :
      Module.finrank ℤ
          ((FreeAbelianGroup X) ⧸ f.ker) = 0 :=
    e.finrank_eq.trans hrange
  change
    Module.finrank ℤ f.ker =
      Module.finrank ℤ (FreeAbelianGroup X)
  have hrank := f.ker.finrank_quotient_add_finrank
  calc
    Module.finrank ℤ f.ker =
        0 + Module.finrank ℤ f.ker := by
          rw [zero_add]
    _ = Module.finrank ℤ
          ((FreeAbelianGroup X) ⧸ f.ker) +
        Module.finrank ℤ f.ker := by
          rw [hzero]
    _ = Module.finrank ℤ (FreeAbelianGroup X) :=
      hrank

/-- A basis of the relation lattice, indexed by the generators. -/
noncomputable def relationBasis
    {X : Type*} [Fintype X]
    (φ : FreeGroup X →* G)
    [FiniteIndex (commutator G)] :
    Module.Basis X ℤ (presentationLinearMap φ).ker :=
  Submodule.smithNormalFormBotBasis
    (FreeAbelianGroup.basis X)
    (presentationKernel_finrank_eq φ)

/-- Every vector in the relation lattice is represented by an actual
relation word.  The correction from a lift to a relation is made inside
the commutator subgroup of the free group, so it does not change the
free abelianization. -/
theorem exists_relationWord
    {X : Type*}
    (φ : FreeGroup X →* G)
    (hφ : Function.Surjective φ)
    (m : (presentationLinearMap φ).ker) :
    ∃ r : FreeGroup X,
      φ r = 1 ∧
      Additive.ofMul (Abelianization.of r) =
        (m : FreeAbelianGroup X) := by
  obtain ⟨w, hw⟩ :=
    QuotientGroup.mk'_surjective
      (commutator (FreeGroup X))
      (Additive.toMul (m : FreeAbelianGroup X))
  have hw' :
      Additive.ofMul (Abelianization.of w) =
        (m : FreeAbelianGroup X) :=
    congrArg Additive.ofMul hw
  have habAdd :
      Additive.ofMul
          (Abelianization.of (φ w)) = 0 := by
    calc
      Additive.ofMul
          (Abelianization.of (φ w)) =
          presentationLinearMap φ
            (Additive.ofMul
              (Abelianization.of w)) := rfl
      _ = presentationLinearMap φ
            (m : FreeAbelianGroup X) := by
              rw [hw']
      _ = 0 := m.property
  have hab :
      Abelianization.of (φ w) = 1 := by
    exact congrArg Additive.toMul habAdd
  have hφw :
      φ w ∈ commutator G :=
    (QuotientGroup.eq_one_iff (φ w)).mp hab
  have hmap :
      (commutator (FreeGroup X)).map φ =
        commutator G := by
    rw [map_commutator_eq,
      MonoidHom.range_eq_top.mpr hφ]
    rfl
  have hinv :
      (φ w)⁻¹ ∈
        (commutator (FreeGroup X)).map φ := by
    rw [hmap]
    exact (commutator G).inv_mem hφw
  obtain ⟨c, hc, hcφ⟩ := hinv
  have hcAb :
      Abelianization.of c = 1 :=
    (QuotientGroup.eq_one_iff c).mpr hc
  refine ⟨w * c, ?_, ?_⟩
  · rw [map_mul, hcφ]
    exact mul_inv_cancel _
  · rw [map_mul, ofMul_mul, hw', hcAb, ofMul_one]
    exact add_zero _

/-- The group-ring map induced by abelianization. -/
def abelianizationRingMap :
    IntegralGroupRing G →+*
      IntegralGroupRing (Abelianization G) :=
  MonoidAlgebra.mapDomainRingHom ℤ Abelianization.of

@[simp]
theorem abelianizationRingMap_single
    (g : G) (n : ℤ) :
    abelianizationRingMap
        (MonoidAlgebra.single g n) =
      MonoidAlgebra.single (Abelianization.of g) n := by
  simp [abelianizationRingMap]

@[simp]
theorem abelianizationRingMap_groupRingDelta
    (g : G) :
    abelianizationRingMap (groupRingDelta g) =
      groupRingDelta (Abelianization.of g) := by
  simp [groupRingDelta]

@[simp]
theorem augmentation_abelianizationRingMap
    (x : IntegralGroupRing G) :
    augmentation (Abelianization G)
        (abelianizationRingMap x) =
      augmentation G x := by
  induction x using MonoidAlgebra.induction_on with
  | of g =>
      simp [MonoidAlgebra.of]
  | add x y hx hy =>
      simp [hx, hy]
  | smul n x hx =>
      simp [hx]

/-- An additive section of the group-ring abelianization map, obtained
by choosing the quotient representative of every abelianization class. -/
def abelianizationRingSection :
    IntegralGroupRing (Abelianization G) →+
      IntegralGroupRing G where
  toFun :=
    MonoidAlgebra.mapDomain
      (fun a : Abelianization G => a.out)
  map_zero' := MonoidAlgebra.mapDomain_zero _
  map_add' := MonoidAlgebra.mapDomain_add _

@[simp]
theorem abelianizationRingSection_single
    (a : Abelianization G) (n : ℤ) :
    abelianizationRingSection
        (MonoidAlgebra.single a n) =
      MonoidAlgebra.single a.out n := by
  simp [abelianizationRingSection]

@[simp]
theorem abelianizationRingMap_section
    (z : IntegralGroupRing (Abelianization G)) :
    abelianizationRingMap
        (abelianizationRingSection z) = z := by
  induction z using MonoidAlgebra.induction_on with
  | of a =>
      simp only [MonoidAlgebra.of_apply,
        abelianizationRingSection_single,
        abelianizationRingMap_single]
      congr 1
      exact Quotient.out_eq a
  | add x y hx hy =>
      simp [hx, hy]
  | smul n x hx =>
      simp only [map_zsmul, hx]

/-- Multiplying an element of `I_G` by an element killed by
`ℤ[G] → ℤ[Gᵃᵇ]` lands in `I_G I_{G'}`. -/
theorem ideal_mul_mem_mixed_of_abelianizationRingMap_eq_zero
    (x y : IntegralGroupRing G)
    (hx : x ∈ ideal G)
    (hy : abelianizationRingMap y = 0) :
    x * y ∈
      mixedAugmentationProduct
        (commutator G) := by
  have hgeneral :
      ∀ z : IntegralGroupRing G,
        x * (z -
          abelianizationRingSection
            (abelianizationRingMap z)) ∈
          mixedAugmentationProduct
            (commutator G) := by
    intro z
    induction z using MonoidAlgebra.induction_on with
    | of g =>
        let q : Abelianization G :=
          Abelianization.of g
        let r : G := q.out
        have hrq : Abelianization.of r = q := by
          exact Quotient.out_eq q
        have hh :
            r⁻¹ * g ∈ commutator G := by
          apply
            (QuotientGroup.eq_one_iff
              (r⁻¹ * g)).mp
          change Abelianization.of (r⁻¹ * g) = 1
          rw [map_mul, map_inv, hrq]
          simp [q]
        let h : commutator G := ⟨r⁻¹ * g, hh⟩
        have hfactor :
            (MonoidAlgebra.of ℤ G g -
                abelianizationRingSection
                  (abelianizationRingMap
                    (MonoidAlgebra.of ℤ G g))) =
              MonoidAlgebra.single r 1 *
                embeddedDelta
                  (commutator G) h := by
          simp only [MonoidAlgebra.of_apply,
            abelianizationRingMap_single,
            abelianizationRingSection_single]
          rw [embeddedDelta_eq]
          simp only [deltaElement_val]
          change
            MonoidAlgebra.single g 1 -
                MonoidAlgebra.single r 1 =
              MonoidAlgebra.single r 1 *
                (MonoidAlgebra.single (r⁻¹ * g) 1 -
                  MonoidAlgebra.single 1 1)
          simp [mul_sub]
        rw [hfactor, ← mul_assoc]
        apply AddSubgroup.subset_closure
        refine
          ⟨x * MonoidAlgebra.single r 1, ?_,
            embeddedDelta
              (commutator G) h,
            embeddedDelta_mem_embeddedSubgroupIdeal
                (commutator G) h, rfl⟩
        rw [mem_ideal_iff, map_mul]
        simp [(mem_ideal_iff G x).mp hx]
    | add a b ha hb =>
        convert
          (mixedAugmentationProduct
              (commutator G)).add_mem ha hb using 1
        simp only [map_add]
        noncomm_ring
    | smul n a ha =>
        convert
          (mixedAugmentationProduct
              (commutator G)).zsmul_mem ha n using 1
        simp only [map_zsmul]
        rw [← smul_sub, Algebra.mul_smul_comm]
  have h := hgeneral y
  simpa [hy] using h

/-- The mixed product is stable under left multiplication by arbitrary
group-ring elements. -/
theorem mul_mem_mixed
    (H : Subgroup G)
    (z m : IntegralGroupRing G)
    (hm : m ∈ mixedAugmentationProduct H) :
    z * m ∈ mixedAugmentationProduct H := by
  rw [mixedAugmentationProduct] at hm
  refine AddSubgroup.closure_induction
    (p := fun m _ =>
      z * m ∈ mixedAugmentationProduct H)
    ?_ ?_ ?_ ?_ hm
  · rintro m ⟨x, hx, y, hy, rfl⟩
    apply AddSubgroup.subset_closure
    exact
      ⟨z * x, (ideal G).mul_mem_left z x hx,
        y, hy, (mul_assoc z x y).symm⟩
  · simp
  · intro a b _ _ ha hb
    rw [mul_add]
    exact (mixedAugmentationProduct H).add_mem ha hb
  · intro a _ ha
    rw [mul_neg]
    exact (mixedAugmentationProduct H).neg_mem ha

/-- A row vector annihilating a square matrix is annihilated by its
determinant. -/
theorem mul_det_eq_zero_of_vecMul_eq_zero
    {R : Type*} [CommRing R]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι R) (v : ι → R)
    (h : Matrix.vecMul v A = 0) (i : ι) :
    v i * A.det = 0 := by
  have h' :
      Matrix.vecMul (Matrix.vecMul v A)
        A.adjugate = 0 := by
    rw [h]
    simp
  rw [Matrix.vecMul_vecMul, Matrix.mul_adjugate] at h'
  have hi := congrFun h' i
  simpa [Matrix.vecMul, dotProduct,
    Matrix.one_apply] using hi

section Presentation

variable {X : Type*} [Fintype X] [DecidableEq X]
variable (φ : FreeGroup X →* G)
variable (hφ : Function.Surjective φ)
variable [FiniteIndex (commutator G)]

/-- The chosen relation word representing the corresponding relation
basis vector. -/
noncomputable def relationWord (j : X) :
    FreeGroup X :=
  (exists_relationWord φ hφ (relationBasis φ j)).choose

omit [DecidableEq X] in
@[simp]
theorem relationWord_map (j : X) :
    φ (relationWord φ hφ j) = 1 :=
  (exists_relationWord φ hφ
    (relationBasis φ j)).choose_spec.1

omit [DecidableEq X] in
theorem relationWord_abelianization (j : X) :
    Additive.ofMul
        (Abelianization.of (relationWord φ hφ j)) =
      ((relationBasis φ j :
        (presentationLinearMap φ).ker) :
          FreeAbelianGroup X) :=
  (exists_relationWord φ hφ
    (relationBasis φ j)).choose_spec.2

/-- The chosen right Fox coefficient of the `j`-th relation at the
`i`-th generator. -/
noncomputable def foxCoefficient (i j : X) :
    IntegralGroupRing G :=
  ((exists_rightFoxExpansion φ
    (relationWord φ hφ j)).choose i)

omit [DecidableEq X] in
theorem foxExpansion_relation (j : X) :
    ∑ i : X,
        groupRingDelta (φ (FreeGroup.of i)) *
          foxCoefficient φ hφ i j =
      0 := by
  have h :
      groupRingDelta (φ (relationWord φ hφ j)) =
        ∑ i : X,
          groupRingDelta (φ (FreeGroup.of i)) *
            foxCoefficient φ hφ i j :=
    (exists_rightFoxExpansion φ
      (relationWord φ hφ j)).choose_spec.1
  exact h.symm.trans (by
    rw [relationWord_map, groupRingDelta_one])

omit [DecidableEq X] in
theorem augmentation_foxCoefficient (i j : X) :
    augmentation G (foxCoefficient φ hφ i j) =
      wordExponent (relationWord φ hφ j) i :=
  (exists_rightFoxExpansion φ
    (relationWord φ hφ j)).choose_spec.2 i

omit [DecidableEq X] in
theorem augmentation_foxCoefficient_eq_repr
    (i j : X) :
    augmentation G (foxCoefficient φ hφ i j) =
      (FreeAbelianGroup.basis X).repr
        (((relationBasis φ j :
          (presentationLinearMap φ).ker) :
            FreeAbelianGroup X)) i := by
  rw [augmentation_foxCoefficient]
  unfold wordExponent
  rw [relationWord_abelianization]
  rfl

/-- Witt's relation matrix, with entries reduced to the group ring of
the finite abelianization. -/
noncomputable def foxMatrix :
    Matrix X X
      (IntegralGroupRing (Abelianization G)) :=
  fun i j =>
    abelianizationRingMap
      (foxCoefficient φ hφ i j)

/-- A chosen lift of an adjugate-matrix entry back to `ℤ[G]`. -/
noncomputable def adjugateCoefficientLift (j k : X) :
    IntegralGroupRing G :=
  abelianizationRingSection
    ((foxMatrix φ hφ).adjugate j k)

@[simp]
theorem abelianizationRingMap_adjugateCoefficientLift
    (j k : X) :
    abelianizationRingMap
        (adjugateCoefficientLift φ hφ j k) =
      (foxMatrix φ hφ).adjugate j k :=
  abelianizationRingMap_section _

/-- A chosen lift of the determinant. -/
noncomputable def foxDeterminantLift :
    IntegralGroupRing G :=
  abelianizationRingSection (foxMatrix φ hφ).det

@[simp]
theorem abelianizationRingMap_foxDeterminantLift :
    abelianizationRingMap
        (foxDeterminantLift φ hφ) =
      (foxMatrix φ hφ).det :=
  abelianizationRingMap_section _

/-- The coefficients obtained by multiplying the Fox matrix by a lift
of its adjugate. -/
noncomputable def foxAdjugateCoefficient (i k : X) :
    IntegralGroupRing G :=
  ∑ j : X,
    foxCoefficient φ hφ i j *
      adjugateCoefficientLift φ hφ j k

theorem abelianizationRingMap_foxAdjugateCoefficient
    (i k : X) :
    abelianizationRingMap
        (foxAdjugateCoefficient φ hφ i k) =
      if i = k then (foxMatrix φ hφ).det else 0 := by
  calc
    abelianizationRingMap
        (foxAdjugateCoefficient φ hφ i k) =
        ∑ j : X,
          foxMatrix φ hφ i j *
            (foxMatrix φ hφ).adjugate j k := by
      simp [foxAdjugateCoefficient, foxMatrix]
    _ = ((foxMatrix φ hφ) *
          (foxMatrix φ hφ).adjugate) i k := by
      rw [Matrix.mul_apply]
    _ = if i = k then
          (foxMatrix φ hφ).det else 0 := by
      rw [Matrix.mul_adjugate]
      simp [Matrix.one_apply]

theorem foxAdjugate_relation (k : X) :
    ∑ i : X,
        groupRingDelta (φ (FreeGroup.of i)) *
          foxAdjugateCoefficient φ hφ i k =
      0 := by
  simp only [foxAdjugateCoefficient,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [← mul_assoc, ← Finset.sum_mul]
  simp [foxExpansion_relation]

theorem generator_mul_foxDeterminantLift_mem_mixed
    (k : X) :
    groupRingDelta (φ (FreeGroup.of k)) *
        foxDeterminantLift φ hφ ∈
      mixedAugmentationProduct (commutator G) := by
  let error : X → IntegralGroupRing G :=
    fun i =>
      foxAdjugateCoefficient φ hφ i k -
        if i = k then
          foxDeterminantLift φ hφ else 0
  have herrMap (i : X) :
      abelianizationRingMap (error i) = 0 := by
    dsimp [error]
    by_cases hik : i = k
    · subst i
      rw [if_pos rfl]
      rw [map_sub,
        abelianizationRingMap_foxAdjugateCoefficient,
        if_pos rfl,
        abelianizationRingMap_foxDeterminantLift,
        sub_self]
    · rw [if_neg hik]
      rw [map_sub,
        abelianizationRingMap_foxAdjugateCoefficient,
        if_neg hik, map_zero, sub_zero]
  have hdelta (i : X) :
      groupRingDelta (φ (FreeGroup.of i)) ∈
        ideal G := by
    rw [mem_ideal_iff]
    exact augmentation_groupRingDelta _
  have herr (i : X) :
      groupRingDelta (φ (FreeGroup.of i)) *
          error i ∈
        mixedAugmentationProduct (commutator G) :=
    ideal_mul_mem_mixed_of_abelianizationRingMap_eq_zero
      _ _ (hdelta i) (herrMap i)
  have hsum :
      ∑ i : X,
          groupRingDelta (φ (FreeGroup.of i)) *
            error i ∈
        mixedAugmentationProduct (commutator G) :=
    AddSubgroup.sum_mem _ (fun i _ => herr i)
  have hdiag :
      ∑ i : X,
          groupRingDelta (φ (FreeGroup.of i)) *
            (if i = k then
              foxDeterminantLift φ hφ else 0) =
        groupRingDelta (φ (FreeGroup.of k)) *
          foxDeterminantLift φ hφ := by
    rw [Finset.sum_eq_single k]
    · simp
    · intro i _ hik
      simp [hik]
    · simp
  have heq :
      ∑ i : X,
          groupRingDelta (φ (FreeGroup.of i)) *
            error i =
        -(groupRingDelta (φ (FreeGroup.of k)) *
          foxDeterminantLift φ hφ) := by
    simp only [error, mul_sub,
      Finset.sum_sub_distrib]
    rw [foxAdjugate_relation, hdiag]
    exact zero_sub _
  have hneg :
      -(groupRingDelta (φ (FreeGroup.of k)) *
          foxDeterminantLift φ hφ) ∈
        mixedAugmentationProduct (commutator G) := by
    rw [← heq]
    exact hsum
  have :=
    (mixedAugmentationProduct
      (commutator G)).neg_mem hneg
  simpa using this

omit [DecidableEq X] in
theorem delta_vecMul_foxMatrix :
    Matrix.vecMul
        (fun i : X =>
          groupRingDelta
            (Abelianization.of
              (φ (FreeGroup.of i))))
        (foxMatrix φ hφ) =
      0 := by
  funext j
  have h :=
    congrArg abelianizationRingMap
      (foxExpansion_relation φ hφ j)
  simpa [Matrix.vecMul, dotProduct, foxMatrix,
    map_sum] using h

theorem delta_generator_mul_foxMatrix_det (i : X) :
    groupRingDelta
          (Abelianization.of
            (φ (FreeGroup.of i))) *
        (foxMatrix φ hφ).det =
      0 :=
  mul_det_eq_zero_of_vecMul_eq_zero
    (foxMatrix φ hφ)
    (fun k : X =>
      groupRingDelta
        (Abelianization.of
          (φ (FreeGroup.of k))))
    (delta_vecMul_foxMatrix φ hφ) i

theorem delta_word_mul_foxMatrix_det
    (w : FreeGroup X) :
    groupRingDelta
          (Abelianization.of (φ w)) *
        (foxMatrix φ hφ).det =
      0 := by
  induction w using FreeGroup.induction_on with
  | C1 =>
      simp
  | of i =>
      exact delta_generator_mul_foxMatrix_det φ hφ i
  | inv_of i hi =>
      rw [map_inv, map_inv, groupRingDelta_inv]
      calc
        groupRingDelta
              (Abelianization.of
                (φ (FreeGroup.of i))) *
            (-MonoidAlgebra.single
              (Abelianization.of
                (φ (FreeGroup.of i)))⁻¹ 1) *
            (foxMatrix φ hφ).det =
            (groupRingDelta
                (Abelianization.of
                  (φ (FreeGroup.of i))) *
              (foxMatrix φ hφ).det) *
              (-MonoidAlgebra.single
                (Abelianization.of
                  (φ (FreeGroup.of i)))⁻¹ 1) := by
                  ac_rfl
        _ = 0 := by rw [hi, zero_mul]
  | mul u v hu hv =>
      rw [map_mul, map_mul, groupRingDelta_mul,
        add_mul]
      calc
        (groupRingDelta
              (Abelianization.of (φ u)) *
              MonoidAlgebra.single
                (Abelianization.of (φ v)) 1) *
              (foxMatrix φ hφ).det +
            groupRingDelta
                (Abelianization.of (φ v)) *
              (foxMatrix φ hφ).det =
            (groupRingDelta
                (Abelianization.of (φ u)) *
              (foxMatrix φ hφ).det) *
                MonoidAlgebra.single
                  (Abelianization.of (φ v)) 1 +
              groupRingDelta
                  (Abelianization.of (φ v)) *
                (foxMatrix φ hφ).det := by
                  congr 1
                  ac_rfl
        _ = 0 := by rw [hu, hv, zero_mul, zero_add]

theorem delta_mul_foxMatrix_det
    (a : Abelianization G) :
    groupRingDelta a * (foxMatrix φ hφ).det =
      0 := by
  refine QuotientGroup.induction_on a ?_
  intro g
  obtain ⟨w, rfl⟩ := hφ g
  exact delta_word_mul_foxMatrix_det φ hφ w

theorem single_mul_foxMatrix_det
    (a : Abelianization G) :
    MonoidAlgebra.single a 1 *
        (foxMatrix φ hφ).det =
      (foxMatrix φ hφ).det := by
  have h := delta_mul_foxMatrix_det φ hφ a
  rw [groupRingDelta, sub_mul,
    ← MonoidAlgebra.one_def, one_mul] at h
  exact sub_eq_zero.mp h

theorem augmentation_foxMatrix_det :
    augmentation (Abelianization G)
        (foxMatrix φ hφ).det =
      (FreeAbelianGroup.basis X).det
        (fun j : X =>
          (((relationBasis φ j :
            (presentationLinearMap φ).ker) :
              FreeAbelianGroup X))) := by
  calc
    augmentation (Abelianization G)
        (foxMatrix φ hφ).det =
        (RingHom.mapMatrix
          (augmentation (Abelianization G))
          (foxMatrix φ hφ)).det :=
      RingHom.map_det
        (augmentation (Abelianization G))
        (foxMatrix φ hφ)
    _ = (FreeAbelianGroup.basis X).det
        (fun j : X =>
          (((relationBasis φ j :
            (presentationLinearMap φ).ker) :
              FreeAbelianGroup X))) := by
      rw [Module.Basis.det_apply]
      congr 1
      ext i j
      simp [foxMatrix, Module.Basis.toMatrix_apply,
        augmentation_foxCoefficient_eq_repr]

theorem natAbs_augmentation_foxMatrix_det :
    Int.natAbs
        (augmentation (Abelianization G)
          (foxMatrix φ hφ).det) =
      Nat.card (Abelianization G) := by
  rw [augmentation_foxMatrix_det]
  calc
    Int.natAbs
        ((FreeAbelianGroup.basis X).det
          (fun j : X =>
            (((relationBasis φ j :
              (presentationLinearMap φ).ker) :
                FreeAbelianGroup X)))) =
        Nat.card
          ((FreeAbelianGroup X) ⧸
            (presentationLinearMap φ).ker) :=
      Submodule.natAbs_det_basis_change
        (FreeAbelianGroup.basis X)
        (presentationLinearMap φ).ker
        (relationBasis φ)
    _ = Nat.card
          (Additive (Abelianization G)) := by
      exact Nat.card_congr
        ((presentationLinearMap φ).quotKerEquivOfSurjective
          (presentationMap_surjective φ hφ)).toEquiv
    _ = Nat.card (Abelianization G) := rfl

end Presentation

/-- The norm element of a finite group. -/
def groupNormElement
    (Q : Type*) [Group Q] [Finite Q] :
    IntegralGroupRing Q :=
  letI := Fintype.ofFinite Q
  ∑ q : Q, MonoidAlgebra.single q 1

@[simp]
theorem augmentation_groupNormElement
    (Q : Type*) [Group Q] [Finite Q] :
    augmentation Q (groupNormElement Q) =
      Nat.card Q := by
  let := Fintype.ofFinite Q
  simp [groupNormElement, Nat.card_eq_fintype_card]

/-- The image in the abelianized group ring of the sum of any left
transversal is the norm element of the abelianization. -/
theorem abelianizationRingMap_transversalNormElement
    [FiniteIndex (commutator G)]
    (T : (commutator G).LeftTransversal) :
    abelianizationRingMap
        (transversalNormElement (commutator G) T) =
      groupNormElement (Abelianization G) := by
  let := (commutator G).fintypeQuotientOfFiniteIndex
  unfold transversalNormElement groupNormElement
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro q _
  rw [abelianizationRingMap_single]
  congr 2
  exact T.2.leftQuotientEquiv.symm_apply_apply q

/-- A left-translation invariant element of a finite group ring is a
scalar multiple of the norm element. -/
theorem eq_coeff_one_smul_groupNormElement
    {Q : Type*} [Group Q] [Finite Q]
    (z : IntegralGroupRing Q)
    (hz : ∀ q : Q,
      MonoidAlgebra.single q 1 * z = z) :
    z = z.coeff 1 • groupNormElement Q := by
  classical
  ext q
  have hq :=
    congrArg (fun x : IntegralGroupRing Q =>
      x.coeff q) (hz q)
  have hcoeff : z.coeff q = z.coeff 1 := by
    simpa using hq.symm
  change
    z.coeff q =
      z.coeff 1 * (groupNormElement Q).coeff q
  rw [hcoeff]
  simp [groupNormElement]

section PresentationNorm

variable {X : Type*} [Fintype X] [DecidableEq X]
variable (φ : FreeGroup X →* G)
variable (hφ : Function.Surjective φ)
variable [FiniteIndex (commutator G)]

/-- Witt's determinant is a unit multiple of the norm element of the
finite abelianization. -/
theorem exists_unit_foxMatrix_det_eq_smul_norm :
    ∃ u : ℤˣ,
      (foxMatrix φ hφ).det =
        (u : ℤ) •
          groupNormElement (Abelianization G) := by
  let : Fintype (Abelianization G) :=
    (commutator G).fintypeQuotientOfFiniteIndex
  let d := (foxMatrix φ hφ).det
  let c := d.coeff 1
  have hd :
      d = c • groupNormElement (Abelianization G) :=
    eq_coeff_one_smul_groupNormElement d
      (single_mul_foxMatrix_det φ hφ)
  have haug :
      augmentation (Abelianization G) d =
        c * (Fintype.card
          (Abelianization G) : ℤ) := by
    have h := congrArg
      (augmentation (Abelianization G)) hd
    simpa [c] using h
  have hnat :
      Int.natAbs
          (augmentation (Abelianization G) d) =
        Fintype.card (Abelianization G) := by
    simpa [d, Nat.card_eq_fintype_card] using
      natAbs_augmentation_foxMatrix_det φ hφ
  have hcprod :
      Int.natAbs c *
          Fintype.card (Abelianization G) =
        Fintype.card (Abelianization G) := by
    calc
      Int.natAbs c *
          Fintype.card (Abelianization G) =
          Int.natAbs
            (c * (Fintype.card
              (Abelianization G) : ℤ)) := by
                simpa only [Int.natAbs_natCast] using
                  (Int.natAbs_mul c
                    (Fintype.card
                      (Abelianization G) : ℤ)).symm
      _ = Int.natAbs
          (augmentation (Abelianization G) d) := by
            rw [haug]
      _ = Fintype.card (Abelianization G) :=
        hnat
  have hcard :
      0 < Fintype.card (Abelianization G) :=
    Fintype.card_pos
  have hcabs : Int.natAbs c = 1 := by
    apply Nat.eq_of_mul_eq_mul_right hcard
    simpa using hcprod
  obtain ⟨u, hu⟩ :=
    (Int.isUnit_iff_natAbs_eq.mpr hcabs)
  refine ⟨u, ?_⟩
  simpa only [d, hu] using hd

theorem exists_unit_foxDeterminantLift_eq_smul_section_norm :
    ∃ u : ℤˣ,
      foxDeterminantLift φ hφ =
        (u : ℤ) •
          abelianizationRingSection
            (groupNormElement (Abelianization G)) := by
  obtain ⟨u, hu⟩ :=
    exists_unit_foxMatrix_det_eq_smul_norm φ hφ
  refine ⟨u, ?_⟩
  unfold foxDeterminantLift
  rw [hu, map_zsmul]

omit [Fintype X] [DecidableEq X] in
include hφ in
theorem generator_mul_section_norm_mem_mixed [Finite X]
    (k : X) :
    groupRingDelta (φ (FreeGroup.of k)) *
        abelianizationRingSection
          (groupNormElement (Abelianization G)) ∈
      mixedAugmentationProduct (commutator G) := by
  classical
  let : Fintype X := Fintype.ofFinite X
  obtain ⟨u, hu⟩ :=
    exists_unit_foxDeterminantLift_eq_smul_section_norm
      φ hφ
  let S : IntegralGroupRing G :=
    abelianizationRingSection
      (groupNormElement (Abelianization G))
  change
    groupRingDelta (φ (FreeGroup.of k)) * S ∈
      mixedAugmentationProduct (commutator G)
  have hm :=
    generator_mul_foxDeterminantLift_mem_mixed
      φ hφ k
  have hrepl :
      groupRingDelta (φ (FreeGroup.of k)) *
          foxDeterminantLift φ hφ =
        (u : ℤ) •
          (groupRingDelta (φ (FreeGroup.of k)) * S) := by
    rw [hu]
    exact Algebra.mul_smul_comm
      (u : ℤ)
      (groupRingDelta (φ (FreeGroup.of k))) S
  have hmScalar :
      (u : ℤ) •
          (groupRingDelta (φ (FreeGroup.of k)) *
            S) ∈
        mixedAugmentationProduct (commutator G) := by
    rw [← hrepl]
    exact hm
  have hmTwice :=
    (mixedAugmentationProduct
      (commutator G)).zsmul_mem hmScalar (u : ℤ)
  have huu : (u : ℤ) * (u : ℤ) = 1 := by
    rw [← pow_two]
    exact Int.isUnit_sq u.isUnit
  have htwice :
      (u : ℤ) •
          ((u : ℤ) •
            (groupRingDelta (φ (FreeGroup.of k)) * S)) =
        groupRingDelta (φ (FreeGroup.of k)) * S := by
    rw [smul_smul, huu, one_smul]
  rw [← htwice]
  exact hmTwice

omit [Fintype X] [DecidableEq X] in
include hφ in
theorem word_mul_section_norm_mem_mixed [Finite X]
    (w : FreeGroup X) :
    groupRingDelta (φ w) *
        abelianizationRingSection
          (groupNormElement (Abelianization G)) ∈
      mixedAugmentationProduct (commutator G) := by
  let S : IntegralGroupRing G :=
    abelianizationRingSection
      (groupNormElement (Abelianization G))
  change
    groupRingDelta (φ w) * S ∈
      mixedAugmentationProduct (commutator G)
  induction w using FreeGroup.induction_on with
  | C1 =>
      simp
  | of k =>
      exact generator_mul_section_norm_mem_mixed
        φ hφ k
  | inv_of k hk =>
      rw [map_inv, groupRingDelta_inv_left,
        mul_assoc]
      exact mul_mem_mixed (commutator G)
        (-MonoidAlgebra.single
          (φ (FreeGroup.of k))⁻¹ 1)
        (groupRingDelta (φ (FreeGroup.of k)) * S) hk
  | mul u v hu hv =>
      rw [map_mul, groupRingDelta_mul_left,
        add_mul, mul_assoc]
      exact
        (mixedAugmentationProduct
          (commutator G)).add_mem
            (mul_mem_mixed (commutator G)
              (MonoidAlgebra.single (φ u) 1)
              (groupRingDelta (φ v) * S) hv)
            hu

omit [Fintype X] [DecidableEq X] in
include hφ in
theorem delta_mul_section_norm_mem_mixed [Finite X]
    (g : G) :
    groupRingDelta g *
        abelianizationRingSection
          (groupNormElement (Abelianization G)) ∈
      mixedAugmentationProduct (commutator G) := by
  obtain ⟨w, rfl⟩ := hφ g
  exact word_mul_section_norm_mem_mixed φ hφ w

omit [Fintype X] [DecidableEq X] in
include hφ in
theorem delta_mul_transversalNormElement_mem_mixed [Finite X]
    (T : (commutator G).LeftTransversal) (g : G) :
    groupRingDelta g *
        transversalNormElement (commutator G) T ∈
      mixedAugmentationProduct (commutator G) := by
  let S : IntegralGroupRing G :=
    abelianizationRingSection
      (groupNormElement (Abelianization G))
  let N : IntegralGroupRing G :=
    transversalNormElement (commutator G) T
  have hδ : groupRingDelta g ∈ ideal G := by
    rw [mem_ideal_iff]
    exact augmentation_groupRingDelta g
  have hker :
      abelianizationRingMap (N - S) = 0 := by
    simp only [map_sub, N, S,
      abelianizationRingMap_transversalNormElement,
      abelianizationRingMap_section, sub_self]
  have hdiff :
      groupRingDelta g * (N - S) ∈
        mixedAugmentationProduct (commutator G) :=
    ideal_mul_mem_mixed_of_abelianizationRingMap_eq_zero
      (groupRingDelta g) (N - S) hδ hker
  have hsection :
      groupRingDelta g * S ∈
        mixedAugmentationProduct (commutator G) :=
    delta_mul_section_norm_mem_mixed φ hφ g
  convert
    (mixedAugmentationProduct (commutator G)).add_mem
      hdiff hsection using 1
  noncomm_ring

end PresentationNorm

/-- If `G` is finitely generated and its abelianization is finite, then
the commutator transfer `G / G' → G' / G''` is trivial. -/
theorem commutatorTransfer_eq_one_of_finite_abelianization
    [Group.FG G] [FiniteIndex (commutator G)] :
    commutatorTransfer (G := G) = 1 := by
  classical
  obtain ⟨X, hX, φ, hφ⟩ :=
    Group.fg_iff_exists_freeGroup_hom_surjective_finite.mp
      (inferInstance : Group.FG G)
  let : Finite X := hX
  let : Fintype X := Fintype.ofFinite X
  let : DecidableEq X := Classical.decEq X
  let T : (commutator G).LeftTransversal := default
  have hnormClass (g : G) :
      deltaNormClass (commutator G) T g = 0 := by
    apply (deltaNormClass_eq_zero_iff (commutator G) T g).2
    exact
      delta_mul_transversalNormElement_mem_mixed
        φ hφ T g
  apply MonoidHom.ext
  intro a
  refine QuotientGroup.induction_on a ?_
  intro g
  change
    commutatorTransfer (G := G) (Abelianization.of g) = 1
  rw [commutatorTransfer_of]
  apply relativeDeltaAbelianization_injective
    (commutator G)
  have hformula :=
    augmentationTransfer_deltaClass_eq_deltaNorm
      (commutator G) T g
  rw [augmentationTransfer_deltaClass, hnormClass] at hformula
  simpa [transferToAbelianization] using hformula

end Witt
end Transfer
end GroupTheory

end

theorem OMA.solution : type_of% @OMA.S_mo_208745.main := by
  intro G _ _
  exact GroupTheory.Transfer.Witt.commutatorTransfer_eq_one_of_finite_abelianization
