import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra

/-!
# Does Mittag-Lefflerness descend?

Source: https://mathoverflow.net/questions/103781

For any faithfully flat map of commutative rings `R → S`, an arbitrary `R`-module
`M` is Mittag-Leffler if its scalar extension `S ⊗[R] M` is Mittag-Leffler over `S`.
The Mittag-Leffler condition is injectivity of the canonical map from the tensor
product with a product of modules to the product of the individual tensor products,
for every family of modules. The universe levels of the rings, module, index type,
and test modules are arbitrary. The test universe over `S` accommodates scalar
extensions of the test modules over `R`.
-/

open scoped TensorProduct

namespace OMA.S_mo_103781

universe uR uS uM uI uN

/-- The product characterization of a Mittag-Leffler module. -/
def IsMittagLeffler (R : Type uR) [CommRing R] (M : Type uM) [AddCommGroup M]
    [Module R M] : Prop :=
  ∀ (ι : Type uI) (N : ι → Type uN) [∀ i, AddCommGroup (N i)]
    [∀ i, Module R (N i)], Function.Injective (TensorProduct.piRightHom R R M N)

/-- The Mittag-Leffler property descends along any faithfully flat ring map. -/
theorem main :
    ∀ (R : Type uR) (S : Type uS) [CommRing R] [CommRing S] [Algebra R S]
      [Module.FaithfullyFlat R S] (M : Type uM) [AddCommGroup M] [Module R M],
      IsMittagLeffler.{uS, max uS uM, uI, max uS uN} S (S ⊗[R] M) →
      IsMittagLeffler.{uR, uM, uI, uN} R M := by sorry

end OMA.S_mo_103781
