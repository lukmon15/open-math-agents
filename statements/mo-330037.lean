import Mathlib

/-!
# How to detect if an element in a completed group algebra is a unit?

Source: https://mathoverflow.net/questions/330037 (ali, 26 April 2019)
Credit: @sobrien032

Question (MathOverflow 330037). For a prime `p` let `K_n = ℚ(μ_{p^n})` and
`G = lim Gal(K_n/ℚ)`. "Consider $g$ a primitive root of unity mod $p^2$: a natural number that
generate $\mathbb{Z}/p^n\mathbb{Z}$ for all $n$. Also consider $\sigma_g$ be the image of $g$
via the natural isomorphism between $\mathbb{Z}_p^\ast$ and $G$. I want to know if
$g-\sigma_g$ or $1-\sigma_g$ is a unit in $Z_p[[G]]$."

`main` states the question's claim itself: for every prime `p` and every such `g`, at least one
of `g - σ_g` and `1 - σ_g` is a unit in `ℤ_p[[G]]`; that is, `main` asks whether at least one
of the two elements is a unit. A proof of `main` answers yes. A disproof of `main` exhibits an
admissible `(p, g)` for which neither `g - σ_g` nor `1 - σ_g` is a unit; since the negation of
the disjunction is the conjunction of the two non-unit statements, it also answers no for each
element separately, the other reading of the question's "or".

Conventions:
* `p` is a prime, given as `Fact p.Prime`.
* The Galois groups. The cyclotomic character identifies `Gal(K_n/ℚ)` with the unit group
  `(ZMod (p ^ n))ˣ` (an automorphism `τ` corresponds to the residue `a` with `τ ζ = ζ ^ a` for a
  primitive `p^n`-th root of unity `ζ`), and restriction from `K_n` to `K_m` (`m ≤ n`)
  corresponds to reduction modulo `p ^ m`. Hence `G` is the inverse limit of the groups
  `(ZMod (p ^ n))ˣ` under reduction, which is `ℤ_p^*`; this is the natural isomorphism of the
  question.
* The completed group algebra `ℤ_p[[G]] = lim_n ℤ_p[Gal(K_n/ℚ)]`. `Layer p n` is the group ring
  of `(ZMod (p ^ n))ˣ` over Mathlib's `PadicInt p`; `transition p h` (for `m ≤ n`) is the ring
  map induced by reduction of units, fixing coefficients; `CompletedGroupAlgebra p` is the
  inverse limit, realised as the subring of all compatible families in the product of the
  layers, with coordinatewise ring operations. The kernels `1 + p^n ℤ_p` of the level maps form
  a basis of neighbourhoods of the identity in `G`, so the cyclotomic levels are cofinal among
  the finite quotients `G/U` defining `ℤ_p[[G]] = lim_U ℤ_p[G/U]`. Each `ℤ_p[G/U]` is a finite
  free `ℤ_p`-module, already `p`-adically complete, so also completing the coefficients gives
  the same ring. Level `n = 0` is the trivial group; it is determined by level `1` and does not
  change the ring.
* The elements `g` and `σ_g`. The natural number `g` is given together with the `p`-adic unit
  `u : (PadicInt p)ˣ` whose value is `g` (it exists exactly when `p` does not divide `g`, which
  holds for every `g` of the question since `g` is a unit modulo `p`; it is unique).
  `unitResidue p n u` is the residue of `u` in `(ZMod (p ^ n))ˣ`, i.e. the residue of `g`.
  `sigma p u` is the compatible family of group basis elements `single (unitResidue p n u) 1`,
  i.e. the group element `σ_g` of `G` viewed in `ℤ_p[[G]]`. In the two differences,
  `(g : CompletedGroupAlgebra p)` is the scalar `g` (that is, `g` times the identity) and `1`
  is the identity of the ring.
* "A natural number that generate `ℤ/p^nℤ` for all `n`" is read, as "primitive root" means, as
  generation of the multiplicative group `(ℤ/p^nℤ)^*` for every `n ≥ 1`:
  `Subgroup.zpowers (unitResidue p n u) = ⊤`. This includes `n = 2`, so `g` is a primitive root
  mod `p^2`. For odd `p` a primitive root mod `p^2` is a primitive root modulo every `p^n`, so
  the two descriptions in the question agree. For `p = 2` no natural number satisfies the
  question's explicit all-`n` condition, since `(ℤ/8ℤ)^*` is not cyclic.
* Not stated: the title's general request for a way to detect units and the closing request
  for "better ways to think about this problem" (method and intuition, not a mathematical
  claim), and the asker's attempted computation, which the asker doubts and which is not part
  of the claim.
-/

namespace OMA.S_mo_330037

/-- The group ring of the level-`n` cyclotomic Galois group over the p-adic integers. -/
abbrev Layer (p : ℕ) [Fact p.Prime] (n : ℕ) :=
  MonoidAlgebra (PadicInt p) (ZMod (p ^ n))ˣ

/-- Transition on group rings induced by reduction of units. -/
noncomputable def transition (p : ℕ) [Fact p.Prime] {m n : ℕ} (h : m ≤ n) :
    Layer p n →+* Layer p m :=
  MonoidAlgebra.mapDomainRingHom (PadicInt p)
    (Units.map (ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ m))).toMonoidHom)

/-- The subring of families compatible under every transition. -/
noncomputable def compatibleFamilies (p : ℕ) [Fact p.Prime] :
    Subring (∀ n : ℕ, Layer p n) where
  carrier := {x | ∀ ⦃m n : ℕ⦄, (h : m ≤ n) → transition p h (x n) = x m}
  zero_mem' := fun _ _ _ => map_zero _
  one_mem' := fun _ _ _ => map_one _
  add_mem' := fun hx hy _ _ h => by
    change transition p h (_ + _) = _ + _
    rw [map_add, hx h, hy h]
  mul_mem' := fun hx hy _ _ h => by
    change transition p h (_ * _) = _ * _
    rw [map_mul, hx h, hy h]
  neg_mem' := fun hx _ _ h => by
    change transition p h (-_) = -_
    rw [map_neg, hx h]

/-- The completed group algebra `ℤ_p[[G]]` of the cyclotomic Galois group. -/
abbrev CompletedGroupAlgebra (p : ℕ) [Fact p.Prime] := ↥(compatibleFamilies p)

/-- The level-`n` residue of a p-adic unit. -/
noncomputable def unitResidue (p : ℕ) [Fact p.Prime] (n : ℕ) (u : (PadicInt p)ˣ) :
    (ZMod (p ^ n))ˣ :=
  Units.map (PadicInt.toZModPow n : PadicInt p →+* ZMod (p ^ n)).toMonoidHom u

/-- The group element of `G` indexed by a p-adic unit, as an element of the completed algebra. -/
noncomputable def sigma (p : ℕ) [Fact p.Prime] (u : (PadicInt p)ˣ) :
    CompletedGroupAlgebra p :=
  ⟨fun n => MonoidAlgebra.single (unitResidue p n u) 1, by
    intro m n h
    change MonoidAlgebra.mapDomain _ (MonoidAlgebra.single _ _) =
      MonoidAlgebra.single _ _
    rw [MonoidAlgebra.mapDomain_single]
    congr 1
    apply Units.ext
    exact DFunLike.congr_fun (PadicInt.zmod_cast_comp_toZModPow m n h) (u : PadicInt p)⟩

/-- The question's claim: for every prime `p` and every natural number `g` that generates the
unit group modulo `p ^ n` for all `n ≥ 1`, at least one of `g - σ_g` and `1 - σ_g` is a unit
of `ℤ_p[[G]]`. -/
theorem main : ∀ (p : ℕ) [Fact p.Prime] (g : ℕ) (u : (PadicInt p)ˣ),
    (u : PadicInt p) = (g : PadicInt p) →
    (∀ n : ℕ, 0 < n → Subgroup.zpowers (unitResidue p n u) = ⊤) →
    IsUnit ((g : CompletedGroupAlgebra p) - sigma p u) ∨ IsUnit (1 - sigma p u) := by
  sorry

end OMA.S_mo_330037
