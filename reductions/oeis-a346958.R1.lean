import OMAStatements.S_oeis_a346958
import Mathlib

-- Reduction oeis-a346958.R1 of A346958: a(n) is the minimal number of cubes required to make a void of volume n.
-- Credit: @7fff-zip
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# A346958 at the centered octahedral numbers: reduction to two inequalities

Write `B_m` for the l1 ball of radius `m` in `Z^3` and `V m = (2m+1)(2m^2+2m+3)/3`.

Proved here:
* `B_m` has exactly `V m` cells, it is a polycube, and every outside cell adjacent to it lies in
  `B_(m+1)`, so its boundary has at most `V (m+1) - V m = 4(m+1)^2 + 2` cells (the upper bound);
* slicing: for a finite `S` in `Z^3` put `s z` for the number of cells of `S` at height `z` and
  `n z` for the number of cells of `S` together with its boundary at height `z`. Then
  `n z >= s (z-1)`, `n z >= s (z+1)`, and `n z >= s z + b` where `b` is the number of outside
  neighbours, inside the plane, of the slice of `S` at height `z`.

Left as hypotheses:
* `H1`, the vertex isoperimetric inequality of `Z^2` for the l1 metric (Wang and Wang 1977; for
  polyominoes Sieben 2008): a nonempty finite set of `t` cells has `b >= 4` outside neighbours and
  `(b - 2)^2 >= 8 t - 4`, written without subtraction;
* `H2`, an inequality on finitely supported sequences: under the three slice constraints above
  (with `H1` as the only information on `b`), `sum s = V m` forces `sum n >= V (m+1)`.

Numerical evidence for the hypotheses (outside Lean): `H1` holds for all subsets of a 5 x 5 box,
and a dynamic programme over all `s` gives minimum `sum n = V (m+1)` in `H2` for `m <= 6`.
-/

namespace OMA.R_oeis_a346958_R1

open OMA.S_oeis_a346958

/-- The vertex isoperimetric inequality of `Z^2`: a nonempty finite set `T` with `b` outside
cells adjacent to it satisfies `b >= 4` and `8 |T| + 4 b <= b^2 + 8`. -/
def H1 : Prop :=
  ∀ T : Finset (ℤ × ℤ), T.Nonempty →
    4 ≤ ({q : ℤ × ℤ | q ∉ T ∧ ∃ p ∈ T, |p.1 - q.1| + |p.2 - q.2| = 1}).ncard ∧
    8 * T.card + 4 * ({q : ℤ × ℤ | q ∉ T ∧ ∃ p ∈ T, |p.1 - q.1| + |p.2 - q.2| = 1}).ncard ≤
      ({q : ℤ × ℤ | q ∉ T ∧ ∃ p ∈ T, |p.1 - q.1| + |p.2 - q.2| = 1}).ncard ^ 2 + 8

/-- The sequence inequality: `s z` cells in slice `z`, `n z` cells of the closed neighbourhood in
slice `z`; the constraints are those produced by slicing and by `H1`. -/
def H2 : Prop :=
  ∀ (m L : ℕ) (s n : ℤ → ℕ),
    (∀ z : ℤ, s z ≠ 0 → -(L : ℤ) < z ∧ z < (L : ℤ)) →
    (∀ z : ℤ, s (z - 1) ≤ n z) →
    (∀ z : ℤ, s (z + 1) ≤ n z) →
    (∀ z : ℤ, 0 < s z → ∃ b : ℕ, 4 ≤ b ∧ 8 * s z + 4 * b ≤ b ^ 2 + 8 ∧ s z + b ≤ n z) →
    ∑ z ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), s z = (2 * m + 1) * (2 * m ^ 2 + 2 * m + 3) / 3 →
    (2 * m + 3) * (2 * (m + 1) ^ 2 + 2 * (m + 1) + 3) / 3 ≤
      ∑ z ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), n z

-- Arithmetic of `V m`.
theorem V_id (m : ℕ) : (2 * m + 3) * (2 * (m + 1) ^ 2 + 2 * (m + 1) + 3) =
    (2 * m + 1) * (2 * m ^ 2 + 2 * m + 3) + 3 * (4 * (m + 1) ^ 2 + 2) := by ring

theorem V_dvd (m : ℕ) : 3 ∣ (2 * m + 1) * (2 * m ^ 2 + 2 * m + 3) := by
  induction m with
  | zero => norm_num
  | succ k ih =>
    have h := V_id k
    have e : (2 * (k + 1) + 1) * (2 * (k + 1) ^ 2 + 2 * (k + 1) + 3) =
        (2 * k + 1) * (2 * k ^ 2 + 2 * k + 3) + 3 * (4 * (k + 1) ^ 2 + 2) := by ring
    rw [e]
    exact Dvd.dvd.add ih (Dvd.intro _ rfl)

theorem V_succ (m : ℕ) : (2 * m + 3) * (2 * (m + 1) ^ 2 + 2 * (m + 1) + 3) / 3 =
    (2 * m + 1) * (2 * m ^ 2 + 2 * m + 3) / 3 + (4 * (m + 1) ^ 2 + 2) := by
  rw [V_id]
  obtain ⟨c, hc⟩ := V_dvd m
  rw [hc]
  omega

/-- sum over a symmetric integer interval of a function of the absolute value -/
theorem sum_sym (m : ℕ) (G : ℕ → ℕ) :
    ∑ x ∈ Finset.Icc (-(m : ℤ)) m, G x.natAbs = G 0 + 2 * ∑ j ∈ Finset.range m, G (j + 1) := by
  induction m with
  | zero => simp
  | succ k ih =>
    have e : Finset.Icc (-((k + 1 : ℕ) : ℤ)) ((k + 1 : ℕ) : ℤ) =
        insert (-((k + 1 : ℕ) : ℤ)) (insert (((k + 1 : ℕ) : ℤ)) (Finset.Icc (-(k : ℤ)) k)) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      push_cast
      omega
    rw [e, Finset.sum_insert, Finset.sum_insert, ih, Finset.sum_range_succ]
    · have h1 : (-((k + 1 : ℕ) : ℤ)).natAbs = k + 1 := by omega
      have h2 : (((k + 1 : ℕ) : ℤ)).natAbs = k + 1 := by omega
      rw [h1, h2]; ring
    · simp only [Finset.mem_Icc]; push_cast; omega
    · simp only [Finset.mem_insert, Finset.mem_Icc]; push_cast; omega

theorem beta_sum (m : ℕ) : ∑ i ∈ Finset.range m, (2 * i + 1) = m ^ 2 := by
  induction m with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih]; ring

theorem V_sum (m : ℕ) : 3 * ((2 * m ^ 2 + 2 * m + 1) + 2 * ∑ i ∈ Finset.range m, (2 * i ^ 2 + 2 * i + 1)) =
    (2 * m + 1) * (2 * m ^ 2 + 2 * m + 3) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have : 3 * (2 * (k + 1) ^ 2 + 2 * (k + 1) + 1 + 2 * (∑ x ∈ Finset.range k, (2 * x ^ 2 + 2 * x + 1) + (2 * k ^ 2 + 2 * k + 1)))
      = 3 * ((2 * k ^ 2 + 2 * k + 1) + 2 * ∑ i ∈ Finset.range k, (2 * i ^ 2 + 2 * i + 1)) + 3 * (4 * (k+1)^2 + 2) := by ring
    rw [this, ih]; ring

theorem ball2_card (r : ℕ) (B : Finset (ℤ × ℤ))
    (hB : ∀ p : ℤ × ℤ, p ∈ B ↔ |p.1| + |p.2| ≤ (r : ℤ)) : B.card = 2 * r ^ 2 + 2 * r + 1 := by
  have hmaps : Set.MapsTo (fun p : ℤ × ℤ => p.1) (↑B) (↑(Finset.Icc (-(r : ℤ)) r)) := by
    intro p hp
    have h := (hB p).1 hp
    simp only [Finset.coe_Icc, Set.mem_Icc]
    simp only [← Int.natCast_natAbs] at h
    omega
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hfib : ∀ x ∈ Finset.Icc (-(r : ℤ)) r,
      (B.filter (fun p : ℤ × ℤ => p.1 = x)).card = 2 * (r - x.natAbs) + 1 := by
    intro x hx
    simp only [Finset.mem_Icc] at hx
    have hinj : Set.InjOn (fun p : ℤ × ℤ => p.2) (↑(B.filter (fun p : ℤ × ℤ => p.1 = x))) := by
      intro p hp q hq hpq
      rw [Finset.mem_coe, Finset.mem_filter] at hp hq
      exact Prod.ext (hp.2.trans hq.2.symm) hpq
    rw [← Finset.card_image_of_injOn hinj]
    have himg : (B.filter (fun p : ℤ × ℤ => p.1 = x)).image (fun p : ℤ × ℤ => p.2) =
        Finset.Icc (-((r - x.natAbs : ℕ) : ℤ)) ((r - x.natAbs : ℕ) : ℤ) := by
      ext y
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨p, ⟨hp, rfl⟩, rfl⟩
        have h := (hB p).1 hp
        simp only [← Int.natCast_natAbs] at h
        omega
      · intro hy
        refine ⟨(x, y), ⟨(hB (x, y)).2 ?_, rfl⟩, rfl⟩
        simp only [← Int.natCast_natAbs]
        omega
    rw [himg, Int.card_Icc]
    omega
  rw [Finset.sum_congr rfl hfib, sum_sym r (fun j => 2 * (r - j) + 1)]
  have hrefl : ∑ j ∈ Finset.range r, (2 * (r - (j + 1)) + 1) = ∑ j ∈ Finset.range r, (2 * j + 1) := by
    rw [← Finset.sum_range_reflect (fun j => 2 * j + 1) r]
    apply Finset.sum_congr rfl
    intro j hj
    simp only [Finset.mem_range] at hj
    have : r - (j + 1) = r - 1 - j := by omega
    rw [this]
  rw [hrefl, beta_sum]
  simp only [Nat.sub_zero]
  ring

theorem ball3_card (m : ℕ) (B : Finset (ℤ × ℤ × ℤ))
    (hB : ∀ p : ℤ × ℤ × ℤ, p ∈ B ↔ |p.1| + |p.2.1| + |p.2.2| ≤ (m : ℤ)) :
    B.card = (2 * m + 1) * (2 * m ^ 2 + 2 * m + 3) / 3 := by
  have hmaps : Set.MapsTo (fun p : ℤ × ℤ × ℤ => p.1) (↑B) (↑(Finset.Icc (-(m : ℤ)) m)) := by
    intro p hp
    have h := (hB p).1 hp
    simp only [Finset.coe_Icc, Set.mem_Icc]
    simp only [← Int.natCast_natAbs] at h
    omega
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hfib : ∀ x ∈ Finset.Icc (-(m : ℤ)) m,
      (B.filter (fun p : ℤ × ℤ × ℤ => p.1 = x)).card =
        2 * (m - x.natAbs) ^ 2 + 2 * (m - x.natAbs) + 1 := by
    intro x hx
    simp only [Finset.mem_Icc] at hx
    have hinj : Set.InjOn (fun p : ℤ × ℤ × ℤ => p.2) (↑(B.filter (fun p : ℤ × ℤ × ℤ => p.1 = x))) := by
      intro p hp q hq hpq
      rw [Finset.mem_coe, Finset.mem_filter] at hp hq
      exact Prod.ext (hp.2.trans hq.2.symm) hpq
    rw [← Finset.card_image_of_injOn hinj]
    apply ball2_card
    intro q
    simp only [Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨p, ⟨hp, rfl⟩, rfl⟩
      have h := (hB p).1 hp
      simp only [← Int.natCast_natAbs] at h ⊢
      omega
    · intro hq
      refine ⟨(x, q), ⟨(hB (x, q)).2 ?_, rfl⟩, rfl⟩
      simp only [← Int.natCast_natAbs] at hq ⊢
      omega
  rw [Finset.sum_congr rfl hfib, sum_sym m (fun j => 2 * (m - j) ^ 2 + 2 * (m - j) + 1)]
  have hrefl : ∑ j ∈ Finset.range m, (2 * (m - (j + 1)) ^ 2 + 2 * (m - (j + 1)) + 1) =
      ∑ j ∈ Finset.range m, (2 * j ^ 2 + 2 * j + 1) := by
    rw [← Finset.sum_range_reflect (fun j => 2 * j ^ 2 + 2 * j + 1) m]
    apply Finset.sum_congr rfl
    intro j hj
    have : m - (j + 1) = m - 1 - j := by omega
    rw [this]
  rw [hrefl]
  simp only [Nat.sub_zero]
  have h := V_sum m
  omega

theorem step_coord (x : ℤ) (hx : x ≠ 0) : ∃ x' : ℤ, x'.natAbs + 1 = x.natAbs ∧ |x - x'| = 1 ∧ |x' - x| = 1 := by
  rcases lt_or_gt_of_ne hx with h | h
  · refine ⟨x + 1, by omega, ?_, ?_⟩ <;> simp
  · refine ⟨x - 1, by omega, ?_, ?_⟩ <;> simp

theorem ball_conn (m : ℕ) (B : Finset (ℤ × ℤ × ℤ))
    (hB : ∀ p : ℤ × ℤ × ℤ, p ∈ B ↔ |p.1| + |p.2.1| + |p.2.2| ≤ (m : ℤ)) :
    ∀ k : ℕ, ∀ p : ℤ × ℤ × ℤ, p.1.natAbs + p.2.1.natAbs + p.2.2.natAbs = k → p ∈ B →
      Relation.ReflTransGen (fun x y => x ∈ B ∧ y ∈ B ∧ Adj x y) p (0, 0, 0) ∧
      Relation.ReflTransGen (fun x y => x ∈ B ∧ y ∈ B ∧ Adj x y) (0, 0, 0) p := by
  intro k
  induction k with
  | zero =>
    rintro ⟨x, y, z⟩ hk hp
    simp only at hk
    have hx : x = 0 := by omega
    have hy : y = 0 := by omega
    have hz : z = 0 := by omega
    subst hx hy hz
    exact ⟨Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩
  | succ k ih =>
    rintro ⟨x, y, z⟩ hk hp
    simp only at hk
    have hpm := (hB (x, y, z)).1 hp
    simp only [← Int.natCast_natAbs] at hpm
    have key : ∀ q : ℤ × ℤ × ℤ, q.1.natAbs + q.2.1.natAbs + q.2.2.natAbs = k →
        Adj (x, y, z) q → Adj q (x, y, z) →
        Relation.ReflTransGen (fun x y => x ∈ B ∧ y ∈ B ∧ Adj x y) (x, y, z) (0, 0, 0) ∧
        Relation.ReflTransGen (fun x y => x ∈ B ∧ y ∈ B ∧ Adj x y) (0, 0, 0) (x, y, z) := by
      intro q hq h1 h2
      have hqB : q ∈ B := by
        rw [hB]
        simp only [← Int.natCast_natAbs]
        omega
      obtain ⟨i1, i2⟩ := ih q hq hqB
      exact ⟨Relation.ReflTransGen.head ⟨hp, hqB, h1⟩ i1, Relation.ReflTransGen.tail i2 ⟨hqB, hp, h2⟩⟩
    by_cases hx : x ≠ 0
    · obtain ⟨x', h1, h2, h3⟩ := step_coord x hx
      exact key (x', y, z) (by simp only; omega) (by simp [Adj, h2]) (by simp [Adj, h3])
    · by_cases hy : y ≠ 0
      · obtain ⟨y', h1, h2, h3⟩ := step_coord y hy
        exact key (x, y', z) (by simp only; omega) (by simp [Adj, h2]) (by simp [Adj, h3])
      · have hz : z ≠ 0 := by
          intro hz
          rw [not_not] at hx hy
          subst hx hy hz
          simp at hk
        obtain ⟨z', h1, h2, h3⟩ := step_coord z hz
        exact key (x, y, z') (by simp only; omega) (by simp [Adj, h2]) (by simp [Adj, h3])

theorem ball_poly (m : ℕ) (B : Finset (ℤ × ℤ × ℤ))
    (hB : ∀ p : ℤ × ℤ × ℤ, p ∈ B ↔ |p.1| + |p.2.1| + |p.2.2| ≤ (m : ℤ)) : IsPolycube B := by
  intro p hp q hq
  exact Relation.ReflTransGen.trans (ball_conn m B hB _ p rfl hp).1 (ball_conn m B hB _ q rfl hq).2

theorem ball_exists (m : ℕ) : ∃ B : Finset (ℤ × ℤ × ℤ),
    ∀ p : ℤ × ℤ × ℤ, p ∈ B ↔ |p.1| + |p.2.1| + |p.2.2| ≤ (m : ℤ) := by
  refine ⟨((Finset.Icc (-(m : ℤ)) m) ×ˢ ((Finset.Icc (-(m : ℤ)) m) ×ˢ (Finset.Icc (-(m : ℤ)) m))).filter
    (fun p => |p.1| + |p.2.1| + |p.2.2| ≤ (m : ℤ)), ?_⟩
  intro p
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, and_iff_right_iff_imp]
  intro h
  simp only [← Int.natCast_natAbs] at h
  omega

/-- the boundary of the ball of radius m lies in the ball of radius m+1 minus the ball of radius m -/
theorem ball_bd (m : ℕ) (B B' : Finset (ℤ × ℤ × ℤ))
    (hB : ∀ p : ℤ × ℤ × ℤ, p ∈ B ↔ |p.1| + |p.2.1| + |p.2.2| ≤ (m : ℤ))
    (hB' : ∀ p : ℤ × ℤ × ℤ, p ∈ B' ↔ |p.1| + |p.2.1| + |p.2.2| ≤ ((m + 1 : ℕ) : ℤ)) :
    boundarySize B ≤ B'.card - B.card := by
  have hsub : B ⊆ B' := by
    intro p hp
    have h := (hB p).1 hp
    rw [hB']
    push_cast
    omega
  have hset : {q : ℤ × ℤ × ℤ | q ∉ B ∧ ∃ p ∈ B, Adj p q} ⊆ ↑(B' \ B) := by
    rintro q ⟨hq, p, hp, hadj⟩
    simp only [Finset.coe_sdiff, Set.mem_sdiff, Finset.mem_coe]
    refine ⟨?_, hq⟩
    have h := (hB p).1 hp
    rw [hB']
    unfold Adj at hadj
    push_cast
    simp only [← Int.natCast_natAbs] at h hadj ⊢
    omega
  unfold boundarySize
  calc ({q : ℤ × ℤ × ℤ | q ∉ B ∧ ∃ p ∈ B, Adj p q}).ncard ≤ (↑(B' \ B) : Set (ℤ × ℤ × ℤ)).ncard :=
        Set.ncard_le_ncard hset (Finset.finite_toSet _)
    _ = (B' \ B).card := Set.ncard_coe_finset _
    _ = B'.card - B.card := Finset.card_sdiff_of_subset hsub

theorem lower (hH1 : H1) (hH2 : H2) (m : ℕ) (S : Finset (ℤ × ℤ × ℤ))
    (hS : S.card = (2 * m + 1) * (2 * m ^ 2 + 2 * m + 3) / 3) :
    4 * (m + 1) ^ 2 + 2 ≤ boundarySize S := by
  classical
  set K : ℕ := ∑ p ∈ S, (p.1.natAbs + p.2.1.natAbs + p.2.2.natAbs) with hK
  have hKp : ∀ p ∈ S, p.1.natAbs + p.2.1.natAbs + p.2.2.natAbs ≤ K := fun p hp =>
    Finset.single_le_sum (f := fun p : ℤ × ℤ × ℤ => p.1.natAbs + p.2.1.natAbs + p.2.2.natAbs)
      (fun _ _ => Nat.zero_le _) hp
  set Bd : Set (ℤ × ℤ × ℤ) := {q | q ∉ S ∧ ∃ p ∈ S, Adj p q} with hBd
  have hBdK : ∀ q ∈ Bd, q.1.natAbs + q.2.1.natAbs + q.2.2.natAbs ≤ K + 1 := by
    rintro q ⟨_, p, hp, hadj⟩
    have := hKp p hp
    unfold Adj at hadj
    simp only [← Int.natCast_natAbs] at hadj
    omega
  have hfin : Bd.Finite := by
    apply Set.Finite.subset (Finset.finite_toSet
      ((Finset.Icc (-((K + 1 : ℕ) : ℤ)) ((K + 1 : ℕ) : ℤ)) ×ˢ
        ((Finset.Icc (-((K + 1 : ℕ) : ℤ)) ((K + 1 : ℕ) : ℤ)) ×ˢ
          (Finset.Icc (-((K + 1 : ℕ) : ℤ)) ((K + 1 : ℕ) : ℤ)))))
    intro q hq
    have := hBdK q hq
    simp only [Finset.coe_product, Finset.coe_Icc, Set.mem_prod, Set.mem_Icc]
    omega
  set N : Finset (ℤ × ℤ × ℤ) := S ∪ hfin.toFinset with hN
  have hNmem : ∀ q, q ∈ N ↔ q ∈ S ∨ q ∈ Bd := by
    intro q
    rw [hN, Finset.mem_union, Set.Finite.mem_toFinset]
  have hdisj : Disjoint S hfin.toFinset := by
    rw [Finset.disjoint_left]
    intro p hp hp'
    rw [Set.Finite.mem_toFinset] at hp'
    exact hp'.1 hp
  have hNcard : N.card = S.card + boundarySize S := by
    rw [hN, Finset.card_union_of_disjoint hdisj]
    congr 1
    unfold boundarySize
    exact (Set.ncard_eq_toFinset_card Bd hfin).symm
  set L : ℕ := K + 2 with hL
  set s : ℤ → ℕ := fun z => (S.filter (fun p => p.2.2 = z)).card with hs
  set n : ℤ → ℕ := fun z => (N.filter (fun p => p.2.2 = z)).card with hn
  have h1 : ∀ z : ℤ, s z ≠ 0 → -(L : ℤ) < z ∧ z < (L : ℤ) := by
    intro z hz
    obtain ⟨p, hp⟩ := Finset.card_ne_zero.mp hz
    rw [Finset.mem_filter] at hp
    have h := hKp p hp.1
    have h' := hp.2
    omega
  have h2 : ∀ z : ℤ, s (z - 1) ≤ n z := by
    intro z
    apply Finset.card_le_card_of_injOn (fun p : ℤ × ℤ × ℤ => (p.1, p.2.1, p.2.2 + 1))
    · intro p hp
      rw [Finset.mem_coe, Finset.mem_filter] at hp
      rw [Finset.mem_coe, Finset.mem_filter, hNmem]
      refine ⟨?_, by simp only; omega⟩
      by_cases hq : (p.1, p.2.1, p.2.2 + 1) ∈ S
      · exact Or.inl hq
      · exact Or.inr ⟨hq, p, hp.1, by simp [Adj]⟩
    · intro p _ q _ hpq
      simp only [Prod.mk.injEq] at hpq
      exact Prod.ext hpq.1 (Prod.ext hpq.2.1 (by omega))
  have h3 : ∀ z : ℤ, s (z + 1) ≤ n z := by
    intro z
    apply Finset.card_le_card_of_injOn (fun p : ℤ × ℤ × ℤ => (p.1, p.2.1, p.2.2 - 1))
    · intro p hp
      rw [Finset.mem_coe, Finset.mem_filter] at hp
      rw [Finset.mem_coe, Finset.mem_filter, hNmem]
      refine ⟨?_, by simp only; omega⟩
      by_cases hq : (p.1, p.2.1, p.2.2 - 1) ∈ S
      · exact Or.inl hq
      · exact Or.inr ⟨hq, p, hp.1, by simp [Adj]⟩
    · intro p _ q _ hpq
      simp only [Prod.mk.injEq] at hpq
      exact Prod.ext hpq.1 (Prod.ext hpq.2.1 (by omega))
  have h4 : ∀ z : ℤ, 0 < s z →
      ∃ b : ℕ, 4 ≤ b ∧ 8 * s z + 4 * b ≤ b ^ 2 + 8 ∧ s z + b ≤ n z := by
    intro z hz
    set T : Finset (ℤ × ℤ) := (S.filter (fun p => p.2.2 = z)).image (fun p => (p.1, p.2.1)) with hT
    have hTmem : ∀ t : ℤ × ℤ, t ∈ T ↔ (t.1, t.2, z) ∈ S := by
      intro t
      rw [hT, Finset.mem_image]
      constructor
      · rintro ⟨⟨x, y, w⟩, hp, rfl⟩
        rw [Finset.mem_filter] at hp
        have hw : w = z := hp.2
        subst hw
        exact hp.1
      · intro h
        exact ⟨(t.1, t.2, z), by rw [Finset.mem_filter]; exact ⟨h, rfl⟩, rfl⟩
    have hTcard : T.card = s z := by
      rw [hT]
      apply Finset.card_image_of_injOn
      intro p hp q hq hpq
      rw [Finset.mem_coe, Finset.mem_filter] at hp hq
      simp only [Prod.mk.injEq] at hpq
      exact Prod.ext hpq.1 (Prod.ext hpq.2 (hp.2.trans hq.2.symm))
    have hTne : T.Nonempty := by
      rw [← Finset.card_pos, hTcard]
      exact hz
    obtain ⟨hb4, hbineq⟩ := hH1 T hTne
    set Bd2 : Set (ℤ × ℤ) := {q | q ∉ T ∧ ∃ p ∈ T, |p.1 - q.1| + |p.2 - q.2| = 1} with hBd2
    have hfin2 : Bd2.Finite := Set.finite_of_ncard_pos (by omega)
    refine ⟨Bd2.ncard, hb4, by rw [← hTcard]; exact hbineq, ?_⟩
    have hsubN : (S.filter (fun p => p.2.2 = z)) ∪
        hfin2.toFinset.image (fun q : ℤ × ℤ => (q.1, q.2, z)) ⊆ N.filter (fun p => p.2.2 = z) := by
      intro p hp
      rw [Finset.mem_union] at hp
      rw [Finset.mem_filter, hNmem]
      rcases hp with hp | hp
      · rw [Finset.mem_filter] at hp
        exact ⟨Or.inl hp.1, hp.2⟩
      · rw [Finset.mem_image] at hp
        obtain ⟨q, hq, rfl⟩ := hp
        rw [Set.Finite.mem_toFinset] at hq
        obtain ⟨hqT, t, ht, hadj⟩ := hq
        refine ⟨Or.inr ⟨?_, (t.1, t.2, z), (hTmem t).1 ht, ?_⟩, rfl⟩
        · intro h
          exact hqT ((hTmem q).2 h)
        · simpa [Adj] using hadj
    have hdisj2 : Disjoint (S.filter (fun p => p.2.2 = z))
        (hfin2.toFinset.image (fun q : ℤ × ℤ => (q.1, q.2, z))) := by
      rw [Finset.disjoint_left]
      intro p hp hp'
      rw [Finset.mem_image] at hp'
      obtain ⟨q, hq, rfl⟩ := hp'
      rw [Set.Finite.mem_toFinset] at hq
      rw [Finset.mem_filter] at hp
      exact hq.1 ((hTmem q).2 hp.1)
    have hcard2 : (hfin2.toFinset.image (fun q : ℤ × ℤ => (q.1, q.2, z))).card = Bd2.ncard := by
      rw [Finset.card_image_of_injective]
      · exact (Set.ncard_eq_toFinset_card Bd2 hfin2).symm
      · intro a b h
        simp only [Prod.mk.injEq] at h
        exact Prod.ext h.1 h.2.1
    calc s z + Bd2.ncard = ((S.filter (fun p => p.2.2 = z)) ∪
          hfin2.toFinset.image (fun q : ℤ × ℤ => (q.1, q.2, z))).card := by
          rw [Finset.card_union_of_disjoint hdisj2, hcard2]
      _ ≤ n z := Finset.card_le_card hsubN
  have hsum_s : ∑ z ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), s z = S.card := by
    symm
    apply Finset.card_eq_sum_card_fiberwise
    intro p hp
    have := hKp p hp
    simp only [Finset.coe_Icc, Set.mem_Icc]
    omega
  have hsum_n : ∑ z ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), n z = N.card := by
    symm
    apply Finset.card_eq_sum_card_fiberwise
    intro p hp
    rw [Finset.mem_coe, hNmem] at hp
    simp only [Finset.coe_Icc, Set.mem_Icc]
    rcases hp with hp | hp
    · have := hKp p hp
      omega
    · have := hBdK p hp
      omega
  have hfinal := hH2 m L s n h1 h2 h3 h4 (by rw [hsum_s, hS])
  rw [hsum_n, hNcard, hS, V_succ] at hfinal
  omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a346958.main := by
  intro hH1 hH2 m
  obtain ⟨B, hB⟩ := ball_exists m
  obtain ⟨B', hB'⟩ := ball_exists (m + 1)
  have hcard := ball3_card m B hB
  have hcard' := ball3_card (m + 1) B' hB'
  have hbd := ball_bd m B B' hB hB'
  have hpoly := ball_poly m B hB
  have hupper : boundarySize B ≤ 4 * (m + 1) ^ 2 + 2 := by
    rw [hcard, hcard'] at hbd
    have e : (2 * (m + 1) + 1) * (2 * (m + 1) ^ 2 + 2 * (m + 1) + 3) / 3 =
        (2 * m + 3) * (2 * (m + 1) ^ 2 + 2 * (m + 1) + 3) / 3 := by
      have : 2 * (m + 1) + 1 = 2 * m + 3 := by ring
      rw [this]
    rw [e, V_succ] at hbd
    omega
  have hlowerB := lower hH1 hH2 m B hcard
  have hmem : (4 * (m + 1) ^ 2 + 2) ∈ {k : ℕ | ∃ S : Finset (ℤ × ℤ × ℤ),
      S.card = (2 * m + 1) * (2 * m ^ 2 + 2 * m + 3) / 3 ∧ IsPolycube S ∧ boundarySize S = k} :=
    ⟨B, hcard, hpoly, le_antisymm hupper hlowerB⟩
  unfold a
  apply le_antisymm
  · exact Nat.sInf_le hmem
  · obtain ⟨S, hS, _, hk⟩ := Nat.sInf_mem ⟨_, hmem⟩
    rw [← hk]
    exact lower hH1 hH2 m S hS

end OMA.R_oeis_a346958_R1
