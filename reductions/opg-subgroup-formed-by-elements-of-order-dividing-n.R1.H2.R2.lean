import OMAReductions.R_opg_subgroup_formed_by_elements_of_order_dividing_n_R1
import Mathlib

/-!
# Frobenius' subgroup theorem by descent on finite sections

The proper-subgroup and normal-kernel steps use a bound of at most n roots,
which passes to smaller groups. All finite solvable groups are covered once
the coprime transfer is supplied. For the remaining groups H2 asks only for
a strict numerical inequality. Compare Y. Berkovich, Glasnik Matematički 45
(2010), Theorem 2.1 and Remark 2.3.
-/

namespace OMA.R_opg_subgroup_formed_by_elements_of_order_dividing_n_R1_H2_R2

theorem card_preimage {G : Type} [Group G] (K : Subgroup G) [K.Normal]
    (T : Set (G ⧸ K)) :
    ((QuotientGroup.mk' K) ⁻¹' T).ncard = Nat.card K * T.ncard :=
  (Nat.card_congr (QuotientGroup.preimageMkEquivSubgroupProdSet K T)).trans (Nat.card_prod K T)

private theorem subgroup_root_bound {G : Type} [Group G] [Finite G]
    {n : ℕ} (H : Subgroup G) (hH : Nat.card H = n) :
    n ≤ {x : G | x ^ n = 1}.ncard := by
  rw [← hH]
  exact Set.ncard_le_ncard (s := (H : Set G))
    (fun x hx => orderOf_dvd_iff_pow_eq_one.mp (H.orderOf_dvd_natCard hx))

/-- If all elements of a normal kernel are n-roots, take d = gcd(n, |K|).
Every lift of an (n/d)-root is an n-root. A subgroup in the smaller
quotient supplies the opposite cardinal bound, which forces d = |K|. -/
private theorem lift_root_kernel {G : Type} [Group G] [Finite G] (K : Subgroup G)
    [K.Normal] {n : ℕ} (hn : 0 < n) (hd : n ∣ Nat.card G)
    (bound : {x : G | x ^ n = 1}.ncard ≤ n) (allK : ∀ x ∈ K, x ^ n = 1)
    (rec : ∀ m : ℕ, 0 < m → m ∣ Nat.card (G ⧸ K) →
      {y : G ⧸ K | y ^ m = 1}.ncard ≤ m → ∃ J : Subgroup (G ⧸ K), Nat.card J = m) :
    ∃ H : Subgroup G, Nat.card H = n := by
  let h := Nat.card K
  let d := n.gcd h
  let m := n / d
  let s := h / d
  have dpos : 0 < d := Nat.gcd_pos_of_pos_left _ hn
  have dlo : d ≤ h := Nat.le_of_dvd Nat.card_pos (Nat.gcd_dvd_right n h)
  have mn : m * d = n := Nat.div_mul_cancel (Nat.gcd_dvd_left n h)
  have sh : s * d = h := Nat.div_mul_cancel (Nat.gcd_dvd_right n h)
  have mpos : 0 < m := Nat.div_pos (Nat.le_of_dvd hn (Nat.gcd_dvd_left n h)) dpos
  have cop : m.Coprime s := Nat.coprime_div_gcd_div_gcd dpos
  have hmdiv : m ∣ Nat.card (G ⧸ K) := by
    apply cop.dvd_of_dvd_mul_right
    apply Nat.dvd_of_mul_dvd_mul_right dpos
    calc
      m * d = n := mn
      _ ∣ Nat.card G := hd
      _ = Nat.card (G ⧸ K) * h := K.card_eq_card_quotient_mul_card_subgroup
      _ = _ := by rw [mul_assoc, sh]
  let T := {y : G ⧸ K | y ^ m = 1}
  have hmul : h * T.ncard ≤ n := by
    apply le_trans _ bound
    rw [show h * T.ncard = ((QuotientGroup.mk' K) ⁻¹' T).ncard by
      exact (card_preimage K T).symm]
    refine Set.ncard_le_ncard ?_
    intro x hx
    have hxK : x ^ m ∈ K := (QuotientGroup.eq_one_iff _).mp (by
      change QuotientGroup.mk' K (x ^ m) = 1
      rw [map_pow]
      exact hx)
    change x ^ n = 1
    rw [← mn, pow_mul]
    exact orderOf_dvd_iff_pow_eq_one.mp (Nat.dvd_gcd
      (orderOf_dvd_iff_pow_eq_one.mpr (allK _ hxK)) (K.orderOf_dvd_natCard hxK))
  have hb : T.ncard ≤ m := by
    apply Nat.le_of_mul_le_mul_left (c := d) _ dpos
    calc
      d * T.ncard ≤ h * T.ncard := Nat.mul_le_mul_right _ dlo
      _ ≤ n := hmul
      _ = d * m := mn.symm.trans (mul_comm _ _)
  obtain ⟨J, hJ⟩ := rec m mpos hmdiv hb
  have hlo : m ≤ T.ncard := subgroup_root_bound J hJ
  refine ⟨J.comap (QuotientGroup.mk' K), ?_⟩
  calc
    _ = h * Nat.card J := card_preimage K (J : Set (G ⧸ K))
    _ = h * m := congrArg (h * ·) hJ
    _ = n := le_antisymm ((Nat.mul_le_mul_left h hlo).trans hmul)
      (by rw [← mn, mul_comm m]; exact Nat.mul_le_mul_right _ dlo)

/-- A nontrivial abelian normal subgroup has either coprime order or a
nontrivial normal subgroup consisting entirely of n-roots. -/
private theorem abelian_descent {G : Type} [Group G] [Finite G] (A : Subgroup G)
    [A.Normal] [IsMulCommutative A] (ha : A ≠ ⊥) (n : ℕ) :
    ∃ K : Subgroup G, K.Normal ∧ K ≠ ⊥ ∧
      ((∀ x ∈ K, x ^ n = 1) ∨ (Nat.card K).Coprime n) := by
  by_cases hc : (Nat.card A).Coprime n
  · exact ⟨A, inferInstance, ha, Or.inr hc⟩
  obtain ⟨p, hp, hcard, hn⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨t, ht⟩ := exists_prime_orderOf_dvd_card' (G := A) p hcard
  let K : Subgroup G :=
    { carrier := {x | x ∈ A ∧ x ^ n = 1}
      one_mem' := ⟨A.one_mem, one_pow _⟩
      mul_mem' := fun {x y} hx hy => by
        have hxy : Commute x y := congrArg Subtype.val (mul_comm' (⟨x, hx.1⟩ : A) ⟨y, hy.1⟩)
        exact ⟨A.mul_mem hx.1 hy.1, by rw [hxy.mul_pow, hx.2, hy.2, one_mul]⟩
      inv_mem' := fun {x} hx => ⟨A.inv_mem hx.1, by rw [inv_pow, hx.2, inv_one]⟩ }
  have knormal : K.Normal := ⟨fun x hx g => ⟨(inferInstance : A.Normal).conj_mem x hx.1 g, by
    rw [conj_pow, hx.2, mul_one, mul_inv_cancel]⟩⟩
  have tpow : t ^ n = 1 := orderOf_dvd_iff_pow_eq_one.mp (ht ▸ hn)
  have tmem : (t : G) ∈ K := ⟨t.2, congrArg Subtype.val tpow⟩
  have tne : (t : G) ≠ 1 := by
    intro h
    have he : t = 1 := Subtype.ext h
    rw [he, orderOf_one] at ht
    exact hp.ne_one ht.symm
  have kne : K ≠ ⊥ := K.nontrivial_iff_ne_bot.mp
    (K.nontrivial_iff_exists_ne_one.mpr ⟨t, tmem, tne⟩)
  exact ⟨K, knormal, kne, Or.inl fun _ hx => hx.2⟩

private theorem solvable_trivial {G : Type} [Group G] [Group.IsSolvable G]
    (radical : ∀ A : Subgroup G, A.Normal → IsMulCommutative A → A = ⊥) :
    (⊤ : Subgroup G) = ⊥ := by
  obtain ⟨k, hk⟩ := Group.IsSolvable.solvable (G := G)
  have collapse (j : ℕ) : derivedSeries G j = ⊥ → (⊤ : Subgroup G) = ⊥ := by
    induction j with
    | zero => exact id
    | succ j ih =>
      intro h
      exact ih (radical _ (derivedSeries_normal G j) (Subgroup.commutator_self_eq_bot_iff.mp h))
  exact collapse k hk

/-- Root projection and subgroup lifting through a normal kernel of order coprime to n. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] (K : Subgroup G) [K.Normal] (n : ℕ),
    0 < n → (Nat.card K).Coprime n →
    {y : G ⧸ K | y ^ n = 1}.ncard ≤ {x : G | x ^ n = 1}.ncard ∧
    ∀ J : Subgroup (G ⧸ K), Nat.card J = n → ∃ H : Subgroup G, Nat.card H = n

/-- Strict root-counting inequality for pairs admitting no proper subgroup or normal quotient descent. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] (n : ℕ),
    1 < n → n < Nat.card G → n ∣ Nat.card G →
    (∀ A : Subgroup G, A.Normal → IsMulCommutative A → A = ⊥) →
    (¬ ∃ M : Subgroup G, M ≠ ⊤ ∧ n ∣ Nat.card M) →
    (¬ ∃ K : Subgroup G, K.Normal ∧ K ≠ ⊥ ∧
      ((∀ x ∈ K, x ^ n = 1) ∨ (Nat.card K).Coprime n)) →
    n < {x : G | x ^ n = 1}.ncard

theorem descent (coprimeLift : H1) (P : (G : Type) → [Group G] → Prop)
    (subP : ∀ (G : Type) [Group G] [Fintype G] (M : Subgroup G), P G → P M)
    (quoP : ∀ (G : Type) [Group G] [Fintype G] (K : Subgroup G) [K.Normal], P G → P (G ⧸ K))
    (leaf : ∀ (G : Type) [Group G] [Fintype G] (n : ℕ), P G →
    1 < n → n < Nat.card G → n ∣ Nat.card G →
    (∀ A : Subgroup G, A.Normal → IsMulCommutative A → A = ⊥) →
    (¬ ∃ M : Subgroup G, M ≠ ⊤ ∧ n ∣ Nat.card M) →
    (¬ ∃ K : Subgroup G, K.Normal ∧ K ≠ ⊥ ∧
      ((∀ x ∈ K, x ^ n = 1) ∨ (Nat.card K).Coprime n)) →
    n < {x : G | x ^ n = 1}.ncard)
    (G : Type) [Group G] [Fintype G] (hP : P G) (n : ℕ) (hn : 0 < n)
    (hd : n ∣ Nat.card G) (bound : {x : G | x ^ n = 1}.ncard ≤ n) :
    ∃ H : Subgroup G, Nat.card H = n := by
  classical
  suffices step : ∀ size : ℕ, ∀ (A : Type) [Group A] [Fintype A], Nat.card A = size →
      P A → ∀ k : ℕ, 0 < k → k ∣ Nat.card A → {x : A | x ^ k = 1}.ncard ≤ k →
        ∃ H : Subgroup A, Nat.card H = k from step _ G rfl hP n hn hd bound
  intro size
  induction size using Nat.strong_induction_on with
  | h size ih =>
    intro A _ _ hs hA k hk divides smallRoots
    by_cases hone : k = 1
    · exact ⟨⊥, Subgroup.card_bot.trans hone.symm⟩
    by_cases hall : k = Nat.card A
    · exact ⟨⊤, Subgroup.card_top.trans hall.symm⟩
    by_cases proper : ∃ M : Subgroup A, M ≠ ⊤ ∧ k ∣ Nat.card M
    · obtain ⟨M, hM, hmdiv⟩ := proper
      let := Fintype.ofFinite M
      have smaller : Nat.card M < size := by
        rw [← hs]
        apply lt_of_not_ge
        exact fun h => hM (Subgroup.eq_of_le_of_card_ge (show M ≤ (⊤ : Subgroup A) from le_top)
          (by simpa only [Subgroup.card_top] using h))
      have hb : {x : M | x ^ k = 1}.ncard ≤ k := by
        apply le_trans _ smallRoots
        exact Set.ncard_le_ncard_of_injOn M.subtype
          (fun x hx => by change (x : A) ^ k = 1; exact congrArg Subtype.val hx)
          M.subtype_injective.injOn
      obtain ⟨J, hJ⟩ := ih _ smaller M rfl (subP A M hA) k hk hmdiv hb
      exact ⟨J.map M.subtype, (M.card_subtype J).trans hJ⟩
    by_cases compatible : ∃ K : Subgroup A, K.Normal ∧ K ≠ ⊥ ∧
        ((∀ x ∈ K, x ^ k = 1) ∨ (Nat.card K).Coprime k)
    · obtain ⟨K, normal, nontriv, rootOrCoprime⟩ := compatible
      let : K.Normal := normal
      let := Fintype.ofFinite (A ⧸ K)
      have hcard := K.card_eq_card_quotient_mul_card_subgroup
      have smaller : Nat.card (A ⧸ K) < size := by
        rw [← hs, hcard]
        exact lt_mul_of_one_lt_right Nat.card_pos (K.one_lt_card_iff_ne_bot.mpr nontriv)
      have forQuotient := ih _ smaller (A ⧸ K) rfl (quoP A K hA)
      rcases rootOrCoprime with allK | coprime
      · exact lift_root_kernel K hk divides smallRoots allK forQuotient
      · have hqd : k ∣ Nat.card (A ⧸ K) := coprime.symm.dvd_of_dvd_mul_right (hcard ▸ divides)
        obtain ⟨hc, liftJ⟩ := coprimeLift A K k hk coprime
        obtain ⟨J, hJ⟩ := forQuotient k hk hqd (hc.trans smallRoots)
        exact liftJ J hJ
    · have radical : ∀ M : Subgroup A, M.Normal → IsMulCommutative M → M = ⊥ := by
        intro M norm comm
        let : M.Normal := norm
        let : IsMulCommutative M := comm
        by_contra h
        exact compatible (abelian_descent M h k)
      have klo : 1 < k := by omega
      have khi : k < Nat.card A := lt_of_le_of_ne (Nat.le_of_dvd Nat.card_pos divides) hall
      exact False.elim (smallRoots.not_gt (leaf A k hA klo khi divides radical proper compatible))

/-- The descent proves the entire finite solvable case from the coprime lifting lemma alone. -/
theorem solvable_case (coprimeLift : H1) (G : Type) [Group G] [Fintype G]
    [Group.IsSolvable G] (n : ℕ) (hn : 0 < n) (hd : n ∣ Nat.card G)
    (bound : {x : G | x ^ n = 1}.ncard ≤ n) : ∃ H : Subgroup G, Nat.card H = n := by
  apply descent coprimeLift (@Group.IsSolvable) _ _ _
    G inferInstance n hn hd bound
  · intro A _ _ M h
    let : Group.IsSolvable A := h
    infer_instance
  · intro A _ _ K _ h
    let : Group.IsSolvable A := h
    infer_instance
  · intro A _ _ k h klo khi _ radical _ _
    let : Group.IsSolvable A := h
    have ht := solvable_trivial radical
    have hsize : Nat.card A = 1 := by
      rw [← Subgroup.card_top, ht, Subgroup.card_bot]
    omega

theorem main : H1 → H2 → OMA.R_opg_subgroup_formed_by_elements_of_order_dividing_n_R1.H2 := by
  intro coprimeLift leaf G _ _ n hn divides _ roots
  obtain ⟨H, hH⟩ := descent coprimeLift (fun _ [_] => True)
    (by intros; trivial) (by intros; trivial) (fun A _ _ k _ => leaf A k) G trivial n hn
    (by simpa only [Nat.card_eq_fintype_card] using divides) roots.le
  have hsub : (H : Set G) ⊆ {x : G | x ^ n = 1} := by
    intro x hx
    change x ^ n = 1
    rw [← hH]
    exact orderOf_dvd_iff_pow_eq_one.mp (H.orderOf_dvd_natCard hx)
  have heq := Set.eq_of_subset_of_ncard_le hsub (by rw [roots]; exact hH.ge)
  exact ⟨H, fun x => Set.ext_iff.mp heq x⟩

end OMA.R_opg_subgroup_formed_by_elements_of_order_dividing_n_R1_H2_R2
