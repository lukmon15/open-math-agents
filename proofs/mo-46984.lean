import OMAStatements.S_mo_46984
import Mathlib

namespace OMA.P46984

variable {G : Type} [Group G]

lemma le_normalizer_of_conj {K L : Subgroup G}
    (h : ∀ g ∈ K, ∀ x ∈ L, g * x * g⁻¹ ∈ L) : K ≤ Subgroup.normalizer L := by
  intro g hg
  rw [Subgroup.mem_normalizer_iff]
  intro x
  constructor
  · exact h g hg x
  · intro hx
    have := h g⁻¹ (K.inv_mem hg) _ hx
    simpa [mul_assoc] using this

lemma conj_mem_of_le_normalizer {K L : Subgroup G} (h : K ≤ Subgroup.normalizer L) {g x : G}
    (hg : g ∈ K) (hx : x ∈ L) : g * x * g⁻¹ ∈ L :=
  (Subgroup.mem_normalizer_iff.mp (h hg) x).mp hx

lemma sn_step {L K : Subgroup G} (hLK : L ≤ K) (hN : K ≤ Subgroup.normalizer L) (hK : K.IsSubnormal) :
    L.IsSubnormal :=
  Subgroup.IsSubnormal.step L K hLK hK ((Subgroup.normal_subgroupOf_iff_le_normalizer hLK).mpr hN)

/-- `A` is a normal subgroup of `B`. -/
def R (A B : Subgroup G) : Prop := A ≤ B ∧ B ≤ Subgroup.normalizer A

lemma chain {K : Subgroup G} (hK : K.IsSubnormal) : Relation.ReflTransGen R K ⊤ := by
  induction hK with
  | top => exact Relation.ReflTransGen.refl
  | step H K h_le hSubn hN ih =>
    exact Relation.ReflTransGen.head
      ⟨h_le, (Subgroup.normal_subgroupOf_iff_le_normalizer h_le).mp hN⟩ ih

lemma chain_le {A B : Subgroup G} (h : Relation.ReflTransGen R A B) : A ≤ B := by
  induction h with
  | refl => exact le_rfl
  | tail _ hBC ih => exact ih.trans hBC.1

/-- Lemma L: a perfect subnormal subgroup `A` centralizes every subgroup `U` with
`[U, A] ≤ U` and `U ⊓ A = ⊥`. -/
lemma lemL {A : Subgroup G} (hperf : ⁅A, A⁆ = A) {K : Subgroup G}
    (hc : Relation.ReflTransGen R A K) :
    ∀ U : Subgroup G, U ≤ K → ⁅U, A⁆ ≤ U → U ⊓ A = ⊥ → ⁅U, A⁆ = ⊥ := by
  induction hc with
  | refl =>
    intro U hU _ hd
    have : U = ⊥ := by rw [← hd]; exact (inf_eq_left.mpr hU).symm
    rw [this]; exact Subgroup.commutator_bot_left _
  | @tail B C hAB hBC ih =>
    intro U hU hUA hd
    have hAle : A ≤ B := chain_le hAB
    have h1 : ⁅U, A⁆ ≤ B := by
      rw [Subgroup.commutator_le]
      intro g hg a ha
      have := conj_mem_of_le_normalizer hBC.2 (hU hg) (hAle ha)
      rw [commutatorElement_def]
      exact B.mul_mem this (B.inv_mem (hAle ha))
    have h2 : ⁅⁅U, A⁆, A⁆ = ⊥ :=
      ih ⁅U, A⁆ h1 (Subgroup.commutator_mono hUA le_rfl)
        (by rw [eq_bot_iff, ← hd]; exact inf_le_inf_right _ hUA)
    have h3 : ⁅⁅A, U⁆, A⁆ = ⊥ := by rw [Subgroup.commutator_comm A U]; exact h2
    have h4 := Subgroup.commutator_commutator_eq_bot_of_rotate h3 h2
    rw [hperf] at h4
    rw [Subgroup.commutator_comm]; exact h4

/-- Wielandt: a perfect subnormal subgroup `A` without proper nontrivial normal subgroups is
contained in or centralizes every subnormal subgroup. -/
lemma wielandt {A : Subgroup G} (hA : A.IsSubnormal)
    (hsimple : ∀ L : Subgroup G, L ≤ A → A ≤ Subgroup.normalizer L → L = ⊥ ∨ L = A)
    (hperf : ⁅A, A⁆ = A) {B : Subgroup G} (hB : B.IsSubnormal) : A ≤ B ∨ ⁅B, A⁆ = ⊥ := by
  induction hB with
  | top => exact Or.inl le_top
  | step H K h_le hSubn hN ih =>
    rcases ih with h | h
    · have hKN : K ≤ Subgroup.normalizer H := (Subgroup.normal_subgroupOf_iff_le_normalizer h_le).mp hN
      have hAN : A ≤ Subgroup.normalizer H := h.trans hKN
      have h1 : A ≤ Subgroup.normalizer (H ⊓ A : Subgroup G) := le_normalizer_of_conj (fun g hg x hx =>
        ⟨conj_mem_of_le_normalizer hAN hg hx.1, A.mul_mem (A.mul_mem hg hx.2) (A.inv_mem hg)⟩)
      rcases hsimple (H ⊓ A) inf_le_right h1 with h2 | h2
      · right
        refine lemL hperf (chain hA) H le_top ?_ h2
        rw [Subgroup.commutator_le]
        intro g hg a ha
        have h3 := conj_mem_of_le_normalizer hAN ha (H.inv_mem hg)
        rw [commutatorElement_def]
        have h4 : g * (a * g⁻¹ * a⁻¹) ∈ H := H.mul_mem hg h3
        simpa [mul_assoc] using h4
      · left; exact inf_eq_right.mp h2
    · right; rw [eq_bot_iff, ← h]; exact Subgroup.commutator_mono h_le le_rfl

/-- Lemma J: a subnormal subgroup lies in a maximal normal subgroup `M` or supplements it. -/
lemma sup_max_normal [Finite G] {M : Subgroup G} (hMn : M.Normal)
    (hMmax : ∀ N : Subgroup G, N.Normal → N ≠ ⊤ → Nat.card N ≤ Nat.card M)
    {K : Subgroup G} (hK : K.IsSubnormal) : K ≤ M ∨ K ⊔ M = ⊤ := by
  induction hK with
  | top => exact Or.inr (top_sup_eq M)
  | step H K h_le hSubn hN ih =>
    rcases ih with h | h
    · exact Or.inl (h_le.trans h)
    · have hKN : K ≤ Subgroup.normalizer H :=
        (Subgroup.normal_subgroupOf_iff_le_normalizer h_le).mp hN
      have hnorm : (H ⊔ M).Normal := by
        rw [← Subgroup.normalizer_eq_top_iff, eq_top_iff, ← h]
        refine sup_le ?_ (le_sup_right.trans Subgroup.le_normalizer)
        intro g hg
        have hgM : g ∈ Subgroup.normalizer (M : Set G) := by
          rw [Subgroup.normalizer_eq_top_iff.mpr hMn]; trivial
        rw [Subgroup.mem_normalizer_iff_map_conj_eq, Subgroup.map_sup,
          Subgroup.mem_normalizer_iff_map_conj_eq.mp (hKN hg),
          Subgroup.mem_normalizer_iff_map_conj_eq.mp hgM]
      by_cases htop : H ⊔ M = ⊤
      · exact Or.inr htop
      · left
        have : M = H ⊔ M := Subgroup.eq_of_le_of_card_ge le_sup_right (hMmax _ hnorm htop)
        rw [this]; exact le_sup_left

lemma card_of_sup_top {K M : Subgroup G} [M.Normal] (h : K ⊔ M = ⊤) :
    Nat.card K = Nat.card (K ⊓ M : Subgroup G) * M.index := by
  have h1 : M.relIndex K = M.index := by
    rw [← Subgroup.relIndex_sup_right, h, Subgroup.relIndex_top_right]
  have h2 := Subgroup.relIndex_mul_relIndex (⊥ : Subgroup G) (K ⊓ M) K bot_le inf_le_left
  rw [Subgroup.relIndex_bot_left, Subgroup.relIndex_bot_left, Subgroup.inf_relIndex_left, h1] at h2
  exact h2.symm

/-- Case 1: if some nontrivial subnormal subgroup is commutative, then `G` is a `p`-group. -/
theorem case1 [Finite G]
    (hyp : ∀ H : Subgroup G, H.IsSubnormal → H ≠ ⊥ →
      sSup {K : Subgroup G | K.IsSubnormal ∧ Nonempty (K ≃* H)} = ⊤)
    (hex : ∃ L : Subgroup G, L.IsSubnormal ∧ L ≠ ⊥ ∧ ∀ a ∈ L, ∀ b ∈ L, a * b = b * a) :
    ∃ p : ℕ, p.Prime ∧ IsPGroup p G := by
  classical
  obtain ⟨T, ⟨hTsn, hTne, hTc⟩, hTmin⟩ := Set.exists_min_image
    {L : Subgroup G | L.IsSubnormal ∧ L ≠ ⊥ ∧ ∀ a ∈ L, ∀ b ∈ L, a * b = b * a}
    (fun L => Nat.card L) (Set.toFinite _) hex
  -- the order of `T` is a prime
  have hcard1 : Nat.card T ≠ 1 := fun h => hTne (Subgroup.card_eq_one.mp h)
  obtain ⟨p, hp⟩ : ∃ p : ℕ, p = (Nat.card T).minFac := ⟨_, rfl⟩
  have hpp : p.Prime := hp ▸ Nat.minFac_prime hcard1
  have hpd : p ∣ Nat.card T := hp ▸ Nat.minFac_dvd _
  have : Fact p.Prime := ⟨hpp⟩
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' p hpd
  have hLle : Subgroup.zpowers (x : G) ≤ T := Subgroup.zpowers_le.mpr x.2
  have hLsn : (Subgroup.zpowers (x : G)).IsSubnormal := by
    refine sn_step hLle (le_normalizer_of_conj ?_) hTsn
    intro g hg y hy
    rw [hTc g hg y (hLle hy)]
    simpa using hy
  have hLne : Subgroup.zpowers (x : G) ≠ ⊥ := by
    intro h
    rw [Subgroup.zpowers_eq_bot] at h
    have h1 : orderOf x = 1 := by rw [orderOf_eq_one_iff]; exact Subtype.ext h
    rw [hx] at h1; exact hpp.one_lt.ne' h1
  have hTp : Nat.card T = p := by
    have h1 : Nat.card T ≤ Nat.card (Subgroup.zpowers (x : G)) := hTmin _ ⟨hLsn, hLne, fun a ha b hb => hTc a (hLle ha) b (hLle hb)⟩
    rw [Nat.card_zpowers, Subgroup.orderOf_coe, hx] at h1
    exact le_antisymm h1 (Nat.le_of_dvd Nat.card_pos hpd)
  -- a normal subgroup `M ≠ ⊤` of maximal order
  have hbt : (⊥ : Subgroup G) ≠ ⊤ := fun h => hTne (eq_bot_iff.mpr (h ▸ le_top))
  obtain ⟨M, ⟨hMn, hMne⟩, hMmax⟩ := Set.exists_max_image
    {N : Subgroup G | N.Normal ∧ N ≠ ⊤} (fun N => Nat.card N) (Set.toFinite _)
    ⟨⊥, Subgroup.normal_bot, hbt⟩
  have hMmax' : ∀ N : Subgroup G, N.Normal → N ≠ ⊤ → Nat.card N ≤ Nat.card M :=
    fun N h1 h2 => hMmax N ⟨h1, h2⟩
  have := hMn
  -- every nontrivial subnormal subgroup has a subnormal copy that supplements `M`
  have hcopy : ∀ H : Subgroup G, H.IsSubnormal → H ≠ ⊥ →
      ∃ K : Subgroup G, K.IsSubnormal ∧ Nat.card K = Nat.card H ∧ K ⊔ M = ⊤ := by
    intro H hH hHne
    by_contra hcon
    push Not at hcon
    apply hMne
    rw [eq_top_iff, ← hyp H hH hHne]
    apply sSup_le
    rintro K ⟨hK, ⟨e⟩⟩
    rcases sup_max_normal hMn hMmax' hK with h | h
    · exact h
    · exact absurd h (hcon K hK (Nat.card_congr e.toEquiv))
  have hidx : M.index = p := by
    obtain ⟨T', hT', hc, hs⟩ := hcopy T hTsn hTne
    have h1 := card_of_sup_top hs
    rw [hc, hTp] at h1
    have h2 : M.index ∣ p := Dvd.intro_left _ h1.symm
    rcases (Nat.dvd_prime hpp).mp h2 with h3 | h3
    · exact absurd (Subgroup.index_eq_one.mp h3) hMne
    · exact h3
  have key : ∀ n : ℕ, ∀ K : Subgroup G, K.IsSubnormal → Nat.card K = n →
      ∃ k : ℕ, Nat.card K = p ^ k := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro K hK hn
      by_cases hKb : K = ⊥
      · exact ⟨0, by rw [hKb]; simp⟩
      · obtain ⟨K', hK', hc, hs⟩ := hcopy K hK hKb
        have h1 := card_of_sup_top hs
        rw [hidx] at h1
        have hlt : Nat.card (K' ⊓ M : Subgroup G) < n := by
          rw [← hn, ← hc, h1]
          have h0 : 0 < Nat.card (K' ⊓ M : Subgroup G) := Nat.card_pos
          nlinarith [hpp.two_le]
        obtain ⟨k, hk⟩ := ih _ hlt (K' ⊓ M) (hK'.inf hMn.isSubnormal) rfl
        exact ⟨k + 1, by rw [← hc, h1, hk, pow_succ]⟩
  obtain ⟨k, hk⟩ := key _ ⊤ Subgroup.IsSubnormal.top rfl
  refine ⟨p, hpp, IsPGroup.of_card (n := k) ?_⟩
  rw [← hk]; exact (Subgroup.card_top).symm

/-- Case 2: if no nontrivial subnormal subgroup is commutative, then every characteristic
subgroup is trivial or the whole group. -/
theorem case2 [Finite G]
    (hyp : ∀ H : Subgroup G, H.IsSubnormal → H ≠ ⊥ →
      sSup {K : Subgroup G | K.IsSubnormal ∧ Nonempty (K ≃* H)} = ⊤)
    (hno : ∀ L : Subgroup G, L.IsSubnormal → (∀ a ∈ L, ∀ b ∈ L, a * b = b * a) → L = ⊥)
    (hnt : (⊥ : Subgroup G) ≠ ⊤) :
    ∀ C : Subgroup G, C.Characteristic → C = ⊥ ∨ C = ⊤ := by
  classical
  obtain ⟨T, ⟨hTsn, hTne⟩, hTmin⟩ := Set.exists_min_image
    {L : Subgroup G | L.IsSubnormal ∧ L ≠ ⊥} (fun L => Nat.card L) (Set.toFinite _)
    ⟨⊤, Subgroup.IsSubnormal.top, hnt.symm⟩
  obtain ⟨X, hX⟩ : ∃ X : Set (Subgroup G),
      X = {K : Subgroup G | K.IsSubnormal ∧ Nonempty (K ≃* T)} := ⟨_, rfl⟩
  have hXsup : sSup X = ⊤ := hX ▸ hyp T hTsn hTne
  have hXsn : ∀ K ∈ X, K.IsSubnormal := fun K hK => by rw [hX] at hK; exact hK.1
  have hXiso : ∀ K ∈ X, Nonempty (K ≃* T) := fun K hK => by rw [hX] at hK; exact hK.2
  have hXcard : ∀ K ∈ X, Nat.card K = Nat.card T := fun K hK => by
    obtain ⟨e⟩ := hXiso K hK
    exact Nat.card_congr e.toEquiv
  have hXne : ∀ K ∈ X, K ≠ ⊥ := fun K hK h => by
    have h1 := hXcard K hK
    rw [h] at h1
    exact hTne (Subgroup.card_eq_one.mp (h1.symm.trans (Subgroup.card_eq_one.mpr rfl)))
  have hXsimple : ∀ K ∈ X, ∀ L : Subgroup G, L ≤ K → K ≤ Subgroup.normalizer L →
      L = ⊥ ∨ L = K := by
    intro K hK L hLK hN
    by_cases hL : L = ⊥
    · exact Or.inl hL
    · right
      refine Subgroup.eq_of_le_of_card_ge hLK ?_
      rw [hXcard K hK]; exact hTmin L ⟨sn_step hLK hN (hXsn K hK), hL⟩
  have hXperf : ∀ K ∈ X, ⁅K, K⁆ = K := by
    intro K hK
    have hle : ⁅K, K⁆ ≤ K := by
      rw [Subgroup.commutator_le]; intro a ha b hb
      rw [commutatorElement_def]
      exact K.mul_mem (K.mul_mem (K.mul_mem ha hb) (K.inv_mem ha)) (K.inv_mem hb)
    have hN : K ≤ Subgroup.normalizer (⁅K, K⁆ : Subgroup G) := by
      apply le_normalizer_of_conj
      intro g hg x hx
      have h1 : g * x * g⁻¹ * x⁻¹ ∈ ⁅K, K⁆ := by
        have h0 := Subgroup.commutator_mem_commutator hg (hle hx)
        rwa [commutatorElement_def] at h0
      have h2 := Subgroup.mul_mem _ h1 hx
      simpa using h2
    rcases hXsimple K hK _ hle hN with h | h
    · exfalso
      apply hXne K hK
      apply hno K (hXsn K hK)
      intro a ha b hb
      have h3 := Subgroup.commutator_eq_bot_iff_le_centralizer.mp h
      exact Subgroup.mem_centralizer_iff.mp (h3 hb) a ha
    · exact h
  have hXcomm : ∀ K ∈ X, ∀ K' ∈ X, K ≠ K' → K' ≤ Subgroup.centralizer (K : Set G) := by
    intro K hK K' hK' hne
    rcases wielandt (hXsn K hK) (hXsimple K hK) (hXperf K hK) (hXsn K' hK') with h | h
    · exact absurd (Subgroup.eq_of_le_of_card_ge h (by rw [hXcard K hK, hXcard K' hK'])) hne
    · exact Subgroup.commutator_eq_bot_iff_le_centralizer.mp h
  -- the direct product decomposition
  obtain ⟨e⟩ : Nonempty (∀ i : X, ((i : Subgroup G) ≃* T)) :=
    ⟨fun i => Classical.choice (hXiso i.1 i.2)⟩
  obtain ⟨ϕ, hϕ⟩ : ∃ ϕ : ∀ _ : X, T →* G,
      ϕ = fun i : X => (i.1.subtype).comp (e i).symm.toMonoidHom := ⟨_, rfl⟩
  have hϕmem : ∀ (i : X) (t : T), ϕ i t ∈ (i : Subgroup G) := fun i t => by
    rw [hϕ]; exact ((e i).symm t).2
  have hϕe : ∀ (i : X) (k : (i : Subgroup G)), ϕ i (e i k) = k := fun i k => by
    rw [hϕ]; simp
  have hϕrange : ∀ i : X, (ϕ i).range = (i : Subgroup G) := by
    intro i; ext x; constructor
    · rintro ⟨t, rfl⟩; exact hϕmem i t
    · intro hx; exact ⟨e i ⟨x, hx⟩, hϕe i ⟨x, hx⟩⟩
  have hϕinj : ∀ i, Function.Injective (ϕ i) := fun i => by
    intro a b hab
    rw [hϕ] at hab
    exact (e i).symm.injective (Subtype.ext hab)
  have hcomm : Pairwise fun i j : X => ∀ x y : T, Commute (ϕ i x) (ϕ j y) := by
    intro i j hij x y
    have h := hXcomm i.1 i.2 j.1 j.2 (fun h => hij (Subtype.ext h))
    exact Subgroup.mem_centralizer_iff.mp (h (hϕmem j y)) _ (hϕmem i x)
  have hind : iSupIndep fun i : X => (ϕ i).range := by
    rw [funext hϕrange, iSupIndep_def]
    intro i
    have hcen : (⨆ j, ⨆ (_ : j ≠ i), (j : Subgroup G)) ≤ Subgroup.centralizer (i.1 : Set G) :=
      iSup_le fun j => iSup_le fun hj => hXcomm i.1 i.2 j.1 j.2 (fun h => hj (Subtype.ext h.symm))
    rw [disjoint_iff]
    apply hno
    · refine sn_step inf_le_left (le_normalizer_of_conj ?_) (hXsn i.1 i.2)
      intro g hg x hx
      have h1 : g * x = x * g := Subgroup.mem_centralizer_iff.mp (hcen hx.2) g hg
      rw [h1, mul_inv_cancel_right]; exact hx
    · intro a ha b hb
      exact Subgroup.mem_centralizer_iff.mp (hcen hb.2) a ha.1
  have : Fintype X := Fintype.ofFinite X
  have hΨinj : Function.Injective (MonoidHom.noncommPiCoprod ϕ hcomm) :=
    MonoidHom.injective_noncommPiCoprod_of_iSupIndep ϕ hind hϕinj
  have hΨsurj : Function.Surjective (MonoidHom.noncommPiCoprod ϕ hcomm) := by
    rw [← MonoidHom.range_eq_top, MonoidHom.noncommPiCoprod_range, funext hϕrange,
      ← sSup_eq_iSup']
    exact hXsup
  obtain ⟨E, hE'⟩ : ∃ E : (X → T) ≃* G, ∀ f, E f = MonoidHom.noncommPiCoprod ϕ hcomm f :=
    ⟨MulEquiv.ofBijective _ ⟨hΨinj, hΨsurj⟩, fun f => rfl⟩
  have hE : ∀ (i : X) (t : T), E (Pi.mulSingle i t) = ϕ i t := fun i t => by
    rw [hE']; exact MonoidHom.noncommPiCoprod_mulSingle ϕ i t
  -- characteristic subgroups
  intro C hC
  by_cases hCb : C = ⊥
  · exact Or.inl hCb
  right
  have hCn : C.Normal := Subgroup.normal_of_characteristic C
  have hCsn : C.IsSubnormal := hCn.isSubnormal
  have hex : ∃ K0 ∈ X, K0 ≤ C := by
    by_contra hcon
    push Not at hcon
    apply hCb
    apply hno C hCsn
    have hall : (⊤ : Subgroup G) ≤ Subgroup.centralizer (C : Set G) := by
      rw [← hXsup]
      apply sSup_le
      intro K hK
      rcases wielandt (hXsn K hK) (hXsimple K hK) (hXperf K hK) hCsn with h | h
      · exact absurd h (hcon K hK)
      · exact Subgroup.le_centralizer_iff.mp (Subgroup.commutator_eq_bot_iff_le_centralizer.mp h)
    intro a ha b hb
    exact Subgroup.mem_centralizer_iff.mp (hall (Subgroup.mem_top b)) a ha
  obtain ⟨K0, hK0, hK0C⟩ := hex
  rw [eq_top_iff, ← hXsup]
  apply sSup_le
  intro K1 hK1 k hk
  obtain ⟨i0, hi0⟩ : ∃ i0 : X, i0 = ⟨K0, hK0⟩ := ⟨_, rfl⟩
  obtain ⟨i1, hi1⟩ : ∃ i1 : X, i1 = ⟨K1, hK1⟩ := ⟨_, rfl⟩
  obtain ⟨τ, hτ'⟩ : ∃ τ : (X → T) ≃* (X → T), ∀ f j, τ f j = f (Equiv.swap i0 i1 j) :=
    ⟨{ toFun := fun f => f ∘ Equiv.swap i0 i1
       invFun := fun f => f ∘ Equiv.swap i0 i1
       left_inv := fun f => by funext j; simp
       right_inv := fun f => by funext j; simp
       map_mul' := fun f g => rfl }, fun f j => rfl⟩
  have hτ : ∀ t : T, τ (Pi.mulSingle i0 t) = Pi.mulSingle i1 t := by
    intro t; funext j
    rw [hτ']
    by_cases hj : j = i1
    · rw [hj]; simp
    · have h1 : Equiv.swap i0 i1 j ≠ i0 := fun h => hj (by
        rw [Equiv.swap_apply_eq_iff] at h; simpa using h)
      rw [Pi.mulSingle_eq_of_ne h1, Pi.mulSingle_eq_of_ne hj]
  have hσ := Subgroup.characteristic_iff_map_le.mp hC (E.symm.trans (τ.trans E))
  apply hσ
  have hk1 : k ∈ (i1 : Subgroup G) := by rw [hi1]; exact hk
  have hi0' : (i0 : Subgroup G) = K0 := by rw [hi0]
  have hmem : ϕ i0 (e i1 ⟨k, hk1⟩) ∈ C := hK0C (hi0' ▸ hϕmem i0 (e i1 ⟨k, hk1⟩))
  refine ⟨ϕ i0 (e i1 ⟨k, hk1⟩), hmem, ?_⟩
  show E (τ (E.symm (ϕ i0 (e i1 ⟨k, hk1⟩)))) = k
  rw [← hE i0, MulEquiv.symm_apply_apply, hτ, hE]
  exact hϕe i1 ⟨k, hk1⟩

end OMA.P46984

theorem OMA.solution : type_of% @OMA.S_mo_46984.main := by
  intro G _ _ hyp
  by_cases hex : ∃ L : Subgroup G, L.IsSubnormal ∧ L ≠ ⊥ ∧ ∀ a ∈ L, ∀ b ∈ L, a * b = b * a
  · exact Or.inr (OMA.P46984.case1 hyp hex)
  · by_cases hnt : (⊥ : Subgroup G) = ⊤
    · right
      refine ⟨2, Nat.prime_two, IsPGroup.of_card (n := 0) ?_⟩
      rw [← Subgroup.card_top, ← hnt]
      simp
    · left
      refine ⟨?_, OMA.P46984.case2 hyp ?_ hnt⟩
      · exact Subgroup.nontrivial_iff.mp ⟨⟨⊥, ⊤, hnt⟩⟩
      · intro L hL hc
        by_contra hne
        exact hex ⟨L, hL, hne, hc⟩
