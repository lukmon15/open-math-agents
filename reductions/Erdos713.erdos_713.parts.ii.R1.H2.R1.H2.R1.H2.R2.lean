import OMAReductions.R_Erdos713_erdos_713_parts_ii_R1_H2_R1_H2_R1
import Mathlib.Combinatorics.SimpleGraph.Hall

/-!
# Regular bipartite hosts for Erdős 713(ii)

A host avoiding the forbidden graph has a bipartite cut retaining at least half its
edges. Regularization preserves a positive proportion of the normalized edge count on
an unbounded sequence of orders. A positive-degree regular bipartite graph has equally
large sides and hence represents a square zero-one matrix. Hall’s theorem lets us
remove perfect matchings until the degree is a power of two, losing less than a
factor of two. A square matrix of order s and degree d has s * d ones.
-/
-- Credit: @saphitv

namespace OMA.R_Erdos713_erdos_713_parts_ii_R1_H2_R1_H2_R1_H2_R2

open Filter Asymptotics SimpleGraph Finset
open scoped Classical Topology

/-- Regularization at polynomial density, restricted to bipartite input.
This follows from Theorem 1.15 of Chakraborti, Janzer, Methuku and Montgomery,
*Regular subgraphs at every density*, https://arxiv.org/abs/2411.11785 . -/
def H1 : Prop :=
  ∀ a : ℝ, a ∈ Set.Ioo 1 2 → ∀ c : ℝ, 0 < c →
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ n : ℕ in atTop, ∀ X : SimpleGraph (Fin n),
      X.IsBipartite → c * (n : ℝ) ^ a ≤ X.edgeFinset.card →
      ∃ (m d : ℕ) (Y : SimpleGraph (Fin m)), Y ⊑ X ∧ Y.IsRegularOfDegree d ∧
        (n : ℝ) ^ b ≤ m ∧ b * c * (m : ℝ) ^ a ≤ Y.edgeFinset.card

/-- The remaining exponent question on square zero-one matrices with every row and
column summing to the same power of two. Containment is tested in the bipartite incidence graph. -/
def H2 : Prop :=
  ∀ (q : ℕ) (G : SimpleGraph (Fin q)), G.Connected → G.IsBipartite →
    (∀ v, 2 ≤ G.degree v) →
    (∀ R : Finset (Fin q), (∀ u v, G.Adj u v → (u ∈ R ↔ v ∉ R)) →
      ∃ v ∉ R, 3 ≤ G.degree v) →
    ∀ β : ℝ, β ∈ Set.Ioo (1 / 2 : ℝ) 1 →
      (∃ C : ℝ, 0 < C ∧ ∀ᶠ s : ℕ in atTop, ∀ (B : SimpleGraph (Fin s ⊕ Fin s)) (j : ℕ),
        B ≤ completeBipartiteGraph _ _ → B.IsRegularOfDegree (2 ^ j) → G.Free B →
        (2 : ℝ) ^ j ≤ C * (s : ℝ) ^ β) →
      (∃ c : ℝ, 0 < c ∧ ∃ᶠ s : ℕ in atTop, ∃ (B : SimpleGraph (Fin s ⊕ Fin s)) (j : ℕ),
        B ≤ completeBipartiteGraph _ _ ∧ B.IsRegularOfDegree (2 ^ j) ∧ G.Free B ∧
        c * (s : ℝ) ^ β ≤ (2 : ℝ) ^ j) →
      β ∈ Set.range ((↑) : ℚ → ℝ)

/-- Count incidences to show that the neighborhood of each set is at least as large as the set. -/
lemma regular_hall {V : Type*} [Fintype V] (B : SimpleGraph V) {d : ℕ}
    (reg : B.IsRegularOfDegree d) (hd : 0 < d) (s : Set V) :
    s.ncard ≤ (⋃ x ∈ s, B.neighborSet x).ncard := by
  let t := ⋃ x ∈ s, B.neighborSet x
  change s.ncard ≤ t.ncard
  rw [Set.ncard_eq_toFinset_card', Set.ncard_eq_toFinset_card']
  apply Nat.le_of_mul_le_mul_right _ hd
  apply Finset.card_mul_le_card_mul B.Adj
  · intro v hv
    have h : t.toFinset.bipartiteAbove B.Adj v = B.neighborFinset v := by
      ext w
      simp only [mem_bipartiteAbove, Set.mem_toFinset, mem_neighborFinset]
      exact ⟨And.right, fun a => ⟨Set.mem_iUnion₂.mpr ⟨v, Set.mem_toFinset.mp hv, a⟩, a⟩⟩
    rw [h, card_neighborFinset_eq_degree, reg v]
  · intro w _
    rw [← reg w, ← card_neighborFinset_eq_degree]
    apply Finset.card_le_card
    intro v hv
    exact (B.mem_neighborFinset _ _).mpr (Finset.mem_filter.mp hv).2.symm

lemma regular_step {V : Type*} [Fintype V] (B : SimpleGraph V) (bip : B.IsBipartite) {d : ℕ}
    (reg : B.IsRegularOfDegree (d + 1)) : ∃ H ≤ B, H.IsRegularOfDegree d := by
  obtain ⟨s, t, part⟩ := bip.exists_isBipartiteWith
  obtain ⟨M, hM⟩ := exists_isPerfectMatching_of_forall_ncard_le part
    (regular_hall B reg (Nat.succ_pos _))
  let P := M.spanningCoe
  have sub : P ≤ B := M.spanningCoe_le
  have one : P.IsRegularOfDegree 1 := by
    intro v
    exact (M.degree_spanningCoe v).trans ((Subgraph.isPerfectMatching_iff_forall_degree.mp hM) v)
  refine ⟨B \ P, sdiff_le, fun v => ?_⟩
  have diff : (B \ P).neighborFinset v = B.neighborFinset v \ P.neighborFinset v := by
    ext w
    simp
  have hc := congrArg Finset.card diff
  rw [Finset.card_sdiff_of_subset
    (show P.neighborFinset v ⊆ B.neighborFinset v from fun w hw => (B.mem_neighborFinset _ _).mpr
      (sub ((P.mem_neighborFinset _ _).mp hw)))] at hc
  simp only [card_neighborFinset_eq_degree, reg.degree_eq, one.degree_eq, Nat.add_sub_cancel] at hc
  convert! hc using 1
  congr 1
  exact Subsingleton.elim _ _

/-- Repeatedly remove perfect matchings to obtain a spanning factor of any smaller degree. -/
lemma regular_factor {V : Type*} [Fintype V] (B : SimpleGraph V) (bip : B.IsBipartite)
    {d : ℕ} (reg : B.IsRegularOfDegree d) (r : ℕ) (hr : r ≤ d) :
    ∃ H ≤ B, H.IsRegularOfDegree r := by
  induction d, hr using Nat.le_induction generalizing B with
  | base => exact ⟨B, le_rfl, reg⟩
  | succ d _ ih =>
    obtain ⟨C, sub, creg⟩ := regular_step B bip reg
    obtain ⟨H, hsub, hreg⟩ := ih C (Colorable.of_hom (Hom.ofLE sub) bip) creg
    exact ⟨H, hsub.trans sub, hreg⟩

lemma square_of_regular {m d : ℕ} (Y : SimpleGraph (Fin m)) (bip : Y.IsBipartite)
    (reg : Y.IsRegularOfDegree d) (pos : 0 < d) :
    ∃ (s : ℕ) (B : SimpleGraph (Fin s ⊕ Fin s)), m = s + s ∧ Nonempty (B ≃g Y) ∧
      B ≤ completeBipartiteGraph _ _ ∧ B.IsRegularOfDegree d := by
  obtain ⟨color⟩ := bip
  let L : Set (Fin m) := {v | color v = 0}
  have part : Y.IsBipartiteWith L Lᶜ := by
    refine ⟨disjoint_compl_right, ?_⟩
    intro v w hvw
    have h := color.valid hvw
    change (color v = 0 ∧ color w ≠ 0) ∨ (color v ≠ 0 ∧ color w = 0)
    omega
  have hs := @isBipartiteWith_sum_degrees_eq _ Y L.toFinset (Lᶜ : Set (Fin m)).toFinset _
    (by simpa using part)
  simp only [reg.degree_eq, sum_const, smul_eq_mul, Set.toFinset_card] at hs
  have same := Nat.eq_of_mul_eq_mul_right pos hs
  let s := Fintype.card L
  let eL : L ≃ Fin s := Fintype.equivFin L
  let eR : (Lᶜ : Set (Fin m)) ≃ Fin s := Fintype.equivFinOfCardEq same.symm
  let e := (eL.symm.sumCongr eR.symm).trans (Equiv.Set.sumCompl L)
  let B := Y.comap e
  let iso : B ≃g Y := ⟨e, Iff.rfl⟩
  refine ⟨s, B, ?_, ⟨iso⟩, ?_, fun v => (iso.degree_eq v).symm.trans (reg (iso v))⟩
  · simpa using (Fintype.card_congr e).symm
  · rintro (i|i) (j|j) edge
    · have h := part.mem_of_adj edge
      change ((eL.symm i).val ∈ L ∧ (eL.symm j).val ∉ L) ∨
        ((eL.symm i).val ∉ L ∧ (eL.symm j).val ∈ L) at h
      have hi := (eL.symm i).property
      have hj := (eL.symm j).property
      tauto
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · have h := part.mem_of_adj edge
      change ((eR.symm i).val ∈ L ∧ (eR.symm j).val ∉ L) ∨
        ((eR.symm i).val ∉ L ∧ (eR.symm j).val ∈ L) at h
      have hi : (eR.symm i).val ∉ L := (eR.symm i).property
      have hj : (eR.symm j).val ∉ L := (eR.symm j).property
      tauto

-- The finite cut averaging argument is adapted from the Erdos147 Janzer reduction by @NicholasWierenga.
/-- A two-colouring retains at least half the edges between its colour classes. -/
lemma exists_bipartite_half {V : Type} [Fintype V] (G : SimpleGraph V) :
    ∃ B : SimpleGraph V, B ≤ G ∧ B.IsBipartite ∧
      G.edgeFinset.card ≤ 2 * B.edgeFinset.card := by
  classical
  let side (c : V → Bool) : Set V := {v | c v = true}
  let cut (c : V → Bool) := G.between (side c) (side c)ᶜ
  let w (c : V → Bool) (e : Sym2 V) : ℕ := if e ∈ (cut c).edgeFinset then 1 else 0
  have cutSum (c : V → Bool) : ∑ e ∈ G.edgeFinset, w c e = (cut c).edgeFinset.card := by
    have hsub : (cut c).edgeFinset ⊆ G.edgeFinset := edgeFinset_mono between_le
    exact (Finset.card_eq_sum_ite hsub).symm
  have cross (c : V → Bool) (a b : V) (hab : G.Adj a b) :
      s(a, b) ∈ (cut c).edgeFinset ↔ c a ≠ c b := by
    simp only [mem_edgeFinset, mem_edgeSet, cut, between_adj, side, Set.mem_compl_iff,
      Set.mem_ofPred_eq, hab, true_and]
    cases c a <;> cases c b <;> decide
  have pairSum (e : Sym2 V) (he : e ∈ G.edgeFinset) :
      (∑ c : V → Bool, (1 : ℕ)) = ∑ c : V → Bool, 2 * w c e := by
    induction e using Sym2.inductionOn with
    | _ a b =>
      have hab : G.Adj a b := by simpa using he
      let flip (c : V → Bool) : V → Bool := fun x => if x = a then !(c x) else c x
      have hinv : Function.Involutive flip := by
        intro c
        funext x
        by_cases hx : x = a <;> simp [flip, hx]
      have swap : (∑ c, w (flip c) s(a, b)) = ∑ c, w c s(a, b) :=
        Fintype.sum_equiv hinv.toPerm _ _ (fun _ => rfl)
      calc
        _ = ∑ c : V → Bool, (w (flip c) s(a, b) + w c s(a, b)) := by
          apply Finset.sum_congr rfl
          intro c _
          simp only [w, cross _ _ _ hab]
          simp only [flip, if_pos rfl, if_neg hab.ne.symm]
          cases c a <;> cases c b <;> decide
        _ = _ := by rw [Finset.sum_add_distrib, swap, ← two_mul, Finset.mul_sum]
  have total : (∑ _c : V → Bool, G.edgeFinset.card) =
      ∑ c : V → Bool, 2 * (cut c).edgeFinset.card := by
    calc
      _ = ∑ _c : V → Bool, ∑ _e ∈ G.edgeFinset, (1 : ℕ) := by simp
      _ = ∑ e ∈ G.edgeFinset, ∑ _c : V → Bool, (1 : ℕ) := Finset.sum_comm
      _ = ∑ e ∈ G.edgeFinset, ∑ c : V → Bool, 2 * w c e :=
        Finset.sum_congr rfl pairSum
      _ = ∑ c : V → Bool, ∑ e ∈ G.edgeFinset, 2 * w c e := Finset.sum_comm
      _ = _ := by simp_rw [← Finset.mul_sum, cutSum]
  obtain ⟨c, _, hc⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty total.le
  exact ⟨cut c, between_le, between_isBipartite disjoint_compl_right, by convert! hc⟩


lemma square_edges {s d : ℕ} (B : SimpleGraph (Fin s ⊕ Fin s)) (reg : B.IsRegularOfDegree d) :
    B.edgeFinset.card = s * d := by
  have h := B.sum_degrees_eq_twice_card_edges
  simp only [reg.degree_eq, sum_const, card_univ, Fintype.card_sum, Fintype.card_fin,
    smul_eq_mul, add_mul] at h
  omega

lemma scale_power {s : ℕ} {a : ℝ} (hs : 0 < s) :
    (s : ℝ) ^ a = (s : ℝ) ^ (a - 1) * s := by
  rw [← Real.rpow_add_one (by exact_mod_cast hs.ne' : (s : ℝ) ≠ 0)]
  ring_nf

lemma regular_upper {q : ℕ} (G : SimpleGraph (Fin q)) {a : ℝ}
    (big : (fun n : ℕ => (extremalNumber n G : ℝ)) =O[atTop] (fun n : ℕ => (n : ℝ) ^ a)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ s : ℕ in atTop, ∀ (B : SimpleGraph (Fin s ⊕ Fin s)) (d : ℕ),
      B ≤ completeBipartiteGraph _ _ → B.IsRegularOfDegree d → G.Free B →
      (d : ℝ) ≤ C * (s : ℝ) ^ (a - 1) := by
  obtain ⟨C, hC, h⟩ := big.exists_pos
  obtain ⟨N, hN⟩ := eventually_atTop.mp h.bound
  refine ⟨C * (2 : ℝ) ^ a, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (max N 1)] with s hs
  intro B d _ reg free
  have hs' : 0 < s := by omega
  have he := card_edgeFinset_le_extremalNumber free
  simp only [Fintype.card_sum, Fintype.card_fin, square_edges B reg] at he
  have bound := hN (s + s) (by omega)
  change ‖(extremalNumber (s + s) G : ℝ)‖ ≤ C * ‖((s + s : ℕ) : ℝ) ^ a‖ at bound
  rw [Real.norm_natCast, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)] at bound
  have hnat : (s : ℝ) * d ≤ (extremalNumber (s + s) G : ℝ) := by exact_mod_cast he
  have hr := hnat.trans bound
  rw [Nat.cast_add, ← two_mul, Real.mul_rpow (by norm_num : 0 ≤ (2 : ℝ)) (Nat.cast_nonneg s),
    scale_power hs'] at hr
  apply (mul_le_mul_iff_left₀ (by exact_mod_cast hs' : 0 < (s : ℝ))).mp
  convert hr using 1 <;> ring

lemma regular_lower {q : ℕ} (G : SimpleGraph (Fin q)) {a : ℝ} (ha : a ∈ Set.Ioo 1 2)
    (extract : H1)
    (sharp : ¬ (fun n : ℕ => (extremalNumber n G : ℝ)) =o[atTop] (fun n : ℕ => (n : ℝ) ^ a)) :
    ∃ c : ℝ, 0 < c ∧ ∃ᶠ s : ℕ in atTop, ∃ (B : SimpleGraph (Fin s ⊕ Fin s)) (d : ℕ),
      B ≤ completeBipartiteGraph _ _ ∧ B.IsRegularOfDegree d ∧ G.Free B ∧
        c * (s : ℝ) ^ (a - 1) ≤ d := by
  rw [isLittleO_iff] at sharp
  push Not at sharp
  obtain ⟨c, hc, freq⟩ := sharp
  obtain ⟨b, hb, avail⟩ := extract a ha (c / 2) (by positivity)
  refine ⟨b * (c / 2), by positivity, frequently_atTop.mpr ?_⟩
  intro S
  have large : ∀ᶠ n : ℕ in atTop, (2 * (S + 1) : ℕ) ≤ (n : ℝ) ^ b :=
    ((tendsto_rpow_atTop hb).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  obtain ⟨n, hbig, hn, avail'⟩ := (freq.and_eventually (large.and avail)).exists
  have hnon : 0 ≤ c * (n : ℝ) ^ a := by positivity
  have strict : c * (n : ℝ) ^ a < extremalNumber (Fintype.card (Fin n)) G := by
    simpa [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) a)] using hbig
  obtain ⟨X, instX, free, hx⟩ := (lt_extremalNumber_iff_of_nonneg G hnon).mp strict
  cases Subsingleton.elim instX (fun u v => Classical.propDecidable (X.Adj u v))
  obtain ⟨Z, sub, bip, hz⟩ := exists_bipartite_half X
  have enough : c / 2 * (n : ℝ) ^ a ≤ Z.edgeFinset.card := by
    have hz' : (X.edgeFinset.card : ℝ) ≤ 2 * Z.edgeFinset.card := by exact_mod_cast hz
    linarith
  obtain ⟨m, d, Y, inc, reg, size, edges⟩ := avail' Z bip enough
  have hm : 2 * (S + 1) ≤ m := by exact_mod_cast hn.trans size
  have hypos : 0 < Y.edgeFinset.card := by
    have h : (0 : ℝ) < b * (c / 2) * (m : ℝ) ^ a :=
      mul_pos (by positivity) (Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < m)) _)
    exact_mod_cast h.trans_le edges
  have hd : 0 < d := by
    by_contra! hd
    have dz : d = 0 := by omega
    have hh := Y.sum_degrees_eq_twice_card_edges
    have hzY : ∑ v, Y.degree v = 0 := by simp [reg.degree_eq, dz]
    rw [hzY] at hh
    omega
  obtain ⟨s, B, hm', ⟨iso⟩, hB, regular⟩ :=
    square_of_regular Y (Colorable.of_hom inc.some.toHom bip) reg hd
  have hs : 0 < s := by omega
  have freeB : G.Free B := fun h => free (((h.trans iso.isContained).trans inc).trans
    (IsContained.of_le sub))
  refine ⟨s, by omega, B, d, hB, regular, freeB, ?_⟩
  have hmono : (s : ℝ) ^ a ≤ (m : ℝ) ^ a :=
    Real.rpow_le_rpow (by positivity) (by exact_mod_cast (by omega : s ≤ m)) (by linarith [ha.1])
  rw [← iso.card_edgeFinset_eq, square_edges B regular, Nat.cast_mul] at edges
  have hbound := (mul_le_mul_of_nonneg_left hmono (by positivity : 0 ≤ b * (c / 2))).trans edges
  rw [scale_power hs] at hbound
  exact le_of_mul_le_mul_right (by simpa only [← mul_assoc, mul_comm (s : ℝ) (d : ℝ)] using hbound)
    (by exact_mod_cast hs : (0 : ℝ) < s)

theorem main : H1 → H2 → OMA.R_Erdos713_erdos_713_parts_ii_R1_H2_R1_H2_R1.H2 := by
  intro extract matrices q G hconn hb hmin hside a ha big sharp
  have hβ : a - 1 ∈ Set.Ioo (1 / 2 : ℝ) 1 := ⟨by linarith [ha.1], by linarith [ha.2]⟩
  apply (show (a - 1 ∈ Set.range ((↑) : ℚ → ℝ)) → a ∈ Set.range ((↑) : ℚ → ℝ) from
    fun ⟨r, hr⟩ => ⟨r + 1, by push_cast; linarith⟩)
  apply matrices q G hconn hb hmin hside (a - 1) hβ
  · obtain ⟨C, hC, upper⟩ := regular_upper G big
    refine ⟨C, hC, ?_⟩
    filter_upwards [upper] with s bound
    intro B j sub reg free
    simpa using bound B (2 ^ j) sub reg free
  · obtain ⟨c, hc, lower⟩ := regular_lower G ⟨by linarith [ha.1], ha.2⟩ extract sharp
    refine ⟨c / 2, by positivity, ?_⟩
    apply (lower.and_eventually (eventually_gt_atTop (0 : ℕ))).mono
    rintro s ⟨⟨B, d, hB, reg, free, bound⟩, hs⟩
    have hpos := Real.rpow_pos_of_pos (by exact_mod_cast hs : 0 < (s : ℝ)) (a - 1)
    have hd : 0 < d := by exact_mod_cast (mul_pos hc hpos).trans_le bound
    let j := Nat.log 2 d
    have bp : (completeBipartiteGraph (Fin s) (Fin s)).IsBipartite := by
      simpa [SimpleGraph.IsBipartite] using (CompleteBipartiteGraph.bicoloring (Fin s) (Fin s)).colorable
    obtain ⟨T, hTB, hT⟩ := regular_factor B (Colorable.of_hom (Hom.ofLE hB) bp) reg
      (2 ^ j) (Nat.pow_log_le_self 2 hd.ne')
    refine ⟨T, j, hTB.trans hB, hT, fun copy => free (copy.trans (.of_le hTB)), ?_⟩
    have hd' : d < 2 ^ j * 2 := by
      simpa [j, pow_succ] using Nat.lt_pow_succ_log_self Nat.one_lt_two d
    have hh : (d : ℝ) < (2 : ℝ) ^ j * 2 := by exact_mod_cast hd'
    linarith

end OMA.R_Erdos713_erdos_713_parts_ii_R1_H2_R1_H2_R1_H2_R2
