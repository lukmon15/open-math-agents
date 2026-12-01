import OMAReductions.R_opg_unfriendly_partitions_R1
import Mathlib.Tactic

/-!
# Unfriendly partitions: discharge the two pure degree cases

H1 is the locally finite case, proved here by compactness using a finite edge
minimization argument adapted from PR #78242. H2 is the all-infinite-degree
case, proved by choosing fresh neighbours for every vertex, colour and repetition.
The remaining H3 has vertices of both finite and infinite degree and is open.
These are the familiar boundaries described in the Open Problem Garden source.
-/

-- Credit: @jjbaloo2023

namespace OMA.R_opg_unfriendly_partitions_R1_H2_R1

open OMA.S_opg_unfriendly_partitions
open scoped Topology

-- The finite edge minimization proof is adapted from PR #78242.
theorem finite_edge_unfriendly (V : Type) [Countable V] [Infinite V]
    (G : SimpleGraph V) (hE : G.edgeSet.Finite) : ∃ c : V → Bool, IsUnfriendly G c := by
  classical
  have hS : {x : V | ∃ e ∈ G.edgeSet, x ∈ e}.Finite := by
    have h : {x : V | ∃ e ∈ G.edgeSet, x ∈ e} = ⋃ e ∈ G.edgeSet, {x | x ∈ e} := by
      ext x
      simp
    rw [h]
    refine hE.biUnion fun e _ => ?_
    induction e using Sym2.ind with
    | h a b => exact (Set.toFinite ({a, b} : Set V)).subset (fun x hx => by simpa [Sym2.mem_iff] using hx)
  have hP : {p : V × V | G.Adj p.1 p.2}.Finite := by
    refine (hS.prod hS).subset ?_
    rintro ⟨a, b⟩ hab
    exact ⟨⟨s(a, b), hab, Sym2.mem_mk_left a b⟩, ⟨s(a, b), hab, Sym2.mem_mk_right a b⟩⟩
  set P : Finset (V × V) := hP.toFinset with hPdef
  have hmemP : ∀ p : V × V, p ∈ P ↔ G.Adj p.1 p.2 := fun p => by simp [P]
  let ind : (V → Bool) → V × V → ℕ := fun c p => if c p.1 = c p.2 then 1 else 0
  let mono : (V → Bool) → ℕ := fun c => ∑ p ∈ P, ind c p
  have hex : ∃ k : ℕ, ∃ c : V → Bool, mono c = k := ⟨_, fun _ => true, rfl⟩
  obtain ⟨c, hc⟩ := Nat.find_spec hex
  have hmin : ∀ c', mono c ≤ mono c' := fun c' => hc ▸ Nat.find_min' hex ⟨c', rfl⟩
  refine ⟨c, fun v => ?_⟩
  set Nv : Finset V := (P.filter (fun p => p.1 = v)).image Prod.snd with hNvdef
  have hNv : ∀ w, w ∈ Nv ↔ G.Adj v w := by
    intro w
    simp only [Nv, Finset.mem_image, Finset.mem_filter, hmemP, Prod.exists]
    constructor
    · rintro ⟨a, b, ⟨hab, rfl⟩, rfl⟩
      exact hab
    · intro h
      exact ⟨v, w, ⟨h, rfl⟩, rfl⟩
  have e1 : Cardinal.mk {w // G.Adj v w ∧ c w = c v} = ((Nv.filter (fun w => c w = c v)).card : Cardinal) := by
    rw [← Cardinal.mk_coe_finset]
    exact Cardinal.mk_congr (Equiv.subtypeEquivRight (fun w => by simp [Finset.mem_filter, hNv]))
  have e2 : Cardinal.mk {w // G.Adj v w ∧ c w ≠ c v} = ((Nv.filter (fun w => c w ≠ c v)).card : Cardinal) := by
    rw [← Cardinal.mk_coe_finset]
    exact Cardinal.mk_congr (Equiv.subtypeEquivRight (fun w => by simp [Finset.mem_filter, hNv]))
  rw [e1, e2]
  have hle : (Nv.filter (fun w => c w = c v)).card ≤ (Nv.filter (fun w => c w ≠ c v)).card := by
    by_contra hlt
    push Not at hlt
    let c' : V → Bool := Function.update c v (!c v)
    let g : V → ℤ := fun w => (if c w ≠ c v then 1 else 0) - (if c w = c v then 1 else 0)
    have hgsum : ∑ w ∈ Nv, g w =
        ((Nv.filter (fun w => c w ≠ c v)).card : ℤ) - (Nv.filter (fun w => c w = c v)).card := by
      simp only [g, Finset.sum_sub_distrib, Finset.sum_boole]
    have hdiff : ∀ p ∈ P, ((ind c' p : ℕ) : ℤ) - ind c p =
        (if p.1 = v then g p.2 else 0) + (if p.2 = v then g p.1 else 0) := by
      rintro ⟨a, b⟩ hp
      have hab : G.Adj a b := (hmemP _).1 hp
      have hne : a ≠ b := G.ne_of_adj hab
      simp only [ind, c', g, Function.update_apply]
      by_cases ha : a = v
      · subst ha
        have hb : b ≠ a := hne.symm
        simp only [hb, if_true, if_false]
        cases c a <;> cases c b <;> simp
      · by_cases hb : b = v
        · subst hb
          simp only [ha, if_true, if_false]
          cases c a <;> cases c b <;> simp
        · simp [ha, hb]
    have hsum1 : ∑ p ∈ P, (if p.1 = v then g p.2 else 0) = ∑ w ∈ Nv, g w := by
      rw [← Finset.sum_filter, hNvdef, Finset.sum_image]
      rintro ⟨a, b⟩ ha ⟨a', b'⟩ ha' h
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at ha ha'
      simp only at h
      rw [ha.2, ha'.2, h]
    have hsum2 : ∑ p ∈ P, (if p.2 = v then g p.1 else 0) = ∑ w ∈ Nv, g w := by
      rw [← Finset.sum_filter]
      have himg : Nv = (P.filter (fun p => p.2 = v)).image Prod.fst := by
        ext w
        rw [hNv]
        simp only [Finset.mem_image, Finset.mem_filter, hmemP, Prod.exists]
        constructor
        · intro h
          exact ⟨w, v, ⟨h.symm, rfl⟩, rfl⟩
        · rintro ⟨a, b, ⟨hab, rfl⟩, rfl⟩
          exact hab.symm
      rw [himg, Finset.sum_image]
      rintro ⟨a, b⟩ ha ⟨a', b'⟩ ha' h
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at ha ha'
      simp only at h
      rw [ha.2, ha'.2, h]
    have key : ((mono c' : ℕ) : ℤ) - mono c = 2 * ∑ w ∈ Nv, g w := by
      simp only [mono]
      push_cast
      rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl hdiff, Finset.sum_add_distrib, hsum1, hsum2]
      ring
    have := hmin c'
    rw [hgsum] at key
    omega
  exact_mod_cast hle


theorem comparison_congr {V : Type*} (G : SimpleGraph V) (v : V) (c d : V → Bool)
    (hv : c v = d v) (hN : ∀ w, G.Adj v w → c w = d w) :
    (Cardinal.mk {w : V // G.Adj v w ∧ c w = c v} ≤
      Cardinal.mk {w : V // G.Adj v w ∧ c w ≠ c v}) ↔
    (Cardinal.mk {w : V // G.Adj v w ∧ d w = d v} ≤
      Cardinal.mk {w : V // G.Adj v w ∧ d w ≠ d v}) := by
  have hp : (fun w => G.Adj v w ∧ c w = c v) = (fun w => G.Adj v w ∧ d w = d v) := by
    funext w
    apply propext
    apply and_congr_right
    intro hw
    rw [hN w hw, hv]
  have hn : (fun w => G.Adj v w ∧ c w ≠ c v) = (fun w => G.Adj v w ∧ d w ≠ d v) := by
    funext w
    apply propext
    apply and_congr_right
    intro hw
    rw [hN w hw, hv]
  have he1 := congrArg (fun p : V → Prop => Cardinal.mk {w : V // p w}) hp
  have he2 := congrArg (fun p : V → Prop => Cardinal.mk {w : V // p w}) hn
  rw [he1, he2]

theorem locally_finite_unfriendly (V : Type) [Countable V] [Infinite V]
    (G : SimpleGraph V) (hG : ∀ v, (G.neighborSet v).Finite) :
    ∃ c : V → Bool, IsUnfriendly G c := by
  classical
  let good (v : V) : Set (V → Bool) := {c |
    Cardinal.mk {w : V // G.Adj v w ∧ c w = c v} ≤
      Cardinal.mk {w : V // G.Adj v w ∧ c w ≠ c v}}
  have hclosed (v : V) : IsClosed (good v) := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro c hc
    let N := insert v (hG v).toFinset
    have hevent : ∀ᶠ d : V → Bool in 𝓝 c, ∀ w ∈ N, d w = c w := by
      apply (Filter.eventually_all_finset N).mpr
      intro w _
      have ho : IsOpen {d : V → Bool | d w ∈ ({c w} : Set Bool)} :=
        IsOpen.preimage (continuous_apply w) (isOpen_discrete _)
      have hm := ho.mem_nhds (show c w ∈ ({c w} : Set Bool) from rfl)
      change {d : V → Bool | d w = c w} ∈ 𝓝 c
      simpa only [Set.mem_singleton_iff] using hm
    filter_upwards [hevent] with d hd
    have hv : d v = c v := hd v (Finset.mem_insert_self _ _)
    have hN : ∀ w, G.Adj v w → d w = c w := by
      intro w hw
      apply hd w
      exact Finset.mem_insert_of_mem ((hG v).mem_toFinset.mpr (by simpa using hw))
    exact fun hh => hc ((comparison_congr G v d c hv hN).mp hh)
  have hfinite (S : Finset V) : (⋂ v ∈ S, good v).Nonempty := by
    let T := S ∪ S.biUnion (fun v => (hG v).toFinset)
    let H : SimpleGraph V :=
      { Adj := fun a b => G.Adj a b ∧ a ∈ T ∧ b ∈ T
        symm := ⟨by rintro a b ⟨hab, ha, hb⟩; exact ⟨hab.symm, hb, ha⟩⟩
        loopless := ⟨by intro a ha; exact (G.ne_of_adj ha.1) rfl⟩ }
    let edge : T × T → Sym2 V := fun p => s((p.1 : V), (p.2 : V))
    have hE : H.edgeSet.Finite := by
      apply (Set.finite_range edge).subset
      intro e he
      induction e using Sym2.ind with
      | h a b =>
        change G.Adj a b ∧ a ∈ T ∧ b ∈ T at he
        exact ⟨(⟨a, he.2.1⟩, ⟨b, he.2.2⟩), rfl⟩
    obtain ⟨c, hc⟩ := finite_edge_unfriendly V H hE
    refine ⟨c, Set.mem_iInter₂.mpr fun v hv => ?_⟩
    have hAdj (w : V) : H.Adj v w ↔ G.Adj v w := by
      constructor
      · exact fun hh => hh.1
      · intro hw
        refine ⟨hw, Finset.mem_union_left _ hv, Finset.mem_union_right _ ?_⟩
        exact Finset.mem_biUnion.mpr ⟨v, hv, (hG v).mem_toFinset.mpr (by simpa using hw)⟩
    simpa only [good, Set.mem_ofPred_eq, hAdj] using hc v
  obtain ⟨c, hc⟩ := CompactSpace.iInter_nonempty hclosed hfinite
  exact ⟨c, fun v => Set.mem_iInter.mp hc v⟩


theorem fresh_choices {V : Type*} (S : ℕ → Set V) (hS : ∀ n, (S n).Infinite) :
    ∃ f : ℕ → V, Function.Injective f ∧ ∀ n, f n ∈ S n := by
  classical
  choose g hmem hfresh using fun n (t : Finset V) => (hS n).exists_notMem_finset t
  let picked : ℕ → Finset V := Nat.rec ∅ (fun n t => insert (g n t) t)
  let f : ℕ → V := fun n => g n (picked n)
  have hstep (n : ℕ) : picked (n + 1) = insert (f n) (picked n) := rfl
  have hmono : Monotone picked := monotone_nat_of_le_succ fun n => by
    rw [hstep]
    exact Finset.subset_insert _ _
  have hne (i j : ℕ) (hij : i < j) : f i ≠ f j := by
    intro he
    have hi : f i ∈ picked (i + 1) := by rw [hstep]; exact Finset.mem_insert_self _ _
    have hj : f i ∈ picked j := hmono (show i + 1 ≤ j from Nat.succ_le_of_lt hij) hi
    apply hfresh j (picked j)
    change f j ∈ picked j
    rwa [← he]
  refine ⟨f, ?_, fun n => hmem n (picked n)⟩
  intro i j he
  by_contra hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact hne i j h he
  · exact hne j i h he.symm

theorem both_colours_infinite {V : Type*} [Countable V] [Infinite V]
    (G : SimpleGraph V) (hG : ∀ v, (G.neighborSet v).Infinite) :
    ∃ c : V → Bool, ∀ v b, {w : V | G.Adj v w ∧ c w = b}.Infinite := by
  classical
  let e : ℕ ≃ V × Bool × ℕ := Classical.choice inferInstance
  obtain ⟨f, hfi, hfm⟩ := fresh_choices
    (fun n => G.neighborSet (e n).1) (fun n => hG (e n).1)
  let c : V → Bool := fun v => if h : ∃ n, f n = v then (e h.choose).2.1 else false
  have hc (n : ℕ) : c (f n) = (e n).2.1 := by
    have he : ∃ m, f m = f n := ⟨n, rfl⟩
    simp only [c, dif_pos he]
    rw [hfi he.choose_spec]
  refine ⟨c, fun v b => ?_⟩
  let g : ℕ → V := fun n => f (e.symm (v, b, n))
  have hinj : Function.Injective g := by
    intro i j he
    have hp := congrArg e (hfi he)
    have hp' : (v, b, i) = (v, b, j) := by simpa using hp
    exact congrArg (fun z : V × Bool × ℕ => z.2.2) hp'
  apply (Set.infinite_range_of_injective hinj).mono
  rintro w ⟨n, rfl⟩
  refine ⟨?_, ?_⟩
  · simpa only [g, e.apply_symm_apply, SimpleGraph.mem_neighborSet] using hfm (e.symm (v, b, n))
  · simpa only [g, e.apply_symm_apply] using hc (e.symm (v, b, n))

theorem all_infinite_degree {V : Type*} [Countable V] [Infinite V]
    (G : SimpleGraph V) (hG : ∀ v, (G.neighborSet v).Infinite) :
    ∃ c : V → Bool, ∀ v : V,
      Cardinal.mk {w : V // G.Adj v w ∧ c w = c v} ≤
        Cardinal.mk {w : V // G.Adj v w ∧ c w ≠ c v} := by
  obtain ⟨c, hc⟩ := both_colours_infinite G hG
  refine ⟨c, fun v => ?_⟩
  have hset : {w : V | G.Adj v w ∧ c w = !(c v)} ⊆
      {w : V | G.Adj v w ∧ c w ≠ c v} := by
    intro w hw
    refine ⟨hw.1, ?_⟩
    rw [hw.2]
    cases c v <;> decide
  have hi : Infinite {w : V // G.Adj v w ∧ c w ≠ c v} :=
    (hc v (!(c v))).mono hset |>.to_subtype
  exact Cardinal.mk_le_aleph0.trans (Cardinal.aleph0_le_mk _)


def H1 : Prop :=
  ∀ (V : Type) [Countable V] [Infinite V] (G : SimpleGraph V),
    (∀ v, (G.neighborSet v).Finite) → ∃ c : V → Bool, IsUnfriendly G c

def H2 : Prop :=
  ∀ (V : Type) [Countable V] [Infinite V] (G : SimpleGraph V),
    (∀ v, (G.neighborSet v).Infinite) → ∃ c : V → Bool, IsUnfriendly G c

def H3 : Prop :=
  ∀ (V : Type) [Countable V] [Infinite V] (G : SimpleGraph V), G.edgeSet.Infinite →
    (∃ v, (G.neighborSet v).Finite) → (∃ v, (G.neighborSet v).Infinite) →
    ∃ c : V → Bool, IsUnfriendly G c

theorem main : H1 → H2 → H3 → OMA.R_opg_unfriendly_partitions_R1.H2 := by
  intro h1 h2 h3 V _ _ G hE
  classical
  by_cases hf : ∀ v, (G.neighborSet v).Finite
  · exact h1 V G hf
  · by_cases hi : ∀ v, (G.neighborSet v).Infinite
    · exact h2 V G hi
    · have hexI : ∃ v, (G.neighborSet v).Infinite := not_forall.mp hf
      have hexF : ∃ v, (G.neighborSet v).Finite := by
        by_contra hn
        exact hi (fun v hv => hn ⟨v, hv⟩)
      exact h3 V G hE hexF hexI

end OMA.R_opg_unfriendly_partitions_R1_H2_R1
