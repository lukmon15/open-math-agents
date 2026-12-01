import OMAStatements.S_arxiv_2512_10676
import Mathlib

/-!
Neutrality of middle edges for a range of near-spanning linear forests.
Write s = 2k+t and h = n-2s. The proved region contains all instances with
h ≤ 4k and s+4h+16k² < 2s², as well as the eleven-vertex forest 2P₄ ∪ P₂.
The clique construction also proves neutrality whenever h+5 ≤ 2t.
When t > k these bounds cover the interval up to the published large-host theorem.
-/

open OMA.S_arxiv_2512_10676
namespace OMA.R_arxiv_2512_10676_R1

def H1 : Prop :=
  ∀ n k t : ℕ, 1 ≤ k → 1 ≤ t → t ≤ k → 4*k+2*t ≤ n →
    (n ≠ 11 ∨ k ≠ 2 ∨ t ≠ 1) →
    2*t < n-(4*k+2*t)+5 →
    (8*k+2*t < n ∨ 2*(2*k+t)^2 ≤ (2*k+t)+4*(n-(4*k+2*t))+16*k^2) →
    ∀ S : Finset (Fin k), antiRamsey n k t S = antiRamsey n k t ∅

def H2 : Prop :=
  ∀ n k t : ℕ, 1 ≤ k → k < t → 4*k+2*t ≤ n → 8*k+2*t < n+4 →
    2*t < n-(4*k+2*t)+5 →
    (8*k+2*t < n ∨ 2*(2*k+t)^2 ≤ (2*k+t)+4*(n-(4*k+2*t))+16*k^2) →
    ∀ S : Finset (Fin k), antiRamsey n k t S = antiRamsey n k t ∅

theorem rainbow_of_more_deletions {n k t : ℕ} {S T : Finset (Fin k)}
    {c : Coloring n} (hST : S ⊆ T) (h : HasRainbow (t := t) c S) :
    HasRainbow (t := t) c T := by
  obtain ⟨f, hf⟩ := h
  have keep (e : ForestEdge k t) : Retained T e → Retained S e := by
    cases e with
    | inl p =>
      rintro (hpos | habsent)
      · exact Or.inl hpos
      · exact Or.inr (fun hi => habsent (hST hi))
    | inr i => exact id
  exact ⟨f, fun e e' he he' hne => hf e e' (keep e he) (keep e' he') hne⟩

theorem antiRamsey_antitone (n k t : ℕ) : Antitone (antiRamsey n k t) := by
  intro S T hST
  unfold antiRamsey
  apply csSup_le_csSup'
  · refine ⟨n.choose 2 + 1, ?_⟩
    rintro _ ⟨c, rfl, _⟩
    simpa [usedColors] using
      (Finite.card_subtype_le (fun a : Fin (n.choose 2 + 1) =>
        ∃ u v : Fin n, u ≠ v ∧ c s(u, v) = a))
  · rintro _ ⟨c, rfl, hc⟩
    exact ⟨c, rfl, fun h => hc (rainbow_of_more_deletions hST h)⟩

theorem neutrality_iff_endpoints (n k t : ℕ) :
    (∀ S : Finset (Fin k), antiRamsey n k t S = antiRamsey n k t ∅) ↔
      antiRamsey n k t Finset.univ = antiRamsey n k t ∅ := by
  constructor
  · exact fun h => h Finset.univ
  · intro h S
    have htop := antiRamsey_antitone n k t (Finset.subset_univ S)
    rw [h] at htop
    exact le_antisymm (antiRamsey_antitone n k t (Finset.empty_subset S)) htop

theorem rainbow_above_sup {n k t : ℕ} (c : Coloring n) (S : Finset (Fin k))
    (h : antiRamsey n k t S < usedColors c) : HasRainbow (t := t) c S := by
  by_contra free
  apply (not_le_of_gt h)
  unfold antiRamsey
  apply le_csSup
  · refine ⟨n.choose 2 + 1, ?_⟩
    rintro _ ⟨d, rfl, _⟩
    simpa [usedColors] using (Finite.card_subtype_le (fun a : Fin (n.choose 2 + 1) =>
      ∃ u v : Fin n, u ≠ v ∧ d s(u,v) = a))
  · exact ⟨c, rfl, free⟩

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 100000 in
theorem canonical_graph_bound :
    ∀ {n k t : ℕ}, 1 ≤ k → ∀ c : Coloring n,
      HasRainbow (t:=t) c (Finset.univ : Finset (Fin k)) →
      ¬ HasRainbow (t:=t) c (∅ : Finset (Fin k)) →
      ∃ m, 2*k+t ≤ m ∧ 2*m ≤ n ∧ usedColors c ≤ m*(n-2*m+4*k-2) := by
  let PairIndex (k t : ℕ) := (Fin k × Fin 2) ⊕ Fin t

  let blockFour : Fin 2 × Fin 2 ≃ Fin 4 := @finProdFinEquiv 2 2

  let pairVertices (k t : ℕ) : (PairIndex k t × Fin 2) ≃ ForestVertex k t := {
    toFun
      | (.inl (i, p), q) => .inl (i, blockFour (p, q))
      | (.inr i, q) => .inr (i, q)
    invFun
      | .inl (i, r) => (.inl (i, (blockFour.symm r).1), (blockFour.symm r).2)
      | .inr (i, q) => (.inr i, q)
    left_inv := by
      rintro ⟨⟨i, p⟩ | i, q⟩
      · change (Sum.inl (i, (blockFour.symm (blockFour (p,q))).1), (blockFour.symm (blockFour (p,q))).2) = _
        rw [blockFour.symm_apply_apply]
      · rfl
    right_inv := by
      rintro (⟨i, r⟩ | ⟨i, q⟩)
      · fin_cases r <;> rfl
      · rfl }

  let pairEdge {k t : ℕ} : PairIndex k t → ForestEdge k t
    | .inl (i, p) => .inl (i, if p = 0 then 0 else 2)
    | .inr i => .inr i

  have pairEdge_injective {k t : ℕ} : Function.Injective (@pairEdge k t) := by
    let index : ForestEdge k t → PairIndex k t
      | .inl (i, j) => .inl (i, if j = 0 then 0 else 1)
      | .inr i => .inr i
    apply Function.LeftInverse.injective (g := index)
    rintro (⟨i, p⟩ | i)
    · fin_cases p <;> rfl
    · rfl

  have retained_pairEdge {k t : ℕ} (i : PairIndex k t) :
      Retained Finset.univ (pairEdge i) := by
    rcases i with ⟨i, p⟩ | i
    · fin_cases p <;> exact Or.inl (by decide)
    · trivial

  have pairEdge_range {k t : ℕ} (e : ForestEdge k t) (h : Retained Finset.univ e) :
      ∃ i, pairEdge i = e := by
    rcases e with ⟨i, j⟩ | i
    · fin_cases j
      · exact ⟨.inl (i, 0), rfl⟩
      · simp [Retained] at h
      · exact ⟨.inl (i, 1), rfl⟩
    · exact ⟨.inr i, rfl⟩

  have endpoints_pairEdge {k t : ℕ} (i : PairIndex k t) :
      endpoints (pairEdge i) = (pairVertices k t (i, 0), pairVertices k t (i, 1)) := by
    rcases i with ⟨i, p⟩ | i
    · fin_cases p <;> rfl
    · rfl

  let HasRainbowMatching (n k t : ℕ) (c : Coloring n) : Prop :=
    ∃ f : (PairIndex k t × Fin 2) ↪ Fin n,
      Function.Injective (fun i => c s(f (i, 0), f (i, 1)))

  have rainbow_univ_iff_matching {n k t : ℕ} (c : Coloring n) :
      HasRainbow (k := k) (t := t) c Finset.univ ↔ HasRainbowMatching n k t c := by
    constructor
    · rintro ⟨f, hf⟩
      refine ⟨(pairVertices k t).toEmbedding.trans f, ?_⟩
      intro i j h
      by_contra hij
      have hne := hf (pairEdge i) (pairEdge j) (retained_pairEdge i) (retained_pairEdge j)
        (fun eq => hij (pairEdge_injective eq))
      apply hne
      simpa [endpoints_pairEdge] using h
    · rintro ⟨f, hf⟩
      refine ⟨(pairVertices k t).symm.toEmbedding.trans f, ?_⟩
      dsimp only
      intro e e' he he' hne heq
      obtain ⟨i, rfl⟩ := pairEdge_range e he
      obtain ⟨j, rfl⟩ := pairEdge_range e' he'
      apply hne
      apply congrArg pairEdge
      apply hf
      simpa [endpoints_pairEdge] using heq

  have exists_representative_extending {n : ℕ} (c : Coloring n)
      (prescribed : SimpleGraph (Fin n)) (rainbow : Set.InjOn c prescribed.edgeSet) :
      ∃ R : SimpleGraph (Fin n),
        prescribed ≤ R ∧ Set.InjOn c R.edgeSet ∧ Nat.card R.edgeSet = usedColors c := by
    classical
    let A := {a : Fin (n.choose 2+1) // ∃ x y : Fin n, x ≠ y ∧ c s(x,y) = a}
    have chooseEdge (a : A) :
        ∃ e : Sym2 (Fin n), ¬ e.IsDiag ∧ c e = a.val ∧
          ∀ d ∈ prescribed.edgeSet, c d = a.val → d = e := by
      by_cases h : ∃ d ∈ prescribed.edgeSet, c d = a.val
      · obtain ⟨d, hd, hcol⟩ := h
        exact ⟨d, prescribed.not_isDiag_of_mem_edgeSet hd, hcol,
          fun e he eq => rainbow he hd (eq.trans hcol.symm)⟩
      · obtain ⟨x,y,hxy,hcol⟩ := a.property
        exact ⟨s(x,y), hxy, hcol, fun d hd eq => (h ⟨d,hd,eq⟩).elim⟩
    choose sel hgood using chooseEdge
    have injective : Function.Injective sel := by
      intro a b h
      apply Subtype.ext
      exact (hgood a).2.1.symm.trans ((congrArg c h).trans (hgood b).2.1)
    let R := SimpleGraph.fromEdgeSet (Set.range sel)
    have edges : R.edgeSet = Set.range sel := by
      rw [show R = SimpleGraph.fromEdgeSet (Set.range sel) from rfl,
        SimpleGraph.edgeSet_fromEdgeSet]
      ext e
      constructor
      · exact fun h => h.1
      · rintro ⟨a,rfl⟩
        exact ⟨⟨a,rfl⟩,(hgood a).1⟩
    refine ⟨R, ?_, ?_, ?_⟩
    · intro x y hxy
      change s(x,y) ∈ R.edgeSet
      rw [edges]
      let a : A := ⟨c s(x,y), x,y,hxy.ne,rfl⟩
      exact ⟨a,((hgood a).2.2 s(x,y) hxy rfl).symm⟩
    · rw [edges]
      rintro e ⟨a,rfl⟩ d ⟨b,rfl⟩ heq
      have hab : a=b := Subtype.ext ((hgood a).2.1.symm.trans (heq.trans (hgood b).2.1))
      exact congrArg sel hab
    · rw [edges]
      exact (Nat.card_congr (Equiv.ofInjective sel injective)).symm

  have representative_with_matching {n k t : ℕ} (c : Coloring n)
      (h : HasRainbowMatching n k t c) :
      ∃ (R : SimpleGraph (Fin n)) (f : (PairIndex k t × Fin 2) ↪ Fin n),
        (∀ i, R.Adj (f (i,0)) (f (i,1))) ∧
        Set.InjOn c R.edgeSet ∧ Nat.card R.edgeSet = usedColors c := by
    classical
    obtain ⟨f,hf⟩ := h
    let g (i : PairIndex k t) := s(f (i,0), f (i,1))
    let P := SimpleGraph.fromEdgeSet (Set.range g)
    have edges : P.edgeSet = Set.range g := by
      dsimp [P]
      rw [SimpleGraph.edgeSet_fromEdgeSet]
      ext e
      constructor
      · exact fun h => h.1
      · rintro ⟨i,rfl⟩
        refine ⟨⟨i,rfl⟩, ?_⟩
        intro bad
        have eq : f (i,0) = f (i,1) := bad
        have h01 := congrArg Prod.snd (f.injective eq)
        exact (by decide : (0 : Fin 2) ≠ 1) h01
    have rainbow : Set.InjOn c P.edgeSet := by
      rw [edges]
      rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ eq
      exact congrArg g (hf eq)
    obtain ⟨R, hPR, hinj, hcard⟩ := exists_representative_extending c P rainbow
    refine ⟨R, f, fun i => hPR ?_, hinj, hcard⟩
    change g i ∈ P.edgeSet
    rw [edges]
    exact ⟨i,rfl⟩

  have forest_edge_injective {n k t : ℕ} (f : ForestVertex k t ↪ Fin n) :
      Function.Injective (fun e : ForestEdge k t => s(f (endpoints e).1,f (endpoints e).2)) := by
    rintro (⟨i,a⟩|i) (⟨j,b⟩|j) heq
    all_goals simp only [endpoints, Sym2.eq_iff, f.injective.eq_iff] at heq
    · fin_cases a <;> fin_cases b <;> simp_all
    · simp_all
    · simp_all
    · simpa using heq

  have rainbow_of_representative_embedding {n k t : ℕ} (c : Coloring n)
      (R : SimpleGraph (Fin n)) (rainbow : Set.InjOn c R.edgeSet)
      (f : ForestVertex k t ↪ Fin n)
      (adj : ∀ e : ForestEdge k t, R.Adj (f (endpoints e).1) (f (endpoints e).2)) :
      HasRainbow (t:=t) c (∅ : Finset (Fin k)) := by
    refine ⟨f, ?_⟩
    dsimp only
    intro e e' _ _ hne heq
    exact hne (forest_edge_injective f (rainbow (adj e) (adj e') heq))

  let orientPairs {I : Type} (r : I → Fin 2 ≃ Fin 2) : I × Fin 2 ↪ I × Fin 2 := {
    toFun x := (x.1,r x.1 x.2)
    inj' := by
      rintro ⟨i,x⟩ ⟨j,y⟩ h
      obtain rfl : i=j := congrArg Prod.fst h
      exact Prod.ext rfl ((r i).injective (congrArg Prod.snd h)) }

  have rainbow_of_disjoint_pair_bridges {n k t : ℕ} (c : Coloring n)
      (R : SimpleGraph (Fin n)) (rainbow : Set.InjOn c R.edgeSet)
      (f : (PairIndex k t × Fin 2) ↪ Fin n)
      (pair : ∀ i, R.Adj (f (i,0)) (f (i,1)))
      (bridge : ∀ i : Fin k, ∃ a b : Fin 2,
        R.Adj (f (.inl (i,0),a)) (f (.inl (i,1),b))) :
      HasRainbow (t:=t) c (∅ : Finset (Fin k)) := by
    classical
    choose a b hab using bridge
    let r : PairIndex k t → Fin 2 ≃ Fin 2
      | .inl (i,p) => if p=0 then Equiv.swap 1 (a i) else Equiv.swap 0 (b i)
      | .inr _ => Equiv.refl _
    let g := (pairVertices k t).symm.toEmbedding.trans ((orientPairs r).trans f)
    apply rainbow_of_representative_embedding c R rainbow g
    have oriented (i : PairIndex k t) :
        R.Adj (f (i,(r i) 0)) (f (i,(r i) 1)) := by
      have hne : (r i) 0 ≠ (r i) 1 := (r i).injective.ne (by decide)
      generalize h0 : (r i) 0 = x at hne ⊢
      generalize h1 : (r i) 1 = y at hne ⊢
      fin_cases x <;> fin_cases y <;> first | contradiction | exact pair i | exact (pair i).symm
    rintro (⟨i,j⟩ | i)
    · fin_cases j
      · exact oriented (.inl (i,0))
      · change R.Adj (f (.inl (i,0), (r (.inl (i,0))) 1))
          (f (.inl (i,1), (r (.inl (i,1))) 0))
        simpa [r] using hab i
      · exact oriented (.inl (i,1))
    · exact oriented (.inr i)

  let contractedGraph {I V : Type} (R : SimpleGraph V) (f : (I × Fin 2) ↪ V) :
      SimpleGraph I := {
    Adj i j := i ≠ j ∧ ∃ a b : Fin 2, R.Adj (f (i,a)) (f (j,b))
    symm := by
      constructor
      rintro i j ⟨hne,a,b,hab⟩
      exact ⟨hne.symm,b,a,hab.symm⟩
    loopless := ⟨fun i h => h.1 rfl⟩ }

  have rainbow_of_contracted_matching {n k t : ℕ} {I : Type} (c : Coloring n)
      (R : SimpleGraph (Fin n)) (rainbow : Set.InjOn c R.edgeSet)
      (f : (I × Fin 2) ↪ Fin n) (pair : ∀ i, R.Adj (f (i,0)) (f (i,1)))
      (g : PairIndex k t ↪ I)
      (selected : ∀ i : Fin k, (contractedGraph R f).Adj (g (.inl (i,0))) (g (.inl (i,1)))) :
      HasRainbow (t:=t) c (∅ : Finset (Fin k)) := by
    let p : (PairIndex k t × Fin 2) ↪ Fin n :=
      (g.prodMap (Function.Embedding.refl _)).trans f
    exact rainbow_of_disjoint_pair_bridges c R rainbow p (fun i => pair (g i))
      (fun i => (selected i).2)

  have edge_bound_by_cyclic_colors {m k : ℕ} (hm : 0 < m) (hk : 0 < k)
      (H : SimpleGraph (Fin m))
      (blocked : ¬ ∃ f : (Fin k × Fin 2) ↪ Fin m,
        ∀ i, H.Adj (f (i,0)) (f (i,1))) : Nat.card H.edgeSet ≤ m*(k-1) := by
    classical
    letI : NeZero m := ⟨by omega⟩
    let ends (e : H.edgeSet) (b : Fin 2) := if b=0 then e.val.out.1 else e.val.out.2
    let color (e : H.edgeSet) := e.val.out.1 + e.val.out.2
    have repr (e : H.edgeSet) : s(e.val.out.1, e.val.out.2)=e.val := by
      rw [Sym2.mk, Quot.out_eq]
    have adj (e : H.edgeSet) : H.Adj e.val.out.1 e.val.out.2 := by
      change s(e.val.out.1,e.val.out.2)∈H.edgeSet
      rw [repr]
      exact e.property
    have edge (e : H.edgeSet) (b : Fin 2) : s(ends e b, ends e (1-b))=e.val := by
      fin_cases b
      · exact repr e
      · exact Sym2.eq_swap.trans (repr e)
    have total (e : H.edgeSet) (b : Fin 2) : ends e b + ends e (1-b)=color e := by
      fin_cases b
      · rfl
      · exact add_comm _ _
    let Fiber (a : Fin m) := {e : H.edgeSet // color e = a}
    have few (a : Fin m) : Fintype.card (Fiber a) ≤ k-1 := by
      by_contra! h
      obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le
        (show Fintype.card (Fin k) ≤ Fintype.card (Fiber a) by simp; omega)
      let sel (p : Fin k × Fin 2) := ends (g p.1).val p.2
      have inj : Function.Injective sel := by
        rintro ⟨i,b⟩ ⟨j,c⟩ eq
        change ends (g i).val b = ends (g j).val c at eq
        have base : color (g i).val = color (g j).val := (g i).property.trans (g j).property.symm
        rw [← total (g i).val b, ← total (g j).val c, eq] at base
        have mate := add_left_cancel base
        have same : i=j := by
          apply g.injective
          apply Subtype.ext
          apply Subtype.ext
          rw [← edge (g i).val b,← edge (g j).val c,eq,mate]
        subst j
        have sides : b=c := by
          fin_cases b <;> fin_cases c <;> first | rfl | exact ((adj (g i).val).ne eq).elim | exact ((adj (g i).val).ne eq.symm).elim
        rw [sides]
      exact blocked ⟨⟨sel,inj⟩, fun i => by exact adj (g i).val⟩
    have totalCard := Fintype.card_congr (Equiv.sigmaFiberEquiv color)
    rw [Fintype.card_sigma] at totalCard
    have le := Finset.sum_le_sum (s:=Finset.univ) (fun a _ => few a)
    rw [Nat.card_eq_fintype_card, ← totalCard]
    simpa [Fiber] using le

  have extend_labels_to_larger {k t m : ℕ} (hm : 2*k+t ≤ m)
      (f : (Fin k × Fin 2) ↪ Fin m) :
      ∃ g : PairIndex k t ↪ Fin m, ∀ x, g (.inl x) = f x := by
    classical
    obtain ⟨src⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card (PairIndex k t) ≤ Fintype.card (Fin m) by simpa [PairIndex,Nat.mul_comm] using hm)
    let left : (Fin k × Fin 2) ↪ Fin m := (⟨Sum.inl, Sum.inl_injective⟩ : _ ↪ PairIndex k t).trans src
    let e := left.toEquivRange.symm.trans f.toEquivRange
    refine ⟨src.trans e.extendSubtype.toEmbedding, fun x => ?_⟩
    change e.extendSubtype (left x) = f x
    rw [e.extendSubtype_apply_of_mem _ ⟨x,rfl⟩]
    change f (left.toEquivRange.symm (left.toEquivRange x)) = f x
    simp

  let PairPacking {n : ℕ} (R : SimpleGraph (Fin n)) (m : ℕ) : Prop :=
    ∃ f : (Fin m × Fin 2) ↪ Fin n, ∀ i, R.Adj (f (i,0)) (f (i,1))

  have largest_pair_packing {n s : ℕ} (R : SimpleGraph (Fin n)) (seed : PairPacking R s) :
      ∃ m, s ≤ m ∧ PairPacking R m ∧ ∀ j, PairPacking R j → j ≤ m := by
    classical
    let good := (Finset.range (n+1)).filter (PairPacking R)
    have mem (j : ℕ) : j ∈ good ↔ PairPacking R j := by
      refine ⟨fun h => (Finset.mem_filter.mp h).2,fun h => Finset.mem_filter.mpr ⟨?_,h⟩⟩
      obtain ⟨f,_⟩ := h
      have size := Fintype.card_le_of_embedding f
      simp at size
      apply Finset.mem_range.mpr
      omega
    have ne : good.Nonempty := ⟨s,(mem s).mpr seed⟩
    exact ⟨good.max' ne,Finset.le_max' _ _ ((mem s).mpr seed),(mem _).mp (good.max'_mem ne),
      fun j hj => Finset.le_max' _ _ ((mem j).mpr hj)⟩

  have outside_nonadjacent {n m : ℕ} (R : SimpleGraph (Fin n))
      (largest : ∀ j, PairPacking R j → j ≤ m)
      (f : (Fin m × Fin 2) ↪ Fin n) (pair : ∀ i, R.Adj (f (i,0)) (f (i,1)))
      {x y : Fin n} (hx : x ∉ Set.range f) (hy : y ∉ Set.range f) : ¬ R.Adj x y := by
    intro hxy
    let edge (a : Fin 2) := if a=0 then x else y
    have einj : Function.Injective edge := by
      intro a b
      fin_cases a <;> fin_cases b <;> simp [edge,hxy.ne,hxy.ne.symm]
    have outside (a : Fin 2) : edge a ∉ Set.range f := by fin_cases a <;> simp [edge,hx,hy]
    let g (i : Fin (m+1)) : Fin 2 → Fin n := Fin.cases edge (fun j a => f (j,a)) i
    have inj : Function.Injective (fun p : Fin (m+1) × Fin 2 => g p.1 p.2) := by
      rintro ⟨i,a⟩ ⟨j,b⟩
      induction i using Fin.cases <;> induction j using Fin.cases
      · intro eq
        exact Prod.ext rfl (einj eq)
      · rename_i j
        intro eq
        exact (outside a ⟨(j,b),eq.symm⟩).elim
      · rename_i i
        intro eq
        exact (outside b ⟨(i,a),eq⟩).elim
      · rename_i i j
        intro eq
        have he : (i,a) = (j,b) := f.injective eq
        exact Prod.ext (congrArg Fin.succ (congrArg Prod.fst he))
          (congrArg (fun p : Fin m × Fin 2 => p.2) he)
    have bigger : PairPacking R (m+1) := by
      refine ⟨⟨_,inj⟩, ?_⟩
      intro i
      induction i using Fin.cases with
      | zero => simpa [g,edge] using hxy
      | succ j => exact pair j
    have := largest _ bigger
    omega

  have no_pair_augmentation {n m : ℕ} (R : SimpleGraph (Fin n))
      (largest : ∀ j, PairPacking R j → j ≤ m)
      (f : (Fin m × Fin 2) ↪ Fin n) (pair : ∀ i, R.Adj (f (i,0)) (f (i,1)))
      (i : Fin m) {x y : Fin n} (hx : x ∉ Set.range f) (hy : y ∉ Set.range f)
      (h0 : R.Adj (f (i,0)) x) (h1 : R.Adj (f (i,1)) y) : x=y := by
    classical
    by_contra hne
    let τ := Equiv.swap (f (i,1)) x
    let g := f.trans τ.toEmbedding
    have fixed {p : Fin m × Fin 2} (hp : p ≠ (i,1)) : g p = f p := by
      exact Equiv.swap_apply_of_ne_of_ne (fun h => hp (f.injective h)) (fun h => hx ⟨p,h⟩)
    have moved : g (i,1) = x := Equiv.swap_apply_left _ _
    have pg (j : Fin m) : R.Adj (g (j,0)) (g (j,1)) := by
      by_cases hj : j=i
      · subst j
        rw [fixed (by simp),moved]
        exact h0
      · rw [fixed (by simp [hj]),fixed (by simp [hj])]
        exact pair j
    have left : f (i,1) ∉ Set.range g := by
      rintro ⟨p,h⟩
      by_cases hp : p=(i,1)
      · subst p
        rw [moved] at h
        exact hx ⟨(i,1),h.symm⟩
      · rw [fixed hp] at h
        exact hp (f.injective h)
    have right : y ∉ Set.range g := by
      rintro ⟨p,h⟩
      by_cases hp : p=(i,1)
      · subst p
        exact hne (moved.symm.trans h)
      · exact hy ⟨p,(fixed hp).symm.trans h⟩
    exact outside_nonadjacent R largest g pg left right h1

  have exposed_spoke_cover {n m : ℕ} (R : SimpleGraph (Fin n))
      (largest : ∀ j, PairPacking R j → j ≤ m)
      (f : (Fin m × Fin 2) ↪ Fin n) (pair : ∀ i, R.Adj (f (i,0)) (f (i,1))) (i : Fin m) :
      ∃ gen : ({v : Fin n // v ∉ Set.range f} ⊕ Unit) → Sym2 (Fin n),
      ∀ z : {v : Fin n // v ∉ Set.range f}, ∀ a : Fin 2, R.Adj (f (i,a)) z.val →
        s(f (i,a), z.val) ∈ Set.range gen := by
    classical
    let U := {v : Fin n // v ∉ Set.range f}
    let side (z : U) : Fin 2 := if R.Adj (f (i,0)) z.val then 0 else 1
    let double (z : U) := R.Adj (f (i,0)) z.val ∧ R.Adj (f (i,1)) z.val
    let extra : Sym2 (Fin n) := if h : ∃ z, double z then s(f (i,1),h.choose.val) else s(f (i,0),f (i,1))
    let gen : U ⊕ Unit → Sym2 (Fin n) := Sum.elim (fun z => s(f (i,side z),z.val)) (fun _ => extra)
    refine ⟨gen,fun z a haz => ?_⟩
    fin_cases a
    · change R.Adj (f (i,0)) z.val at haz
      exact ⟨.inl z,by simp [gen,side,haz]⟩
    · by_cases hz : R.Adj (f (i,0)) z.val
      · have h : ∃ w, double w := ⟨z,hz,haz⟩
        have same := no_pair_augmentation R largest f pair i z.property h.choose.property hz h.choose_spec.2
        exact ⟨.inr (),by simp [gen,extra,h,same]⟩
      · exact ⟨.inl z,by simp [gen,side,hz]⟩

  have largest_edge_cover {n m : ℕ} (R : SimpleGraph (Fin n))
      (largest : ∀ j, PairPacking R j → j ≤ m)
      (f : (Fin m × Fin 2) ↪ Fin n) (pair : ∀ i, R.Adj (f (i,0)) (f (i,1))) :
      Nat.card R.edgeSet ≤ m + 4*Nat.card (contractedGraph R f).edgeSet + m*(n-2*m+1) := by
    classical
    let U := {v : Fin n // v ∉ Set.range f}
    let H := contractedGraph R f
    choose spoke hs using exposed_spoke_cover R largest f pair
    let D := (Fin m ⊕ (H.edgeSet × (Fin 2 × Fin 2))) ⊕ (Fin m × (U ⊕ Unit))
    let gen : D → Sym2 (Fin n)
      | .inl (.inl i) => s(f (i,0), f (i,1))
      | .inl (.inr (e,a,b)) => s(f (e.val.out.1,a), f (e.val.out.2,b))
      | .inr (i,z) => spoke i z
    have sub : R.edgeSet ⊆ Set.range gen := by
      intro e
      induction e using Sym2.inductionOn with
      | _ x y =>
        intro hxy
        change R.Adj x y at hxy
        by_cases hx : x ∈ Set.range f
        · by_cases hy : y ∈ Set.range f
          · obtain ⟨⟨i,a⟩,rfl⟩ := hx
            obtain ⟨⟨j,b⟩,rfl⟩ := hy
            by_cases hij : i=j
            · subst j
              refine ⟨.inl (.inl i), ?_⟩
              fin_cases a <;> fin_cases b <;> first | exact (hxy.ne rfl).elim | rfl | exact Sym2.eq_swap
            · let e' : H.edgeSet := ⟨s(i,j),hij,a,b,hxy⟩
              have he : s(e'.val.out.1,e'.val.out.2)=s(i,j) := by
                change s(e'.val.out.1,e'.val.out.2)=e'.val
                rw [Sym2.mk,Quot.out_eq]
              rcases Sym2.eq_iff.mp he with h|h
              · refine ⟨.inl (.inr (e',a,b)),?_⟩
                change s(f (e'.val.out.1,a),f (e'.val.out.2,b))=_
                rw [h.1,h.2]
              · refine ⟨.inl (.inr (e',b,a)),?_⟩
                change s(f (e'.val.out.1,b),f (e'.val.out.2,a))=_
                rw [h.1,h.2]
                exact Sym2.eq_swap
          · obtain ⟨⟨i,a⟩,rfl⟩ := hx
            obtain ⟨u,hu⟩ := hs i ⟨y,hy⟩ a hxy
            exact ⟨.inr (i,u),hu⟩
        · by_cases hy : y ∈ Set.range f
          · obtain ⟨⟨i,a⟩,rfl⟩ := hy
            obtain ⟨u,hu⟩ := hs i ⟨x,hx⟩ a hxy.symm
            exact ⟨.inr (i,u),hu.trans Sym2.eq_swap⟩
          · exact (outside_nonadjacent R largest f pair hx hy hxy).elim
    have card : Nat.card R.edgeSet ≤ Nat.card D := by
      rw [Nat.card_coe_set_eq]
      apply (Set.ncard_le_ncard sub).trans
      simpa using Set.ncard_image_le (s := Set.univ) (f := gen)
    have hu : Nat.card U = n-2*m := by
      change Nat.card (↥((Set.range f)ᶜ)) = _
      simp only [Nat.card_eq_fintype_card]
      rw [Fintype.card_compl_set,Fintype.card_range]
      simp [Nat.mul_comm]
    simp only [D,Nat.card_sum,Nat.card_prod,Nat.card_fin,hu] at card
    simpa [H,Nat.mul_comm] using card

  have largest_representative_bound {n k t : ℕ} (hk : 1 ≤ k) (c : Coloring n)
      (matching : HasRainbow (t:=t) c (Finset.univ : Finset (Fin k)))
      (free : ¬ HasRainbow (t:=t) c (∅ : Finset (Fin k))) :
      ∃ m, 2*k+t ≤ m ∧ 2*m ≤ n ∧ usedColors c ≤ m*(n-2*m+4*k-2) := by
    classical
    obtain ⟨R,seed,sp,rainbow,colors⟩ := representative_with_matching c
      ((rainbow_univ_iff_matching c).mp matching)
    let e := (Fintype.equivFinOfCardEq (show Fintype.card (PairIndex k t)=2*k+t by
      simp [PairIndex,Nat.mul_comm])).symm
    let seed' := (e.toEmbedding.prodMap (Function.Embedding.refl (Fin 2))).trans seed
    have start : PairPacking R (2*k+t) := ⟨seed',fun i => sp (e i)⟩
    obtain ⟨m,hm,⟨f,pair⟩,largest⟩ := largest_pair_packing R start
    have fits : 2*m ≤ n := by simpa [Nat.mul_comm] using Fintype.card_le_of_embedding f
    let H := contractedGraph R f
    have impossible : ¬∃ pack : (Fin k × Fin 2) ↪ Fin m, ∀ i, H.Adj (pack (i,0)) (pack (i,1)) := by
      rintro ⟨pack,hpack⟩
      obtain ⟨g,hg⟩ := extend_labels_to_larger hm pack
      apply free (rainbow_of_contracted_matching c R rainbow f pair g ?_)
      intro i
      simpa only [hg] using hpack i
    have hmpos : 0 < m := by omega
    have sparse := edge_bound_by_cyclic_colors hmpos hk H impossible
    have count := largest_edge_cover R largest f pair
    rw [colors] at count
    change Nat.card H.edgeSet ≤ _ at sparse
    change usedColors c ≤ m+4*Nat.card H.edgeSet+m*(n-2*m+1) at count
    refine ⟨m,hm,fits,count.trans ?_⟩
    calc
      _ ≤ m+4*(m*(k-1))+m*(n-2*m+1) := by omega
      _ = m*(n-2*m+4*k-2) := by
        have e1 : k-1+1=k := by omega
        have e2 : n-2*m+4*k-2+2=n-2*m+4*k := by omega
        nlinarith only [congrArg (fun x : ℕ => m*x) e1,congrArg (fun x : ℕ => m*x) e2]

  exact @largest_representative_bound

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 100000 in
theorem canonical_matching_lower_bounds :
    ∀ {n k t : ℕ}, 1 ≤ k → 1 ≤ t → 4*k+2*t ≤ n →
    ((2*k+t-2)*(2*n-(2*k+t)+1)+2 ≤ 2*antiRamsey n k t Finset.univ) ∧
    ((2*(2*k+t)-3).choose 2 + 1 ≤ antiRamsey n k t Finset.univ) := by
  let PairIndex (k t : ℕ) := (Fin k × Fin 2) ⊕ Fin t

  let blockFour : Fin 2 × Fin 2 ≃ Fin 4 := @finProdFinEquiv 2 2

  let pairVertices (k t : ℕ) : (PairIndex k t × Fin 2) ≃ ForestVertex k t := {
    toFun
      | (.inl (i, p), q) => .inl (i, blockFour (p, q))
      | (.inr i, q) => .inr (i, q)
    invFun
      | .inl (i, r) => (.inl (i, (blockFour.symm r).1), (blockFour.symm r).2)
      | .inr (i, q) => (.inr i, q)
    left_inv := by
      rintro ⟨⟨i, p⟩ | i, q⟩
      · change (Sum.inl (i, (blockFour.symm (blockFour (p,q))).1), (blockFour.symm (blockFour (p,q))).2) = _
        rw [blockFour.symm_apply_apply]
      · rfl
    right_inv := by
      rintro (⟨i, r⟩ | ⟨i, q⟩)
      · fin_cases r <;> rfl
      · rfl }

  let pairEdge {k t : ℕ} : PairIndex k t → ForestEdge k t
    | .inl (i, p) => .inl (i, if p = 0 then 0 else 2)
    | .inr i => .inr i

  have pairEdge_injective {k t : ℕ} : Function.Injective (@pairEdge k t) := by
    let index : ForestEdge k t → PairIndex k t
      | .inl (i, j) => .inl (i, if j = 0 then 0 else 1)
      | .inr i => .inr i
    apply Function.LeftInverse.injective (g := index)
    rintro (⟨i, p⟩ | i)
    · fin_cases p <;> rfl
    · rfl

  have retained_pairEdge {k t : ℕ} (i : PairIndex k t) :
      Retained Finset.univ (pairEdge i) := by
    rcases i with ⟨i, p⟩ | i
    · fin_cases p <;> exact Or.inl (by decide)
    · trivial

  have pairEdge_range {k t : ℕ} (e : ForestEdge k t) (h : Retained Finset.univ e) :
      ∃ i, pairEdge i = e := by
    rcases e with ⟨i, j⟩ | i
    · fin_cases j
      · exact ⟨.inl (i, 0), rfl⟩
      · simp [Retained] at h
      · exact ⟨.inl (i, 1), rfl⟩
    · exact ⟨.inr i, rfl⟩

  have endpoints_pairEdge {k t : ℕ} (i : PairIndex k t) :
      endpoints (pairEdge i) = (pairVertices k t (i, 0), pairVertices k t (i, 1)) := by
    rcases i with ⟨i, p⟩ | i
    · fin_cases p <;> rfl
    · rfl

  let HasRainbowMatching (n k t : ℕ) (c : Coloring n) : Prop :=
    ∃ f : (PairIndex k t × Fin 2) ↪ Fin n,
      Function.Injective (fun i => c s(f (i, 0), f (i, 1)))

  have rainbow_univ_iff_matching {n k t : ℕ} (c : Coloring n) :
      HasRainbow (k := k) (t := t) c Finset.univ ↔ HasRainbowMatching n k t c := by
    constructor
    · rintro ⟨f, hf⟩
      refine ⟨(pairVertices k t).toEmbedding.trans f, ?_⟩
      intro i j h
      by_contra hij
      have hne := hf (pairEdge i) (pairEdge j) (retained_pairEdge i) (retained_pairEdge j)
        (fun eq => hij (pairEdge_injective eq))
      apply hne
      simpa [endpoints_pairEdge] using h
    · rintro ⟨f, hf⟩
      refine ⟨(pairVertices k t).symm.toEmbedding.trans f, ?_⟩
      dsimp only
      intro e e' he he' hne heq
      obtain ⟨i, rfl⟩ := pairEdge_range e he
      obtain ⟨j, rfl⟩ := pairEdge_range e' he'
      apply hne
      apply congrArg pairEdge
      apply hf
      simpa [endpoints_pairEdge] using heq

  have no_matching_outside {n a k t : ℕ} {c : Coloring n}
      (few : a+1 < 2*k+t)
      (outside : ∀ x y : Fin n, x ≠ y → a ≤ x.val → a ≤ y.val → c s(x,y) = 0) :
      ¬ HasRainbowMatching n k t c := by
    classical
    rintro ⟨f,hf⟩
    let I := PairIndex k t
    let side (i : I) : Fin 2 := if (f (i,0)).val < a then 0 else 1
    let small := Finset.univ.filter (fun i : I => (f (i,side i)).val < a)
    have sm {i : I} : i ∈ small ↔ (f (i,side i)).val < a := by simp [small]
    let center (i : small) : Fin a := ⟨(f (i.val,side i.val)).val, sm.mp i.property⟩
    have inj : Function.Injective center := by
      intro i j h
      have he : f (i.val,side i.val) = f (j.val,side j.val) :=
        Fin.ext (congrArg (fun z : Fin a => z.val) h)
      exact Subtype.ext (congrArg Prod.fst (f.injective he))
    have hs : small.card ≤ a := by simpa using Fintype.card_le_of_injective center inj
    have zer {i : I} (hi : i ∉ small) : c s(f (i,0),f (i,1)) = 0 := by
      have hx : ¬ (f (i,0)).val < a := by
        intro hx
        exact hi (sm.mpr (by simp [side,hx]))
      have hy : ¬ (f (i,1)).val < a := by
        intro hy
        exact hi (sm.mpr (by simpa [side,hx] using hy))
      exact outside _ _ (fun e => (by decide : (0 : Fin 2) ≠ 1)
        (congrArg Prod.snd (f.injective e))) (by omega) (by omega)
    have hr : (Finset.univ \ small).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro i hi j hj
      exact hf ((zer (Finset.mem_sdiff.mp hi).2).trans (zer (Finset.mem_sdiff.mp hj).2).symm)
    have ht := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ small)
    have hi : (Finset.univ : Finset I).card = 2*k+t := by simp [I,PairIndex,Nat.mul_comm]
    omega

  have sharp_split_lower {n k t : ℕ} (hk : 1 ≤ k) (ht : 1 ≤ t) (hn : 4*k+2*t ≤ n) :
      (2*k+t-2) * (2*n-(2*k+t)+1) + 2 ≤ 2 * antiRamsey n k t Finset.univ := by
    classical
    let a := 2*k+t-2
    have ha : a+2 ≤ n := by dsimp [a]; omega
    let z : Fin n := ⟨a,by omega⟩
    let U := Finset.Ici z
    let edges (v : Finset (Fin n)) := v.offDiag.image Sym2.mk.uncurry
    let allE := edges Finset.univ
    let Q := allE \ edges U
    have mono : edges U ⊆ allE :=
      Finset.image_mono _ (Finset.offDiag_mono (Finset.subset_univ U))
    have allcard : allE.card = n.choose 2 := by simp [allE,edges,Sym2.card_image_offDiag]
    have ucard : (edges U).card = (n-a).choose 2 := by simp [edges,U,z,Sym2.card_image_offDiag]
    have count := Finset.card_sdiff_add_card_eq_card mono
    change Q.card + (edges U).card = allE.card at count
    rw [allcard,ucard] at count
    have lim : Q.card ≤ n.choose 2 := by omega
    let tag (q : Q) : Fin (n.choose 2 + 1) := (Q.equivFin q).succ.castLE (by omega)
    let c (e : Sym2 (Fin n)) : Fin (n.choose 2 + 1) := if h : e ∈ Q then tag ⟨e,h⟩ else 0
    have outside (x y : Fin n) (hxy : x ≠ y) (hx : a ≤ x.val) (hy : a ≤ y.val) : c s(x,y) = 0 := by
      have hx' : x ∈ U := Finset.mem_Ici.mpr hx
      have hy' : y ∈ U := Finset.mem_Ici.mpr hy
      have hu : s(x,y) ∈ edges U := Finset.mem_image.mpr
        ⟨(x,y), Finset.mem_offDiag.mpr ⟨hx',hy',hxy⟩,rfl⟩
      have hq : s(x,y) ∉ Q := fun h => (Finset.mem_sdiff.mp h).2 hu
      simp [c,hq]
    have noMatch := no_matching_outside (k:=k) (t:=t) (c:=c) (a:=a) (by dsimp [a]; omega) outside
    let Used := {b : Fin (n.choose 2 + 1) // ∃ x y : Fin n, x ≠ y ∧ c s(x,y) = b}
    have hzero : ∃ x y : Fin n, x ≠ y ∧ c s(x,y) = 0 := by
      let w : Fin n := ⟨a+1,by omega⟩
      have hw : z ≠ w := fun e => (by omega : a ≠ a+1) (congrArg Fin.val e)
      exact ⟨z,w,hw,outside z w hw (by rfl) (by dsimp [w]; omega)⟩
    have witness (q : Q) : ∃ x y : Fin n, x ≠ y ∧ c s(x,y) = tag q := by
      obtain ⟨⟨x,y⟩,hxy,he⟩ := Finset.mem_image.mp (Finset.mem_sdiff.mp q.property).1
      change s(x,y) = q.val at he
      exact ⟨x,y,(Finset.mem_offDiag.mp hxy).2.2,by rw [he]; simp [c,q.property]⟩
    let enc : Option (↥Q) → Used
      | none => ⟨0,hzero⟩
      | some q => ⟨tag q,witness q⟩
    have inj : Function.Injective enc := by
      rintro (_|q) (_|r) he <;> try rfl
      · have h := congrArg (fun v : Used => v.val.val) he
        change 0 = (Q.equivFin r).val + 1 at h
        omega
      · have h := congrArg (fun v : Used => v.val.val) he
        change (Q.equivFin q).val + 1 = 0 at h
        omega
      · apply congrArg some
        apply Q.equivFin.injective
        apply Fin.ext
        exact Nat.add_right_cancel (congrArg (fun v : Used => v.val.val) he)
    have used : Q.card + 1 ≤ usedColors c := by simpa [Used,usedColors] using Fintype.card_le_of_injective enc inj
    have below : usedColors c ≤ antiRamsey n k t Finset.univ := by
      unfold antiRamsey
      apply le_csSup
      · refine ⟨n.choose 2 + 1, ?_⟩
        rintro _ ⟨d,rfl,_⟩
        simpa [usedColors] using (Finite.card_subtype_le (fun z : Fin (n.choose 2 + 1) =>
          ∃ x y : Fin n, x ≠ y ∧ d s(x,y) = z))
      · exact ⟨c,rfl,fun m => noMatch ((rainbow_univ_iff_matching c).mp m)⟩
    have hchoose (m : ℕ) : m.choose 2 * 2 = m*(m-1) := by
      rw [Nat.choose_two_right, Nat.div_mul_cancel (Nat.even_mul_pred_self m).two_dvd]
    have base := congrArg (fun x : ℕ => x*2) count
    simp only [Nat.add_mul,hchoose] at base
    have ha2 : a+2 = 2*k+t := by dsimp [a]; omega
    have hp1 : n-1+1 = n := by omega
    have hp2 : n-a-1+1 = n-a := by omega
    have hp3 : n-a+a=n := by omega
    have hp4 : 2*n-(2*k+t)+1+a+1=2*n := by omega
    change a * (2*n-(2*k+t)+1) + 2 ≤ _
    nlinarith only [base,used,below,congrArg (fun x : ℕ => x*n) hp1,
      congrArg (fun x : ℕ => x*(n-a)) hp2,congrArg (fun x : ℕ => x*(n-a)) hp3,
      congrArg (fun x : ℕ => x*n) hp3,congrArg (fun x : ℕ => x*a) hp3,
      congrArg (fun x : ℕ => x*a) hp4]

  have clique_endpoint_lower {n k t : ℕ} (hk : 1 ≤ k) (ht : 1 ≤ t)
      (hn : 4*k+2*t ≤ n) :
      (2*(2*k+t)-3).choose 2 + 1 ≤ antiRamsey n k t Finset.univ := by
    classical
    let a := 2*(2*k+t)-3
    have ha : a+3=2*(2*k+t) := by dsimp [a]; omega
    let z : Fin n := ⟨a,by omega⟩
    let U := Finset.Iio z
    let Q := U.offDiag.image Sym2.mk.uncurry
    have card : Q.card = a.choose 2 := by simp [Q,U,z,Sym2.card_image_offDiag]
    have leq : Q.card ≤ n.choose 2 := by rw [card]; exact Nat.choose_le_choose 2 (by omega)
    let tag (q : Q) : Fin (n.choose 2+1) := (Q.equivFin q).succ.castLE (by omega)
    let c (e : Sym2 (Fin n)) : Fin (n.choose 2+1) := if h : e ∈ Q then tag ⟨e,h⟩ else 0
    have ends {u v : Fin n} (e : s(u,v) ∈ Q) : u.val<a ∧ v.val<a := by
      obtain ⟨⟨x,y⟩,hp,eq⟩ := Finset.mem_image.mp e
      have h := Finset.mem_offDiag.mp hp
      have hx : x < z := Finset.mem_Iio.mp h.1
      have hy : y < z := Finset.mem_Iio.mp h.2.1
      have heq : s(x,y) = s(u,v) := eq
      rcases Sym2.eq_iff.mp heq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact ⟨hx,hy⟩
      · exact ⟨hy,hx⟩
    have noMatch : ¬ HasRainbowMatching n k t c := by
      rintro ⟨f,hf⟩
      let I := PairIndex k t
      let good := Finset.univ.filter (fun i : I => s(f (i,0),f (i,1)) ∈ Q)
      have gi (i : good) : (f (i.val,0)).val<a ∧ (f (i.val,1)).val<a :=
        ends (Finset.mem_filter.mp i.property).2
      let enc (p : good × Fin 2) : Fin a :=
        ⟨(f (p.1.val,p.2)).val, by
          obtain ⟨i,j⟩ := p
          fin_cases j
          · exact (gi i).1
          · exact (gi i).2⟩
      have inj : Function.Injective enc := by
        rintro ⟨i,b⟩ ⟨j,d⟩ eq
        have he : f (i.val,b) = f (j.val,d) := Fin.ext (congrArg (fun z : Fin a => z.val) eq)
        have hpair := f.injective he
        have hb : b=d := congrArg (fun z : I × Fin 2 => z.2) hpair
        exact Prod.ext (Subtype.ext (congrArg Prod.fst hpair)) hb
      have inside : good.card * 2 ≤ a := by simpa using Fintype.card_le_of_injective enc inj
      have zero {i : I} (hi : i ∉ good) : c s(f (i,0),f (i,1)) = 0 := by
        have ne : s(f (i,0),f (i,1)) ∉ Q := fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
        simp [c,ne]
      have outside : (Finset.univ \ good).card ≤ 1 := by
        apply Finset.card_le_one.mpr
        intro i hi j hj
        exact hf ((zero (Finset.mem_sdiff.mp hi).2).trans (zero (Finset.mem_sdiff.mp hj).2).symm)
      have total := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ good)
      have isize : (Finset.univ : Finset I).card = 2*k+t := by simp [I,PairIndex,Nat.mul_comm]
      omega
    let Used := {b : Fin (n.choose 2+1) // ∃ x y : Fin n, x ≠ y ∧ c s(x,y) = b}
    have hzero : ∃ x y : Fin n, x ≠ y ∧ c s(x,y) = 0 := by
      let w : Fin n := ⟨a+1,by omega⟩
      have diff : z ≠ w := fun e => (by omega : a ≠ a+1) (congrArg Fin.val e)
      have out : s(z,w) ∉ Q := fun h => (Nat.lt_irrefl a) (ends h).1
      exact ⟨z,w,diff,by simp [c,out]⟩
    have witness (q : Q) : ∃ x y : Fin n, x ≠ y ∧ c s(x,y) = tag q := by
      obtain ⟨⟨x,y⟩,hp,he⟩ := Finset.mem_image.mp q.property
      change s(x,y) = q.val at he
      exact ⟨x,y,(Finset.mem_offDiag.mp hp).2.2,by rw [he]; simp [c,q.property]⟩
    let enc : Option (↥Q) → Used
      | none => ⟨0,hzero⟩
      | some q => ⟨tag q,witness q⟩
    have inj : Function.Injective enc := by
      rintro (_|q) (_|r) he <;> try rfl
      · have h := congrArg (fun v : Used => v.val.val) he
        change 0 = (Q.equivFin r).val+1 at h
        omega
      · have h := congrArg (fun v : Used => v.val.val) he
        change (Q.equivFin q).val+1 = 0 at h
        omega
      · apply congrArg some
        apply Q.equivFin.injective
        apply Fin.ext
        exact Nat.add_right_cancel (congrArg (fun v : Used => v.val.val) he)
    have used : Q.card+1 ≤ usedColors c := by simpa [Used,usedColors] using Fintype.card_le_of_injective enc inj
    rw [card] at used
    apply used.trans
    unfold antiRamsey
    apply le_csSup
    · refine ⟨n.choose 2+1,?_⟩
      rintro _ ⟨d,rfl,_⟩
      simpa [usedColors] using (Finite.card_subtype_le (fun b : Fin (n.choose 2+1) =>
        ∃ x y : Fin n, x ≠ y ∧ d s(x,y)=b))
    · exact ⟨c,rfl,fun hr => noMatch ((rainbow_univ_iff_matching c).mp hr)⟩

  intro n k t hk ht hn
  exact ⟨sharp_split_lower hk ht hn,clique_endpoint_lower hk ht hn⟩

theorem canonical_split_lower {n k t : ℕ} (hk : 1 ≤ k) (ht : 1 ≤ t)
    (hn : 4*k+2*t ≤ n) : (2*k+t-2)*(2*n-(2*k+t)+1)+2 ≤ 2*antiRamsey n k t Finset.univ :=
  (canonical_matching_lower_bounds hk ht hn).1

theorem canonical_clique_lower {n k t : ℕ} (hk : 1 ≤ k) (ht : 1 ≤ t)
    (hn : 4*k+2*t ≤ n) : (2*(2*k+t)-3).choose 2 + 1 ≤ antiRamsey n k t Finset.univ :=
  (canonical_matching_lower_bounds hk ht hn).2

theorem quadratic_comparison {n s k m q h : ℕ} (hk : 1 ≤ k) (hs : 2 ≤ s)
    (hosts : n = 2*s+h) (nearby : h ≤ 4*k)
    (region : s+4*h+16*k^2 < 2*s^2) (hm : s ≤ m) (fits : 2*m ≤ n)
    (count : q ≤ m*(n-2*m+4*k-2)) :
    2*q < (s-2)*(2*n-s+1)+2 := by
  let j := m-s
  have mj : s+j=m := by dsimp [j]; omega
  have fac : n-2*m+4*k-2+2+2*j = h+4*k := by omega
  have eqm : (m:ℤ) = s+j := by exact_mod_cast mj.symm
  have eqf : ((n-2*m+4*k-2:ℕ):ℤ) + 2 + 2*j = h+4*k := by exact_mod_cast fac
  have qmax : (q:ℤ) ≤ (m:ℤ)*((n-2*m+4*k-2:ℕ):ℤ) := by exact_mod_cast count
  have fac' : ((n-2*m+4*k-2:ℕ):ℤ) = (h:ℤ)+4*k-2-2*j := by linarith only [eqf]
  rw [eqm,fac'] at qmax
  have hr : (h:ℤ) ≤ 4*k := by exact_mod_cast nearby
  have hplus : (0:ℤ) ≤ 4*(k:ℤ)-h+2 := by linarith only [hr]
  have jpos : (0:ℤ) ≤ j := by positivity
  have ub : 2*(q:ℤ) ≤ 2*s*((h:ℤ)+4*k-2)+(4*(k:ℤ)-s)^2 := by
    nlinarith only [qmax, mul_nonneg jpos hplus, sq_nonneg (2*(j:ℤ)-(4*k-s))]
  have reg : (s:ℤ)+4*h+16*(k:ℤ)^2 < 2*(s:ℤ)^2 := by exact_mod_cast region
  have final : 2*(q:ℤ) < ((s:ℤ)-2)*(3*s+2*h+1)+2 := by nlinarith only [ub,reg]
  have av : ((s-2:ℕ):ℤ) = (s:ℤ)-2 := by rw [Nat.cast_sub hs]; norm_num
  have bv : 2*n-s+1=3*s+2*h+1 := by omega
  have bv' : ((2*n-s+1:ℕ):ℤ)=3*(s:ℤ)+2*h+1 := by exact_mod_cast bv
  rw [← av,← bv'] at final
  exact_mod_cast final

theorem quadratic_neutrality {n k t : ℕ} (hk : 1 ≤ k) (ht : 1 ≤ t)
    (fits : 4*k+2*t ≤ n) (upper : n ≤ 8*k+2*t)
    (region : (2*k+t)+4*(n-(4*k+2*t))+16*k^2 < 2*(2*k+t)^2) :
    ∀ S : Finset (Fin k), antiRamsey n k t S = antiRamsey n k t ∅ := by
  apply (neutrality_iff_endpoints n k t).mpr
  apply le_antisymm (antiRamsey_antitone n k t (Finset.empty_subset Finset.univ))
  change sSup _ ≤ antiRamsey n k t Finset.univ
  apply csSup_le'
  rintro _ ⟨c,rfl,free⟩
  by_contra! h
  have matching := rainbow_above_sup c Finset.univ h
  obtain ⟨m,hm,bnd,count⟩ := canonical_graph_bound hk c matching free
  have strict := quadratic_comparison (s:=2*k+t) (h:=n-(4*k+2*t))
    hk (by omega) (by omega) (by omega) region hm bnd count
  have bound := canonical_split_lower hk ht fits
  omega

theorem more_isolates_region {k t h : ℕ} (ht : k+1 ≤ t) (hh : h+4 ≤ 4*k) :
    (2*k+t)+4*h+16*k^2 < 2*(2*k+t)^2 := by
  have h1 : (0:ℤ) ≤ (t:ℤ)-k-1 := by omega
  have h2 : (0:ℤ) ≤ 2*(2*(k:ℤ)+t+(3*k+1))-1 := by omega
  have h3 : (h:ℤ)+4 ≤ 4*k := by exact_mod_cast hh
  zify
  nlinarith only [mul_nonneg h1 h2,h3,sq_nonneg (4*(k:ℤ)-7)]

theorem as_many_region {k t h : ℕ} (hk : 10 ≤ k) (ht : k ≤ t) (hh : h ≤ 4*k) :
    (2*k+t)+4*h+16*k^2 < 2*(2*k+t)^2 := by
  have h1 : (0:ℤ) ≤ (t:ℤ)-k := by omega
  have h2 : (0:ℤ) ≤ 2*(5*(k:ℤ)+t)-1 := by omega
  have h3 : (h:ℤ) ≤ 4*k := by exact_mod_cast hh
  have h4 : (0:ℤ) < k := by omega
  have h5 : (0:ℤ) < 2*(k:ℤ)-19 := by omega
  zify
  nlinarith only [mul_nonneg h1 h2,h3,mul_pos h4 h5]

theorem five_sixths_region {k t h : ℕ} (hk : 340 ≤ k) (ht : 5*k ≤ 6*t) (hh : h ≤ 4*k) :
    (2*k+t)+4*h+16*k^2 < 2*(2*k+t)^2 := by
  have h1 : (0:ℤ) ≤ 6*(t:ℤ)-5*k := by omega
  have h2 : (0:ℤ) ≤ 2*(6*(2*(k:ℤ)+t)+17*k)-6 := by omega
  have h3 : (h:ℤ) ≤ 4*k := by exact_mod_cast hh
  have h4 : (0:ℤ) < k := by omega
  have h5 : (0:ℤ) < (k:ℤ)-339 := by omega
  zify
  nlinarith only [mul_nonneg h1 h2,h3,mul_pos h4 h5]

theorem one_fewer_region {k : ℕ} (hk : 10 ≤ k) :
    (2*k+(k-1))+4*k+16*k^2 < 2*(2*k+(k-1))^2 := by
  have hsub : ((k-1:ℕ):ℤ) = (k:ℤ)-1 := by rw [Nat.cast_sub (by omega : 1 ≤ k)]; norm_num
  have h1 : (0:ℤ) < k := by omega
  have h2 : (0:ℤ) < 2*(k:ℤ)-19 := by omega
  zify
  nlinarith only [hsub,mul_pos h1 h2,congrArg (fun x : ℤ => x*x) hsub,
    congrArg (fun x : ℤ => x*k) hsub]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem eleven_case :
    ∀ S : Finset (Fin 2), antiRamsey 11 2 1 S = antiRamsey 11 2 1 ∅ := by
  have rainbow_of_more_deletions {n k t : ℕ} {S T : Finset (Fin k)}
      {c : Coloring n} (hST : S ⊆ T) (h : HasRainbow (t := t) c S) :
      HasRainbow (t := t) c T := by
    obtain ⟨f, hf⟩ := h
    have keep (e : ForestEdge k t) : Retained T e → Retained S e := by
      cases e with
      | inl p =>
        rintro (hpos | habsent)
        · exact Or.inl hpos
        · exact Or.inr (fun hi => habsent (hST hi))
      | inr i => exact id
    exact ⟨f, fun e e' he he' hne => hf e e' (keep e he) (keep e' he') hne⟩

  have antiRamsey_antitone (n k t : ℕ) : Antitone (antiRamsey n k t) := by
    intro S T hST
    unfold antiRamsey
    apply csSup_le_csSup'
    · refine ⟨n.choose 2 + 1, ?_⟩
      rintro _ ⟨c, rfl, _⟩
      simpa [usedColors] using
        (Finite.card_subtype_le (fun a : Fin (n.choose 2 + 1) =>
          ∃ u v : Fin n, u ≠ v ∧ c s(u, v) = a))
    · rintro _ ⟨c, rfl, hc⟩
      exact ⟨c, rfl, fun h => hc (rainbow_of_more_deletions hST h)⟩

  have neutrality_iff_endpoints (n k t : ℕ) :
      (∀ S : Finset (Fin k), antiRamsey n k t S = antiRamsey n k t ∅) ↔
        antiRamsey n k t Finset.univ = antiRamsey n k t ∅ := by
    constructor
    · exact fun h => h Finset.univ
    · intro h S
      have htop := antiRamsey_antitone n k t (Finset.subset_univ S)
      rw [h] at htop
      exact le_antisymm (antiRamsey_antitone n k t (Finset.empty_subset S)) htop

  let PairIndex (k t : ℕ) := (Fin k × Fin 2) ⊕ Fin t

  let blockFour : Fin 2 × Fin 2 ≃ Fin 4 := @finProdFinEquiv 2 2

  let pairVertices (k t : ℕ) : (PairIndex k t × Fin 2) ≃ ForestVertex k t := {
    toFun
      | (.inl (i, p), q) => .inl (i, blockFour (p, q))
      | (.inr i, q) => .inr (i, q)
    invFun
      | .inl (i, r) => (.inl (i, (blockFour.symm r).1), (blockFour.symm r).2)
      | .inr (i, q) => (.inr i, q)
    left_inv := by
      rintro ⟨⟨i, p⟩ | i, q⟩
      · change (Sum.inl (i, (blockFour.symm (blockFour (p,q))).1), (blockFour.symm (blockFour (p,q))).2) = _
        rw [blockFour.symm_apply_apply]
      · rfl
    right_inv := by
      rintro (⟨i, r⟩ | ⟨i, q⟩)
      · fin_cases r <;> rfl
      · rfl }

  let pairEdge {k t : ℕ} : PairIndex k t → ForestEdge k t
    | .inl (i, p) => .inl (i, if p = 0 then 0 else 2)
    | .inr i => .inr i

  have pairEdge_injective {k t : ℕ} : Function.Injective (@pairEdge k t) := by
    let index : ForestEdge k t → PairIndex k t
      | .inl (i, j) => .inl (i, if j = 0 then 0 else 1)
      | .inr i => .inr i
    apply Function.LeftInverse.injective (g := index)
    rintro (⟨i, p⟩ | i)
    · fin_cases p <;> rfl
    · rfl

  have retained_pairEdge {k t : ℕ} (i : PairIndex k t) :
      Retained Finset.univ (pairEdge i) := by
    rcases i with ⟨i, p⟩ | i
    · fin_cases p <;> exact Or.inl (by decide)
    · trivial

  have pairEdge_range {k t : ℕ} (e : ForestEdge k t) (h : Retained Finset.univ e) :
      ∃ i, pairEdge i = e := by
    rcases e with ⟨i, j⟩ | i
    · fin_cases j
      · exact ⟨.inl (i, 0), rfl⟩
      · simp [Retained] at h
      · exact ⟨.inl (i, 1), rfl⟩
    · exact ⟨.inr i, rfl⟩

  have endpoints_pairEdge {k t : ℕ} (i : PairIndex k t) :
      endpoints (pairEdge i) = (pairVertices k t (i, 0), pairVertices k t (i, 1)) := by
    rcases i with ⟨i, p⟩ | i
    · fin_cases p <;> rfl
    · rfl

  let HasRainbowMatching (n k t : ℕ) (c : Coloring n) : Prop :=
    ∃ f : (PairIndex k t × Fin 2) ↪ Fin n,
      Function.Injective (fun i => c s(f (i, 0), f (i, 1)))

  have rainbow_univ_iff_matching {n k t : ℕ} (c : Coloring n) :
      HasRainbow (k := k) (t := t) c Finset.univ ↔ HasRainbowMatching n k t c := by
    constructor
    · rintro ⟨f, hf⟩
      refine ⟨(pairVertices k t).toEmbedding.trans f, ?_⟩
      intro i j h
      by_contra hij
      have hne := hf (pairEdge i) (pairEdge j) (retained_pairEdge i) (retained_pairEdge j)
        (fun eq => hij (pairEdge_injective eq))
      apply hne
      simpa [endpoints_pairEdge] using h
    · rintro ⟨f, hf⟩
      refine ⟨(pairVertices k t).symm.toEmbedding.trans f, ?_⟩
      dsimp only
      intro e e' he he' hne heq
      obtain ⟨i, rfl⟩ := pairEdge_range e he
      obtain ⟨j, rfl⟩ := pairEdge_range e' he'
      apply hne
      apply congrArg pairEdge
      apply hf
      simpa [endpoints_pairEdge] using heq

  have exists_representative_extending {n : ℕ} (c : Coloring n)
      (prescribed : SimpleGraph (Fin n)) (rainbow : Set.InjOn c prescribed.edgeSet) :
      ∃ R : SimpleGraph (Fin n),
        prescribed ≤ R ∧ Set.InjOn c R.edgeSet ∧ Nat.card R.edgeSet = usedColors c := by
    classical
    let A := {a : Fin (n.choose 2+1) // ∃ x y : Fin n, x ≠ y ∧ c s(x,y) = a}
    have chooseEdge (a : A) :
        ∃ e : Sym2 (Fin n), ¬ e.IsDiag ∧ c e = a.val ∧
          ∀ d ∈ prescribed.edgeSet, c d = a.val → d = e := by
      by_cases h : ∃ d ∈ prescribed.edgeSet, c d = a.val
      · obtain ⟨d, hd, hcol⟩ := h
        exact ⟨d, prescribed.not_isDiag_of_mem_edgeSet hd, hcol,
          fun e he eq => rainbow he hd (eq.trans hcol.symm)⟩
      · obtain ⟨x,y,hxy,hcol⟩ := a.property
        exact ⟨s(x,y), hxy, hcol, fun d hd eq => (h ⟨d,hd,eq⟩).elim⟩
    choose sel hgood using chooseEdge
    have injective : Function.Injective sel := by
      intro a b h
      apply Subtype.ext
      exact (hgood a).2.1.symm.trans ((congrArg c h).trans (hgood b).2.1)
    let R := SimpleGraph.fromEdgeSet (Set.range sel)
    have edges : R.edgeSet = Set.range sel := by
      rw [show R = SimpleGraph.fromEdgeSet (Set.range sel) from rfl,
        SimpleGraph.edgeSet_fromEdgeSet]
      ext e
      constructor
      · exact fun h => h.1
      · rintro ⟨a,rfl⟩
        exact ⟨⟨a,rfl⟩,(hgood a).1⟩
    refine ⟨R, ?_, ?_, ?_⟩
    · intro x y hxy
      change s(x,y) ∈ R.edgeSet
      rw [edges]
      let a : A := ⟨c s(x,y), x,y,hxy.ne,rfl⟩
      exact ⟨a,((hgood a).2.2 s(x,y) hxy rfl).symm⟩
    · rw [edges]
      rintro e ⟨a,rfl⟩ d ⟨b,rfl⟩ heq
      have hab : a=b := Subtype.ext ((hgood a).2.1.symm.trans (heq.trans (hgood b).2.1))
      exact congrArg sel hab
    · rw [edges]
      exact (Nat.card_congr (Equiv.ofInjective sel injective)).symm

  have representative_with_matching {n k t : ℕ} (c : Coloring n)
      (h : HasRainbowMatching n k t c) :
      ∃ (R : SimpleGraph (Fin n)) (f : (PairIndex k t × Fin 2) ↪ Fin n),
        (∀ i, R.Adj (f (i,0)) (f (i,1))) ∧
        Set.InjOn c R.edgeSet ∧ Nat.card R.edgeSet = usedColors c := by
    classical
    obtain ⟨f,hf⟩ := h
    let g (i : PairIndex k t) := s(f (i,0), f (i,1))
    let P := SimpleGraph.fromEdgeSet (Set.range g)
    have edges : P.edgeSet = Set.range g := by
      dsimp [P]
      rw [SimpleGraph.edgeSet_fromEdgeSet]
      ext e
      constructor
      · exact fun h => h.1
      · rintro ⟨i,rfl⟩
        refine ⟨⟨i,rfl⟩, ?_⟩
        intro bad
        have eq : f (i,0) = f (i,1) := bad
        have h01 := congrArg Prod.snd (f.injective eq)
        exact (by decide : (0 : Fin 2) ≠ 1) h01
    have rainbow : Set.InjOn c P.edgeSet := by
      rw [edges]
      rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ eq
      exact congrArg g (hf eq)
    obtain ⟨R, hPR, hinj, hcard⟩ := exists_representative_extending c P rainbow
    refine ⟨R, f, fun i => hPR ?_, hinj, hcard⟩
    change g i ∈ P.edgeSet
    rw [edges]
    exact ⟨i,rfl⟩

  have forest_edge_injective {n k t : ℕ} (f : ForestVertex k t ↪ Fin n) :
      Function.Injective (fun e : ForestEdge k t => s(f (endpoints e).1,f (endpoints e).2)) := by
    rintro (⟨i,a⟩|i) (⟨j,b⟩|j) heq
    all_goals simp only [endpoints, Sym2.eq_iff, f.injective.eq_iff] at heq
    · fin_cases a <;> fin_cases b <;> simp_all
    · simp_all
    · simp_all
    · simpa using heq

  have rainbow_of_representative_embedding {n k t : ℕ} (c : Coloring n)
      (R : SimpleGraph (Fin n)) (rainbow : Set.InjOn c R.edgeSet)
      (f : ForestVertex k t ↪ Fin n)
      (adj : ∀ e : ForestEdge k t, R.Adj (f (endpoints e).1) (f (endpoints e).2)) :
      HasRainbow (t:=t) c (∅ : Finset (Fin k)) := by
    refine ⟨f, ?_⟩
    dsimp only
    intro e e' _ _ hne heq
    exact hne (forest_edge_injective f (rainbow (adj e) (adj e') heq))

  let orientPairs {I : Type} (r : I → Fin 2 ≃ Fin 2) : I × Fin 2 ↪ I × Fin 2 := {
    toFun x := (x.1,r x.1 x.2)
    inj' := by
      rintro ⟨i,x⟩ ⟨j,y⟩ h
      obtain rfl : i=j := congrArg Prod.fst h
      exact Prod.ext rfl ((r i).injective (congrArg Prod.snd h)) }

  have rainbow_of_disjoint_pair_bridges {n k t : ℕ} (c : Coloring n)
      (R : SimpleGraph (Fin n)) (rainbow : Set.InjOn c R.edgeSet)
      (f : (PairIndex k t × Fin 2) ↪ Fin n)
      (pair : ∀ i, R.Adj (f (i,0)) (f (i,1)))
      (bridge : ∀ i : Fin k, ∃ a b : Fin 2,
        R.Adj (f (.inl (i,0),a)) (f (.inl (i,1),b))) :
      HasRainbow (t:=t) c (∅ : Finset (Fin k)) := by
    classical
    choose a b hab using bridge
    let r : PairIndex k t → Fin 2 ≃ Fin 2
      | .inl (i,p) => if p=0 then Equiv.swap 1 (a i) else Equiv.swap 0 (b i)
      | .inr _ => Equiv.refl _
    let g := (pairVertices k t).symm.toEmbedding.trans ((orientPairs r).trans f)
    apply rainbow_of_representative_embedding c R rainbow g
    have oriented (i : PairIndex k t) :
        R.Adj (f (i,(r i) 0)) (f (i,(r i) 1)) := by
      have hne : (r i) 0 ≠ (r i) 1 := (r i).injective.ne (by decide)
      generalize h0 : (r i) 0 = x at hne ⊢
      generalize h1 : (r i) 1 = y at hne ⊢
      fin_cases x <;> fin_cases y <;> first | contradiction | exact pair i | exact (pair i).symm
    rintro (⟨i,j⟩ | i)
    · fin_cases j
      · exact oriented (.inl (i,0))
      · change R.Adj (f (.inl (i,0), (r (.inl (i,0))) 1))
          (f (.inl (i,1), (r (.inl (i,1))) 0))
        simpa [r] using hab i
      · exact oriented (.inl (i,1))
    · exact oriented (.inr i)

  let contractedGraph {I V : Type} (R : SimpleGraph V) (f : (I × Fin 2) ↪ V) :
      SimpleGraph I := {
    Adj i j := i ≠ j ∧ ∃ a b : Fin 2, R.Adj (f (i,a)) (f (j,b))
    symm := by
      constructor
      rintro i j ⟨hne,a,b,hab⟩
      exact ⟨hne.symm,b,a,hab.symm⟩
    loopless := ⟨fun i h => h.1 rfl⟩ }

  have rainbow_of_contracted_matching {n k t : ℕ} {I : Type} (c : Coloring n)
      (R : SimpleGraph (Fin n)) (rainbow : Set.InjOn c R.edgeSet)
      (f : (I × Fin 2) ↪ Fin n) (pair : ∀ i, R.Adj (f (i,0)) (f (i,1)))
      (g : PairIndex k t ↪ I)
      (selected : ∀ i : Fin k, (contractedGraph R f).Adj (g (.inl (i,0))) (g (.inl (i,1)))) :
      HasRainbow (t:=t) c (∅ : Finset (Fin k)) := by
    let p : (PairIndex k t × Fin 2) ↪ Fin n :=
      (g.prodMap (Function.Embedding.refl _)).trans f
    exact rainbow_of_disjoint_pair_bridges c R rainbow p (fun i => pair (g i))
      (fun i => (selected i).2)

  have one_extra_edge_bound {I V : Type} [Finite I] [Finite V]
      (R : SimpleGraph V) (f : (I × Fin 2) ↪ V) (z : V)
      (covers : ∀ v : V, v=z ∨ ∃ i a, v=f (i,a)) :
      Nat.card R.edgeSet ≤ 3*Nat.card I + 4*Nat.card (contractedGraph R f).edgeSet := by
    classical
    let H := contractedGraph R f
    let D := (I ⊕ (H.edgeSet × (Fin 2 × Fin 2))) ⊕ (I × Fin 2)
    let gen : D → Sym2 V
      | .inl (.inl i) => s(f (i,0), f (i,1))
      | .inl (.inr (e,a,b)) => s(f (e.val.out.1,a), f (e.val.out.2,b))
      | .inr (i,a) => s(z, f (i,a))
    have sub : R.edgeSet ⊆ Set.range gen := by
      intro e
      induction e using Sym2.inductionOn with
      | _ x y =>
        intro hxy
        change R.Adj x y at hxy
        rcases covers x with rfl | ⟨i,a,rfl⟩
        · rcases covers y with rfl | ⟨j,b,rfl⟩
          · exact (hxy.ne rfl).elim
          · exact ⟨.inr (j,b),rfl⟩
        · rcases covers y with rfl | ⟨j,b,rfl⟩
          · exact ⟨.inr (i,a),Sym2.eq_swap⟩
          · by_cases hij : i=j
            · subst j
              refine ⟨.inl (.inl i), ?_⟩
              fin_cases a <;> fin_cases b <;> first | exact (hxy.ne rfl).elim | rfl | exact Sym2.eq_swap
            · let e' : H.edgeSet := ⟨s(i,j),hij,a,b,hxy⟩
              have he : s(e'.val.out.1,e'.val.out.2) = s(i,j) := by
                change s(e'.val.out.1,e'.val.out.2) = e'.val
                rw [Sym2.mk, Quot.out_eq]
              rcases Sym2.eq_iff.mp he with h | h
              · refine ⟨.inl (.inr (e',a,b)), ?_⟩
                change s(f (e'.val.out.1,a),f (e'.val.out.2,b)) = _
                rw [h.1,h.2]
              · refine ⟨.inl (.inr (e',b,a)), ?_⟩
                change s(f (e'.val.out.1,b),f (e'.val.out.2,a)) = _
                rw [h.1,h.2]
                exact Sym2.eq_swap
    have card : Nat.card R.edgeSet ≤ Nat.card D := by
      rw [Nat.card_coe_set_eq]
      apply (Set.ncard_le_ncard sub).trans
      simpa using Set.ncard_image_le (s := Set.univ) (f := gen)
    simpa [D,H,Nat.card_sum,Nat.card_prod] using (show
      Nat.card R.edgeSet ≤ 3*Nat.card I + 4*Nat.card H.edgeSet by
      simp [D,Nat.card_sum,Nat.card_prod] at card
      simp only [Nat.card_coe_set_eq]
      omega)

  have paired_map_covers_one_extra {n k t : ℕ} (hn : n=4*k+2*t+1)
      (f : (PairIndex k t × Fin 2) ↪ Fin n) :
      ∃ z, ∀ v : Fin n, v=z ∨ ∃ i a, v=f (i,a) := by
    classical
    have total := Set.ncard_add_ncard_compl (Set.range f)
    have ran := Set.ncard_range_of_injective f.injective
    have size : Nat.card (PairIndex k t × Fin 2) = (2*k+t)*2 := by
      simp [PairIndex,Nat.card_prod,Nat.card_sum,Nat.mul_comm]
    have one : (Set.range f)ᶜ.ncard = 1 := by
      rw [ran,size] at total
      simp at total
      omega
    obtain ⟨z,hz⟩ := Set.ncard_eq_one.mp one
    refine ⟨z, fun v => ?_⟩
    by_cases h : v ∈ Set.range f
    · obtain ⟨⟨i,a⟩, he⟩ := h
      exact Or.inr ⟨i,a,he.symm⟩
    · have h' : v ∈ (Set.range f)ᶜ := h
      rw [hz] at h'
      exact Or.inl h'

  let I := Fin 5

  let B := Fin 2

  let X := I × B

  let indexEdges : Fin 10 → I × I := ![(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,3),(2,4),(3,4)]

  let independent (a b : I × I) : Prop :=
    a.1 ≠ b.1 ∧ a.1 ≠ b.2 ∧ a.2 ≠ b.1 ∧ a.2 ≠ b.2

  letI (a b : I×I) : Decidable (independent a b) := by unfold independent; infer_instance

  let isStar (p : Fin 10 → Bool) (x : I) : Prop :=
    ∀ i, p i = true → (indexEdges i).1 = x ∨ (indexEdges i).2 = x

  letI (p : Fin 10 → Bool) (x : I) : Decidable (isStar p x) := by unfold isStar; infer_instance

  have five_index_certificate : ∀ p : Fin 10 → Bool,
      (Finset.univ.filter (fun i => p i = true)).card ≤ 3 ∨
      (∃ i j, p i = true ∧ p j = true ∧ independent (indexEdges i) (indexEdges j)) ∨
      ∃ x, isStar p x := by decide

  have covers_edges : ∀ i j : I, i ≠ j →
      ∃ d, indexEdges d = (i,j) ∨ indexEdges d = (j,i) := by decide

  let label (d e : Fin 10) (x : PairIndex 2 1) : I :=
    match x with
    | .inl (i,b) => if i=0 then (if b=0 then (indexEdges d).1 else (indexEdges d).2)
                    else (if b=0 then (indexEdges e).1 else (indexEdges e).2)
    | .inr _ => ((Finset.univ : Finset I).filter (fun j =>
        j ≠ (indexEdges d).1 ∧ j ≠ (indexEdges d).2 ∧
        j ≠ (indexEdges e).1 ∧ j ≠ (indexEdges e).2)).min'
          (by
            have hc : ∀ d e : Fin 10, ∃ j : I,
                j ≠ (indexEdges d).1 ∧ j ≠ (indexEdges d).2 ∧
                j ≠ (indexEdges e).1 ∧ j ≠ (indexEdges e).2 := by decide
            obtain ⟨j,hj⟩ := hc d e
            exact ⟨j,by simpa using hj⟩)

  have label_is_injective : ∀ d e, independent (indexEdges d) (indexEdges e) →
      ∀ x y : PairIndex 2 1, label d e x = label d e y → x=y := by decide

  let paths : Fin 3 → Fin 2 → Fin 4 → Fin 10 := ![
    ![![3,1,7,6], ![2,0,5,4]],
    ![![5,1,8,9], ![4,0,6,7]],
    ![![3,0,7,6], ![2,1,9,8]]]

  let isolated : Fin 3 → Fin 2 → Fin 10 := ![![9,8],![3,2],![4,5]]

  let location (d : Fin 3) : ForestVertex 2 1 → X
    | .inl (i,v) => (@finProdFinEquiv 5 2).symm (paths d i v)
    | .inr (_,v) => (@finProdFinEquiv 5 2).symm (isolated d v)

  let placeEdge (d : Fin 3) (e : ForestEdge 2 1) : Sym2 X :=
    s(location d (endpoints e).1,location d (endpoints e).2)

  let mandatory (e : Sym2 X) : Prop := ∃ i : I, e=s((i,0),(i,1))

  letI (e : Sym2 X) : Decidable (mandatory e) := by unfold mandatory; infer_instance

  let starAllowed (x y : X) : Prop :=
    (x.1=y.1 ∧ x.2≠y.2) ∨ (x.1≠y.1 ∧ (x.1=0 ∨ y.1=0))

  letI (x y : X) : Decidable (starAllowed x y) := by unfold starAllowed; infer_instance

  let localEdges : Finset (Sym2 X) :=
    ((Finset.univ : Finset (X×X)).filter (fun p => starAllowed p.1 p.2)).image
      (fun p => s(p.1,p.2))

  have local_card : localEdges.card=21 := by decide

  have local_membership : ∀ x y, s(x,y)∈localEdges ↔ starAllowed x y := by decide

  have location_inj : ∀ d x y, location d x = location d y → x=y := by decide

  have packing_inside : ∀ d e, placeEdge d e ∈ localEdges := by decide

  have packing_unique : ∀ d d' e e', placeEdge d e = placeEdge d' e' →
      ¬ mandatory (placeEdge d e) → d=d' := by decide

  have at_most_eighteen (E : Finset (Sym2 X)) (hsub : E ⊆ localEdges)
      (pairs : ∀ i : I, s((i,0),(i,1))∈E)
      (failure : ∀ d : Fin 3, ∃ e : ForestEdge 2 1, placeEdge d e ∉ E) :
      E.card ≤ 18 := by
    classical
    choose bad hbad using failure
    let miss (d : Fin 3) := placeEdge d (bad d)
    have nonmandatory d : ¬ mandatory (miss d) := by
      rintro ⟨i,h⟩
      apply hbad d
      change miss d ∈ E
      rw [h]
      exact pairs i
    have inj : Function.Injective miss := by
      intro d d' eq
      exact packing_unique d d' (bad d) (bad d') eq (nonmandatory d)
    have inside : Finset.univ.image miss ⊆ localEdges \ E := by
      intro e he
      obtain ⟨d,_,rfl⟩ := Finset.mem_image.mp he
      exact Finset.mem_sdiff.mpr ⟨packing_inside d (bad d),hbad d⟩
    have size : (Finset.univ.image miss).card=3 := by
      rw [Finset.card_image_of_injective _ inj]
      decide
    have hle := Finset.card_le_card inside
    have sum := Finset.card_sdiff_add_card_eq_card hsub
    rw [local_card] at sum
    omega

  have star_of_four_and_no_lift (H : SimpleGraph I) (four : 4 ≤ Nat.card H.edgeSet)
      (noLift : ¬ ∃ g : PairIndex 2 1 ↪ I,
        ∀ i : Fin 2, H.Adj (g (.inl (i,0))) (g (.inl (i,1)))) :
      ∃ x : I, ∀ i j, H.Adj i j → i=x ∨ j=x := by
    classical
    let p (d : Fin 10) := decide (H.Adj (indexEdges d).1 (indexEdges d).2)
    have hp (d : Fin 10) : p d = true ↔ H.Adj (indexEdges d).1 (indexEdges d).2 := by simp [p]
    rcases five_index_certificate p with low | hasPair | star
    · let J := Finset.univ.filter (fun d => p d = true)
      let arc (d : Fin 10) := s((indexEdges d).1,(indexEdges d).2)
      have hsub : H.edgeSet ⊆ ↑(J.image arc) := by
        intro u
        induction u using Sym2.inductionOn with
        | _ i j =>
          intro h
          change H.Adj i j at h
          obtain ⟨d, h'|h'⟩ := covers_edges i j h.ne
          · apply Finset.mem_image.mpr
            exact ⟨d,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(hp d).mpr (by simpa [h'] using h)⟩,
              by simp [arc,h']⟩
          · apply Finset.mem_image.mpr
            exact ⟨d,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(hp d).mpr (by simpa [h'] using h.symm)⟩,
              by simpa [arc,h'] using (Sym2.eq_swap (a:=j) (b:=i))⟩
      have hb := Set.ncard_le_ncard hsub
      rw [Nat.card_coe_set_eq] at four
      have hb' : H.edgeSet.ncard ≤ (J.image arc).card := by simpa only [Set.ncard_coe_finset] using hb
      have hm : (J.image arc).card ≤ J.card := Finset.card_image_le
      change J.card ≤ 3 at low
      omega
    · obtain ⟨d,e,hd,he,hi⟩ := hasPair
      let g : PairIndex 2 1 ↪ I := ⟨label d e,label_is_injective d e hi⟩
      exfalso
      apply noLift
      refine ⟨g,?_⟩
      intro i
      fin_cases i
      · exact (hp d).mp hd
      · exact (hp e).mp he
    · obtain ⟨x,hx⟩ := star
      refine ⟨x,?_⟩
      intro i j hij
      obtain ⟨d,hd|hd⟩ := covers_edges i j hij.ne
      · have q := hx d ((hp d).mpr (by simpa [hd] using hij))
        simpa [hd] using q
      · have q := hx d ((hp d).mpr (by simpa [hd] using hij.symm))
        simpa [hd,or_comm] using q

  have normalized_star_bound (c : Coloring 11) (R : SimpleGraph (Fin 11))
      (f : X ↪ Fin 11) (z : Fin 11)
      (covers : ∀ v : Fin 11, v=z ∨ ∃ i a, v=f (i,a))
      (pair : ∀ i : I, R.Adj (f (i,0)) (f (i,1)))
      (star : ∀ i j, (contractedGraph R f).Adj i j → i=0 ∨ j=0)
      (rainbow : Set.InjOn c R.edgeSet)
      (free : ¬ HasRainbow (t:=1) c (∅ : Finset (Fin 2))) :
      Nat.card R.edgeSet ≤ 28 := by
    classical
    let E := localEdges.filter (fun e => Sym2.map f e ∈ R.edgeSet)
    have pairs (i : I) : s((i,0),(i,1)) ∈ E := by
      refine Finset.mem_filter.mpr ⟨(local_membership _ _).mpr (Or.inl ⟨rfl,(by decide : (0 : B) ≠ 1)⟩),?_⟩
      exact pair i
    have failure (d : Fin 3) : ∃ e : ForestEdge 2 1, placeEdge d e ∉ E := by
      by_contra! hall
      let loc : ForestVertex 2 1 ↪ X := ⟨location d,location_inj d⟩
      apply free
      apply rainbow_of_representative_embedding c R rainbow (loc.trans f)
      intro e
      exact (Finset.mem_filter.mp (hall e)).2
    have small := at_most_eighteen E (Finset.filter_subset _ _) pairs failure
    let spokes := (Finset.univ : Finset X).image (fun v => s(z,f v))
    let allowed := E.image (Sym2.map f) ∪ spokes
    have sub : R.edgeSet ⊆ ↑allowed := by
      intro e
      induction e using Sym2.inductionOn with
      | _ x y =>
        intro hxy
        change R.Adj x y at hxy
        rcases covers x with rfl|⟨i,a,rfl⟩
        · rcases covers y with rfl|⟨j,b,rfl⟩
          · exact (hxy.ne rfl).elim
          · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(j,b),Finset.mem_univ _,rfl⟩)
        · rcases covers y with rfl|⟨j,b,rfl⟩
          · exact Finset.mem_union_right _
              (Finset.mem_image.mpr ⟨(i,a),Finset.mem_univ _,Sym2.eq_swap⟩)
          · have yes : starAllowed (i,a) (j,b) := by
              by_cases hij : i=j
              · subst j
                exact Or.inl ⟨rfl, fun hab => hxy.ne (congrArg f (Prod.ext rfl hab))⟩
              · exact Or.inr ⟨hij, star i j ⟨hij,a,b,hxy⟩⟩
            apply Finset.mem_union_left _
            apply Finset.mem_image.mpr
            exact ⟨s((i,a),(j,b)),Finset.mem_filter.mpr ⟨(local_membership _ _).mpr yes,hxy⟩,rfl⟩
    have hs : R.edgeSet.ncard ≤ allowed.card := by
      simpa only [Set.ncard_coe_finset] using Set.ncard_le_ncard sub
    have hu := Finset.card_union_le (E.image (Sym2.map f)) spokes
    have hi : (E.image (Sym2.map f)).card ≤ E.card := Finset.card_image_le
    have hz : spokes.card ≤ 10 := by
      exact (Finset.card_image_le.trans (by decide : (Finset.univ : Finset X).card ≤ 10))
    change allowed.card ≤ _ at hu
    rw [Nat.card_coe_set_eq]
    omega

  have eleven_rainbow_of_matching_and_29 (c : Coloring 11)
      (matching : HasRainbow (t:=1) c (Finset.univ : Finset (Fin 2)))
      (many : 29 ≤ usedColors c) :
      HasRainbow (t:=1) c (∅ : Finset (Fin 2)) := by
    classical
    by_contra free
    obtain ⟨R,f,pair,rainbow,card⟩ :=
      representative_with_matching c ((rainbow_univ_iff_matching c).mp matching)
    obtain ⟨z,cover⟩ := paired_map_covers_one_extra (by decide : 11=4*2+2*1+1) f
    let ix : I ≃ PairIndex 2 1 :=
      (Fintype.equivFinOfCardEq (by decide : Fintype.card (PairIndex 2 1)=5)).symm
    let u : X ↪ Fin 11 :=
      (ix.toEmbedding.prodMap (Function.Embedding.refl _)).trans f
    have upair (i : I) : R.Adj (u (i,0)) (u (i,1)) := pair (ix i)
    have ucover (v : Fin 11) : v=z ∨ ∃ i a, v=u (i,a) := by
      rcases cover v with h|⟨i,a,h⟩
      · exact Or.inl h
      · refine Or.inr ⟨ix.symm i,a,?_⟩
        change v=f (ix (ix.symm i),a)
        simpa using h
    let H := contractedGraph R u
    have four : 4≤Nat.card H.edgeSet := by
      have bound := one_extra_edge_bound R u z ucover
      rw [card] at bound
      change usedColors c ≤ 3 * Nat.card (Fin 5) + 4 * Nat.card H.edgeSet at bound
      simp only [Nat.card_fin] at bound
      omega
    have noLift : ¬ ∃ g : PairIndex 2 1 ↪ I,
        ∀ i : Fin 2, H.Adj (g (.inl (i,0))) (g (.inl (i,1))) := by
      rintro ⟨g,hg⟩
      exact free (rainbow_of_contracted_matching c R rainbow u upair g hg)
    obtain ⟨x,star⟩ := star_of_four_and_no_lift H four noLift
    let sw : I ≃ I := Equiv.swap 0 x
    have sw0 : sw 0=x := by simp [sw]
    let w : X ↪ Fin 11 :=
      (sw.toEmbedding.prodMap (Function.Embedding.refl _)).trans u
    have wpair (i : I) : R.Adj (w (i,0)) (w (i,1)) := upair (sw i)
    have wcover (v : Fin 11) : v=z ∨ ∃ i a, v=w (i,a) := by
      rcases ucover v with h|⟨i,a,h⟩
      · exact Or.inl h
      · refine Or.inr ⟨sw.symm i,a,?_⟩
        change v=u (sw (sw.symm i),a)
        simpa using h
    have wstar (i j) (h : (contractedGraph R w).Adj i j) : i=0 ∨ j=0 := by
      have h' : H.Adj (sw i) (sw j) := ⟨sw.injective.ne h.1,h.2⟩
      rcases star _ _ h' with hi|hj
      · exact Or.inl (sw.injective (hi.trans sw0.symm))
      · exact Or.inr (sw.injective (hj.trans sw0.symm))
    have bound := normalized_star_bound c R w z wcover wpair wstar rainbow free
    omega

  let splitValue (x y : Fin 11) : Fin (Nat.choose 11 2 + 1) :=
    if h : min x.val y.val < 3 then
      ⟨1 + 11 * min x.val y.val + max x.val y.val, by
        change _ < 56
        have hm : max x.val y.val < 11 := max_lt x.isLt y.isLt
        omega⟩
    else 0

  let elevenSplit : Coloring 11 :=
    Sym2.lift ⟨splitValue, fun x y => by simp only [splitValue, min_comm x.val y.val, max_comm x.val y.val]⟩

  have eleven_split_colors : usedColors elevenSplit = 28 := by
    unfold usedColors
    rw [Nat.card_eq_fintype_card]
    decide +kernel

  have eleven_split_no_matching : ¬ HasRainbowMatching 11 2 1 elevenSplit := by
    classical
    rintro ⟨f, hf⟩
    let I := PairIndex 2 1
    let side (i : I) : Fin 2 := if (f (i, 0)).val < 3 then 0 else 1
    let small := Finset.univ.filter (fun i : I => (f (i, side i)).val < 3)
    have sm {i : I} : i ∈ small ↔ (f (i, side i)).val < 3 := by simp [small]
    let center (i : small) : Fin 3 := ⟨(f (i.val, side i.val)).val, sm.mp i.property⟩
    have hinj : Function.Injective center := by
      intro i j h
      have he : f (i.val, side i.val) = f (j.val, side j.val) :=
        Fin.ext (congrArg (fun z : Fin 3 => z.val) h)
      exact Subtype.ext (congrArg Prod.fst (f.injective he))
    have hs : small.card ≤ 3 := by simpa using Fintype.card_le_of_injective center hinj
    have zer {i : I} (hi : i ∉ small) : elevenSplit s(f (i,0), f (i,1)) = 0 := by
      have hx : ¬ (f (i,0)).val < 3 := by
        intro hx
        exact hi (sm.mpr (by simp [side, hx]))
      have hy : ¬ (f (i,1)).val < 3 := by
        intro hy
        exact hi (sm.mpr (by simpa [side, hx] using hy))
      simp [elevenSplit, splitValue, hx, hy]
    have hrest : (Finset.univ \ small).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro i hi j hj
      apply hf
      exact (zer (Finset.mem_sdiff.mp hi).2).trans (zer (Finset.mem_sdiff.mp hj).2).symm
    have htot := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ small)
    have hall : (Finset.univ : Finset I).card = 5 := by decide
    omega

  have eleven_endpoint_lower : 28 ≤ antiRamsey 11 2 1 Finset.univ := by
    unfold antiRamsey
    apply le_csSup
    · refine ⟨Nat.choose 11 2 + 1, ?_⟩
      rintro _ ⟨c, rfl, _⟩
      simpa [usedColors] using (Finite.card_subtype_le (fun a : Fin (Nat.choose 11 2 + 1) =>
        ∃ u v : Fin 11, u ≠ v ∧ c s(u,v) = a))
    · exact ⟨elevenSplit, eleven_split_colors,
        fun h => eleven_split_no_matching ((rainbow_univ_iff_matching elevenSplit).mp h)⟩

  have rainbow_above_sup {n k t : ℕ} (c : Coloring n) (S : Finset (Fin k))
      (h : antiRamsey n k t S < usedColors c) : HasRainbow (t := t) c S := by
    by_contra free
    apply (not_le_of_gt h)
    unfold antiRamsey
    apply le_csSup
    · refine ⟨n.choose 2 + 1, ?_⟩
      rintro _ ⟨d, rfl, _⟩
      simpa [usedColors] using (Finite.card_subtype_le (fun a : Fin (n.choose 2 + 1) =>
        ∃ u v : Fin n, u ≠ v ∧ d s(u,v) = a))
    · exact ⟨c, rfl, free⟩

  have eleven_neutrality_of_extension
      (force : ∀ c : Coloring 11, 29 ≤ usedColors c → HasRainbowMatching 11 2 1 c →
        HasRainbow (t := 1) c (∅ : Finset (Fin 2))) :
      ∀ S : Finset (Fin 2), antiRamsey 11 2 1 S = antiRamsey 11 2 1 ∅ := by
    apply (neutrality_iff_endpoints 11 2 1).mpr
    apply le_antisymm (antiRamsey_antitone 11 2 1 (Finset.empty_subset Finset.univ))
    change sSup _ ≤ antiRamsey 11 2 1 Finset.univ
    apply csSup_le'
    rintro _ ⟨c, rfl, hc⟩
    by_contra! h
    have hm := rainbow_above_sup c Finset.univ h
    have hl := eleven_endpoint_lower
    exact hc (force c (by omega) ((rainbow_univ_iff_matching c).mp hm))

  exact eleven_neutrality_of_extension (fun c many matching =>
    eleven_rainbow_of_matching_and_29 c ((rainbow_univ_iff_matching c).mpr matching) many)

theorem clique_comparison {k t n h s m q : ℕ}
    (hk : 1 ≤ k) (st : s=2*k+t) (host : n=2*s+h) (near : h+5 ≤ 2*t)
    (sm : s ≤ m) (fits : 2*m ≤ n) (bound : q ≤ m*(n-2*m+4*k-2)) :
    q < (2*s-3).choose 2+1 := by
  let j := m-s
  have add : s+j=m := by dsimp [j]; omega
  have fac : n-2*m+4*k-2+2+2*j=h+4*k := by omega
  have eqm : (m:ℤ) = s+j := by exact_mod_cast add.symm
  have eqf : ((n-2*m+4*k-2:ℕ):ℤ)+2+2*j=h+4*k := by exact_mod_cast fac
  have ub : (q:ℤ) ≤ (m:ℤ)*((n-2*m+4*k-2:ℕ):ℤ) := by exact_mod_cast bound
  have sub : ((n-2*m+4*k-2:ℕ):ℤ) = (h:ℤ)+4*k-2-2*j := by linarith only [eqf]
  rw [eqm,sub] at ub
  have neq : (h:ℤ)+5 ≤ 2*t := by exact_mod_cast near
  have sz : (s:ℤ)=2*k+t := by exact_mod_cast st
  have nj : (0:ℤ) ≤ j := by positivity
  have ns : (0:ℤ) ≤ s := by positivity
  have slack : (0:ℤ) ≤ 2*s-(h+4*(k:ℤ)-2) := by linarith only [sz,neq]
  have margin : (0:ℤ) ≤ 2*s-7-(h+4*(k:ℤ)-2) := by linarith only [sz,neq]
  have cut : (2*s-3).choose 2*2=(2*s-3)*(2*s-3-1) := by
    rw [Nat.choose_two_right,Nat.div_mul_cancel (Nat.even_mul_pred_self _).two_dvd]
  have cut' : ((2*s-3).choose 2:ℤ)*2=((2*s-3:ℕ):ℤ)*((2*s-3-1:ℕ):ℤ) := by exact_mod_cast cut
  have a : 2*s-3+3=2*s := by omega
  have b : 2*s-3-1+4=2*s := by omega
  have za : ((2*s-3:ℕ):ℤ)+3=2*s := by exact_mod_cast a
  have zb : ((2*s-3-1:ℕ):ℤ)+4=2*s := by exact_mod_cast b
  have za' : ((2*s-3:ℕ):ℤ)=2*s-3 := by linarith only [za]
  have zb' : ((2*s-3-1:ℕ):ℤ)=2*s-4 := by linarith only [zb]
  rw [za',zb'] at cut'
  zify
  nlinarith only [cut',ub,mul_nonneg nj slack,sq_nonneg (j:ℤ),mul_nonneg ns margin]

theorem clique_neutrality {n k t : ℕ} (hk : 1 ≤ k) (ht : 1 ≤ t)
    (fits : 4*k+2*t ≤ n) (near : n-(4*k+2*t)+5 ≤ 2*t) :
    ∀ S : Finset (Fin k), antiRamsey n k t S = antiRamsey n k t ∅ := by
  apply (neutrality_iff_endpoints n k t).mpr
  apply le_antisymm (antiRamsey_antitone n k t (Finset.empty_subset Finset.univ))
  change sSup _ ≤ antiRamsey n k t Finset.univ
  apply csSup_le'
  rintro _ ⟨c,rfl,free⟩
  by_contra! h
  obtain ⟨m,hm,bnd,count⟩ := canonical_graph_bound hk c (rainbow_above_sup c Finset.univ h) free
  have less := clique_comparison (s:=2*k+t) (h:=n-(4*k+2*t)) hk rfl (by omega) near hm bnd count
  have lower := canonical_clique_lower hk ht fits
  omega

theorem three_isolates_one_extra {k : ℕ} (hk : 1 ≤ k) :
    ∀ S : Finset (Fin k), antiRamsey (4*k+7) k 3 S = antiRamsey (4*k+7) k 3 ∅ :=
  clique_neutrality hk (by decide) (by omega) (by omega)

theorem one_fewer_case {k : ℕ} (hk : 10 ≤ k) :
    ∀ S : Finset (Fin k),
      antiRamsey (7*k-2) k (k-1) S = antiRamsey (7*k-2) k (k-1) ∅ := by
  apply quadratic_neutrality (by omega) (by omega) (by omega) (by omega)
  have excess : 7*k-2-(4*k+2*(k-1))=k := by omega
  rw [excess]
  exact one_fewer_region hk

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2512_10676.main := by
  intro hsmall hlarge n k t hk ht hn S
  by_cases eleven : n=11 ∧ k=2 ∧ t=1
  · obtain ⟨rfl,rfl,rfl⟩ := eleven
    exact eleven_case S
  by_cases clique : n-(4*k+2*t)+5 ≤ 2*t
  · exact clique_neutrality hk ht hn clique S
  by_cases region : n ≤ 8*k+2*t ∧ (2*k+t)+4*(n-(4*k+2*t))+16*k^2 < 2*(2*k+t)^2
  · exact quadratic_neutrality hk ht hn region.1 region.2 S
  have outside : 8*k+2*t < n ∨ 2*(2*k+t)^2 ≤ (2*k+t)+4*(n-(4*k+2*t))+16*k^2 := by omega
  by_cases few : t ≤ k
  · exact hsmall n k t hk ht few hn (by omega) (by omega) outside S
  · have large : 8*k+2*t < n+4 := by
      by_contra! lo
      have surplus : n-(4*k+2*t)+4 ≤ 4*k := by omega
      exact region ⟨by omega,more_isolates_region (by omega) surplus⟩
    exact hlarge n k t hk (by omega) hn large (by omega) outside S

end OMA.R_arxiv_2512_10676_R1
