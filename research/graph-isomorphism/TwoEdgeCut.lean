import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Tactic

/-! Canonical form for a two-edge cut in a half-order regular graph. -/

namespace GraphIsoResearch.TwoEdgeCut

open SimpleGraph Finset

variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
variable (G : SimpleGraph (A ⊕ B)) [DecidableRel G.Adj]

def across : Finset (A × B) := univ.filter fun p => G.Adj (.inl p.1) (.inr p.2)

def internal (a : A) : Finset A := univ.filter fun a' => G.Adj (.inl a) (.inl a')
def external (a : A) : Finset B := univ.filter fun b => G.Adj (.inl a) (.inr b)

omit [DecidableEq A] [DecidableEq B] in
private theorem degree_left (a : A) :
    G.degree (.inl a) = (internal G a).card + (external G a).card := by
  let h := Nat.card_congr (Equiv.subtypeSum (p := fun x => G.Adj (.inl a) x))
  rw [Nat.card_sum] at h
  change Nat.card (G.neighborSet (.inl a)) =
    Nat.card {a' : A // G.Adj (.inl a) (.inl a')} +
      Nat.card {b : B // G.Adj (.inl a) (.inr b)} at h
  rw [Nat.card_eq_fintype_card, G.card_neighborSet_eq_degree,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at h
  rw [Fintype.card_of_subtype (internal G a) (by simp [internal]),
    Fintype.card_of_subtype (external G a) (by simp [external])] at h
  exact h

omit [Fintype B] [DecidableEq B] in
private theorem internal_sub (a : A) : internal G a ⊆ (univ : Finset A).erase a := by
  intro x hx
  simp only [internal, Finset.mem_filter, Finset.mem_univ, true_and] at hx
  exact Finset.mem_erase.mpr ⟨fun eq => hx.ne (congrArg Sum.inl eq.symm), Finset.mem_univ _⟩

omit [Fintype B] [DecidableEq B] in
private theorem internal_bound (a : A) : (internal G a).card + 1 ≤ Fintype.card A := by
  have h := Finset.card_le_card (internal_sub G a)
  rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ] at h
  have hp := Fintype.card_pos_iff.mpr (show Nonempty A from ⟨a⟩)
  omega

omit [DecidableEq A] [DecidableEq B] in
private theorem sum_external : (∑ a : A, (external G a).card) = (across G).card := by
  simp only [external, across, Finset.card_filter, Fintype.sum_prod_type]

omit [DecidableEq B] in
/-- A nonempty side cannot have at most d vertices. -/
private theorem card_left_ge {d : ℕ} (large : 3 ≤ d) (reg : ∀ v, G.degree v = d)
    [Nonempty A] (cut : (across G).card = 2) : d+1 ≤ Fintype.card A := by
  let a := Fintype.card A
  by_contra small
  have hp : 0 < a := Fintype.card_pos
  have ha : a ≤ d := by omega
  have lower (u : A) : d+1-a ≤ (external G u).card := by
    have h := internal_bound G u
    have hd := degree_left G u
    rw [reg] at hd
    omega
  have sum : a * (d+1-a) ≤ 2 := by
    rw [← cut, ← sum_external G]
    simpa [a] using (Finset.sum_le_sum fun u (_ : u ∈ (univ : Finset A)) => lower u)
  have hd : d+1-a = (d-a)+1 := by omega
  rw [hd, Nat.mul_add, Nat.mul_one] at sum
  have hh : d-a ≤ a*(d-a) := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right (d-a) hp
  omega

/-- The graph induced on one side misses precisely the edge joining its two
cross-edge endpoints. -/
private theorem side_structure {d : ℕ} {a a' : A} {b b' : B}
    (reg : ∀ v, G.degree v = d) (size : Fintype.card A = d+1)
    (cross : ∀ x y, G.Adj (.inl x) (.inr y) ↔
      (x = a ∧ y = b) ∨ (x = a' ∧ y = b')) :
    a ≠ a' ∧ (∀ x y, G.Adj (.inl x) (.inl y) ↔
      x ≠ y ∧ ¬ ((x = a ∧ y = a') ∨ (x = a' ∧ y = a))) := by
  have hd (x : A) := (reg (.inl x)).symm.trans (degree_left G x)
  have extZero (x : A) (ha : x ≠ a) (ha' : x ≠ a') : external G x = ∅ := by
    ext y
    simp [external, cross, ha, ha']
  have complete (x y : A) (ha : x ≠ a) (ha' : x ≠ a') (hne : x ≠ y) :
      G.Adj (.inl x) (.inl y) := by
    have hcard := hd x
    rw [extZero x ha ha', Finset.card_empty, Nat.add_zero] at hcard
    have equal : internal G x = (univ : Finset A).erase x := by
      apply Finset.eq_of_subset_of_card_le (internal_sub G x)
      simp [Finset.card_erase_of_mem (Finset.mem_univ x), size, ← hcard]
    have mem : y ∈ internal G x := by rw [equal]; simp [hne.symm]
    simpa [internal] using mem
  have wouldFill (x : A) (h : ∀ y, x ≠ y → G.Adj (.inl x) (.inl y)) :
      (internal G x).card = d := by
    have equal : internal G x = (univ : Finset A).erase x := by
      apply Finset.Subset.antisymm (internal_sub G x)
      intro y hy
      have ne := (Finset.mem_erase.mp hy).1
      simpa [internal] using h y ne.symm
    rw [equal, Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, size]
    omega
  have extpos : 0 < (external G a).card := by
    apply Finset.card_pos.mpr
    exact ⟨b, by simp [external, cross]⟩
  have separate : a ≠ a' := by
    intro h
    subst a'
    have hfill := wouldFill a (fun y ne => (complete y a ne.symm ne.symm ne.symm).symm)
    have hcount := hd a
    omega
  have miss : ¬ G.Adj (.inl a) (.inl a') := by
    intro adj
    have hfill := wouldFill a (fun y ne => by
      by_cases eq : y = a'
      · rwa [eq]
      · exact (complete y a ne.symm eq ne.symm).symm)
    have hcount := hd a
    omega
  refine ⟨separate, fun x y => ?_⟩
  constructor
  · intro adj
    refine ⟨fun eq => adj.ne (congrArg Sum.inl eq), ?_⟩
    rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
    · exact miss adj
    · exact miss adj.symm
  · rintro ⟨ne, notPair⟩
    by_cases hx : x = a
    · subst x
      have ny : y ≠ a' := fun eq => notPair (Or.inl ⟨rfl,eq⟩)
      exact (complete y a ne.symm ny ne.symm).symm
    · by_cases hx' : x = a'
      · subst x
        have ny : y ≠ a := fun eq => notPair (Or.inr ⟨rfl,eq⟩)
        exact (complete y a' ny ne.symm ne.symm).symm
      · exact complete x y hx hx' ne

private def swapped : SimpleGraph (B ⊕ A) := G.comap (Equiv.sumComm B A)

private instance swapped_dec : DecidableRel (swapped G).Adj :=
  fun a b => inferInstanceAs (Decidable (G.Adj (Equiv.sumComm B A a) (Equiv.sumComm B A b)))

omit [DecidableEq A] [DecidableEq B] in
private theorem swapped_regular {d : ℕ} (reg : ∀ v, G.degree v = d)
    (x : B ⊕ A) : (swapped G).degree x = d := by
  let f : swapped G ≃g G := SimpleGraph.Iso.comap _ _
  rw [← SimpleGraph.card_neighborSet_eq_degree, ← reg (f x),
    ← SimpleGraph.card_neighborSet_eq_degree]
  exact Fintype.card_congr (f.mapNeighborSet x)

omit [DecidableEq A] [DecidableEq B] in
private theorem swapped_card : (across (swapped G)).card = (across G).card := by
  have eq : across (swapped G) = (across G).map (Equiv.prodComm A B).toEmbedding := by
    ext p
    obtain ⟨b,a⟩ := p
    simp only [across, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    constructor
    · intro h
      exact ⟨(a,b), h.symm, rfl⟩
    · rintro ⟨⟨c,d⟩, h, same⟩
      change (d,c) = (b,a) at same
      cases same
      exact h.symm
  rw [eq, Finset.card_map]

/-- Two cliques miss one internal edge each, and those four endpoints are
joined across the partition by the indicated matching. -/
def model (T : Type*) (u v : T) : SimpleGraph (T ⊕ T) where
  Adj x y :=
    match x, y with
    | .inl a, .inl b | .inr a, .inr b => a ≠ b ∧ ¬ ((a = u ∧ b = v) ∨ (a = v ∧ b = u))
    | .inl a, .inr b | .inr a, .inl b => (a = u ∧ b = u) ∨ (a = v ∧ b = v)
  symm := ⟨by intro x y h; cases x <;> cases y <;> simp_all [ne_comm, and_comm, or_comm]⟩
  loopless := ⟨by intro x; cases x <;> simp⟩

private noncomputable def markedEquiv {U T : Type*} [Fintype U] [Fintype T]
    [DecidableEq U] {x y : U} (ne : x ≠ y) {u v : T} (nt : u ≠ v)
    (card : Fintype.card U = Fintype.card T) :
    {e : U ≃ T // e x = u ∧ e y = v} := by
  let f := (Fintype.equivOfCardEq card).setValue x u
  have hx : f x = u := Equiv.setValue_eq _ _ _
  have hn : x ≠ f.symm v := by
    intro eq
    apply nt
    rw [← hx, eq, f.apply_symm_apply]
  refine ⟨f.setValue y v, ?_, Equiv.setValue_eq _ _ _⟩
  change f (Equiv.swap y (f.symm v) x) = u
  rw [Equiv.swap_apply_of_ne_of_ne ne hn]
  exact hx

/-- On either side of a two-edge cut, all but one internal edge are present,
and the crossing edges uniquely specify the corresponding endpoints. -/
theorem canonical [Nonempty A] [Nonempty B] {d : ℕ} (large : 3 ≤ d)
    (reg : ∀ v, G.degree v = d) (order : Fintype.card (A ⊕ B) = 2*(d+1))
    (cut : (across G).card = 2) :
    Nonempty (G ≃g model (Fin (d+1)) ⟨0, by omega⟩ ⟨1, by omega⟩) := by
  have al := card_left_ge G large reg cut
  have bl := card_left_ge (swapped G) large (swapped_regular G reg)
    ((swapped_card G).trans cut)
  rw [Fintype.card_sum] at order
  have ha : Fintype.card A = d+1 := by omega
  have hb : Fintype.card B = d+1 := by omega
  obtain ⟨⟨a,b⟩,⟨a',b'⟩,_,pair⟩ := Finset.card_eq_two.mp cut
  have cross (x : A) (y : B) : G.Adj (.inl x) (.inr y) ↔
      (x=a ∧ y=b) ∨ (x=a' ∧ y=b') := by
    have he := Finset.ext_iff.mp pair (x,y)
    simpa [across] using he
  have cross' (y : B) (x : A) : (swapped G).Adj (.inl y) (.inr x) ↔
      (y=b ∧ x=a) ∨ (y=b' ∧ x=a') := by
    change G.Adj (.inr y) (.inl x) ↔ _
    rw [G.adj_comm, cross, and_comm (a := x = a), and_comm (a := x = a')]
  obtain ⟨an,left⟩ := side_structure G reg ha cross
  obtain ⟨bn,right⟩ := side_structure (swapped G) (swapped_regular G reg) hb cross'
  let u : Fin (d+1) := ⟨0, by omega⟩
  let v : Fin (d+1) := ⟨1, by omega⟩
  have uv : u ≠ v := by
    intro eq
    have h := congrArg Fin.val eq
    exact Nat.zero_ne_one h
  obtain ⟨e, eu, ev⟩ := markedEquiv an (u := u) (v := v) uv (by simpa using ha)
  obtain ⟨f, fu, fv⟩ := markedEquiv bn (u := u) (v := v) uv (by simpa using hb)
  have eu' (x : A) : e x = u ↔ x = a := by rw [← eu, e.injective.eq_iff]
  have ev' (x : A) : e x = v ↔ x = a' := by rw [← ev, e.injective.eq_iff]
  have fu' (y : B) : f y = u ↔ y = b := by rw [← fu, f.injective.eq_iff]
  have fv' (y : B) : f y = v ↔ y = b' := by rw [← fv, f.injective.eq_iff]
  refine ⟨⟨e.sumCongr f, ?_⟩⟩
  rintro (x | y) (x' | y')
  · change (e x ≠ e x' ∧ ¬ ((e x = u ∧ e x' = v) ∨ (e x = v ∧ e x' = u))) ↔ _
    simp only [left, eu', ev', e.injective.ne_iff]
  · change ((e x = u ∧ f y' = u) ∨ (e x = v ∧ f y' = v)) ↔ _
    simp only [cross, eu', ev', fu', fv']
  · change ((f y = u ∧ e x' = u) ∨ (f y = v ∧ e x' = v)) ↔ _
    rw [G.adj_comm, cross]
    simp only [eu', ev', fu', fv', and_comm]
  · change (f y ≠ f y' ∧ ¬ ((f y = u ∧ f y' = v) ∨ (f y = v ∧ f y' = u))) ↔
      (swapped G).Adj (.inl y) (.inl y')
    simp only [right, fu', fv', f.injective.ne_iff]

section Unmarked

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

private def splitAt (P : SimpleGraph V) (C : Finset V) :
    SimpleGraph ({x // x ∈ C} ⊕ {y // y ∉ C}) :=
  P.comap (Equiv.sumCompl (fun v => v ∈ C))

private instance splitAtDecidable (P : SimpleGraph V) (C : Finset V) [DecidableRel P.Adj] :
    DecidableRel (splitAt P C).Adj := fun u v =>
  inferInstanceAs (Decidable (P.Adj ((Equiv.sumCompl (fun w => w ∈ C)) u)
    ((Equiv.sumCompl (fun w => w ∈ C)) v)))

/-- A cut in the original graph, with each crossing edge counted once. -/
def cutEdges (P : SimpleGraph V) [DecidableRel P.Adj] (C : Finset V) :
    Finset ({x // x ∈ C} × {y // y ∉ C}) :=
  across (splitAt P C)

theorem canonical_cut (P : SimpleGraph V) [DecidableRel P.Adj] (C : Finset V)
    {d : ℕ} (large : 3 ≤ d) (reg : ∀ v, P.degree v = d)
    (order : Fintype.card V = 2*(d+1)) (cut : (cutEdges P C).card = 2) :
    Nonempty (P ≃g model (Fin (d+1)) ⟨0, by omega⟩ ⟨1, by omega⟩) := by
  let X := {v : V // v ∈ C}
  let Y := {v : V // v ∉ C}
  let e : X ⊕ Y ≃ V := Equiv.sumCompl (fun v => v ∈ C)
  let P' := splitAt P C
  let f : P' ≃g P := SimpleGraph.Iso.comap e P
  have nonempty : (cutEdges P C).Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨p, _⟩ := nonempty
  have : Nonempty X := ⟨p.1⟩
  have : Nonempty Y := ⟨p.2⟩
  have sr (x : X ⊕ Y) : P'.degree x = d := by
    rw [← SimpleGraph.card_neighborSet_eq_degree, ← reg (f x),
      ← SimpleGraph.card_neighborSet_eq_degree]
    exact Fintype.card_congr (f.mapNeighborSet x)
  obtain ⟨iso⟩ := canonical P' large sr ((Fintype.card_congr e).trans order) cut
  exact ⟨f.symm.trans iso⟩

/-- Within the two-edge-cut subclass, order is a complete invariant. -/
theorem iso_iff_order (P : SimpleGraph V) [DecidableRel P.Adj]
    (Q : SimpleGraph W) [DecidableRel Q.Adj] (C : Finset V) (D : Finset W)
    {d e : ℕ} (ld : 3 ≤ d) (le : 3 ≤ e) (rp : ∀ v, P.degree v = d)
    (rq : ∀ w, Q.degree w = e) (op : Fintype.card V = 2*(d+1))
    (oq : Fintype.card W = 2*(e+1)) (cp : (cutEdges P C).card = 2)
    (cq : (cutEdges Q D).card = 2) :
    Nonempty (P ≃g Q) ↔ Fintype.card V = Fintype.card W := by
  constructor
  · exact fun ⟨iso⟩ => iso.card_eq
  · intro equal
    have de : d = e := by omega
    subst e
    obtain ⟨p⟩ := canonical_cut P C ld rp op cp
    obtain ⟨q⟩ := canonical_cut Q D le rq oq cq
    exact ⟨p.trans q.symm⟩

end Unmarked

end GraphIsoResearch.TwoEdgeCut
