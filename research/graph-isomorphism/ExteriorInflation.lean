import ExtremalCliqueIso
import PromiseDiameter
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

namespace GraphIsoResearch.ExteriorInflation

variable {V : Type*} [Fintype V]
variable (R : SimpleGraph V) [DecidableRel R.Adj]

/-- One marked vertex for each unit of exterior degree beyond one. -/
abbrev Copies := Σ v : V, Fin (R.degree v - 1)

/-- The exterior is the complement of `R`. Each clique vertex has a
single exterior neighbor, the vertex indexing its copy. -/
def inflate : SimpleGraph (Copies R ⊕ V) where
  Adj
    | .inl c, .inl c' => c ≠ c'
    | .inl c, .inr v => c.1 = v
    | .inr v, .inl c => c.1 = v
    | .inr u, .inr v => Rᶜ.Adj u v
  symm := ⟨by rintro (c | v) (c' | v') h
              · exact h.symm
              · exact h
              · exact h
              · exact h.symm⟩
  loopless := ⟨by rintro (c | v) h
                  · exact h rfl
                  · exact h.ne rfl⟩

instance [DecidableEq V] : DecidableRel (inflate R).Adj := by
  rintro (c | v) (c' | v')
  · exact inferInstanceAs (Decidable (c ≠ c'))
  · exact inferInstanceAs (Decidable (c.1 = v'))
  · exact inferInstanceAs (Decidable (c'.1 = v))
  · exact inferInstanceAs (Decidable (Rᶜ.Adj v v'))

section Counts

theorem copies_card (positive : ∀ v, 0 < R.degree v)
    (treeCount : R.edgeFinset.card + 1 = Fintype.card V) :
    Fintype.card (Copies R) = Fintype.card V - 2 := by
  have h : (∑ v : V, (R.degree v - 1)) + Fintype.card V = 2 * R.edgeFinset.card := by
    calc
      (∑ v : V, (R.degree v - 1)) + Fintype.card V =
          ∑ v : V, ((R.degree v - 1) + 1) := by rw [Finset.sum_add_distrib]; simp
      _ = ∑ v : V, R.degree v := Finset.sum_congr rfl fun v _ => by
        have h := positive v
        omega
      _ = 2 * R.edgeFinset.card := R.sum_degrees_eq_twice_card_edges
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  omega

variable [DecidableEq V]

private theorem degree_split (x : Copies R ⊕ V) :
    (inflate R).degree x =
      Nat.card {c : Copies R // (inflate R).Adj x (.inl c)} +
      Nat.card {v : V // (inflate R).Adj x (.inr v)} := by
  have h := Nat.card_congr (Equiv.subtypeSum (p := fun y => (inflate R).Adj x y))
  rw [Nat.card_sum] at h
  change Nat.card ((inflate R).neighborSet x) = _ at h
  rw [Nat.card_eq_fintype_card, SimpleGraph.card_neighborSet_eq_degree] at h
  exact h

theorem degree_inside (c : Copies R) : (inflate R).degree (.inl c) = Fintype.card (Copies R) := by
  rw [degree_split]
  have hc : Nat.card {c' : Copies R // (inflate R).Adj (.inl c) (.inl c')} =
      Fintype.card (Copies R) - 1 := by
    rw [Nat.card_eq_fintype_card]
    rw [Fintype.card_of_subtype (Finset.univ.erase c) (fun x => by
      change x ∈ Finset.univ.erase c ↔ c ≠ x
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, ne_comm])]
    simp
  have hv : Nat.card {v : V // (inflate R).Adj (.inl c) (.inr v)} = 1 := by
    apply Nat.card_eq_one_iff_exists.mpr
    refine ⟨⟨c.1,rfl⟩, fun v => Subtype.ext ?_⟩
    exact (show c.1 = v.val from v.2).symm
  rw [hc, hv]
  have hp : 0 < Fintype.card (Copies R) := Fintype.card_pos_iff.mpr ⟨c⟩
  omega

theorem degree_outside (positive : ∀ v, 0 < R.degree v) (v : V) :
    (inflate R).degree (.inr v) = Fintype.card V - 2 := by
  rw [degree_split]
  have hc : Nat.card {c : Copies R // (inflate R).Adj (.inr v) (.inl c)} =
      R.degree v - 1 := by
    change Nat.card {c : Copies R // c.1 = v} = _
    rw [Nat.card_congr (Equiv.sigmaSubtype v), Nat.card_eq_fintype_card, Fintype.card_fin]
  have hv : Nat.card {w : V // (inflate R).Adj (.inr v) (.inr w)} =
      Fintype.card V - 1 - R.degree v := by
    change Nat.card (Rᶜ.neighborSet v) = _
    rw [Nat.card_eq_fintype_card, SimpleGraph.card_neighborSet_eq_degree, R.degree_compl]
  rw [hc,hv]
  have hb := R.degree_lt_card_verts v
  have hp := positive v
  omega

theorem regular (positive : ∀ v, 0 < R.degree v)
    (treeCount : R.edgeFinset.card + 1 = Fintype.card V) (x : Copies R ⊕ V) :
    (inflate R).degree x = Fintype.card V - 2 := by
  cases x with
  | inl c => rw [degree_inside, copies_card R positive treeCount]
  | inr v => exact degree_outside R positive v

omit [DecidableEq V] in
theorem order (positive : ∀ v, 0 < R.degree v)
    (treeCount : R.edgeFinset.card + 1 = Fintype.card V) :
    Fintype.card (Copies R ⊕ V) = 2 * (Fintype.card V - 1) := by
  rw [Fintype.card_sum, copies_card R positive treeCount]
  have h : 2 ≤ Fintype.card V := by
    have he : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    let v := he.some
    have h₁ := positive v
    have h₂ := R.degree_lt_card_verts v
    omega
  omega

end Counts

/-- The exterior induces the complement exactly. -/
theorem outside_eq : ExtremalCliqueIso.outside (inflate R) = Rᶜ := rfl

/-- Connectivity of the exterior is sufficient for connectivity of the inflation. -/
theorem connected_of_compl_connected (hc : Rᶜ.Connected) : (inflate R).Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable] at hc ⊢
  obtain ⟨r, hr⟩ := hc
  let lift : Rᶜ →g inflate R := ⟨Sum.inr, fun h => h⟩
  refine ⟨.inr r, ?_⟩
  rintro (c | v)
  · obtain ⟨p⟩ := hr c.1
    have edge : (inflate R).Adj (.inr c.1) (.inl c) := rfl
    exact ⟨(p.map lift).concat edge⟩
  · obtain ⟨p⟩ := hr v
    exact ⟨p.map lift⟩

/-- When the exterior is connected in the inflated graph, these instances meet
the degree and walk-length portions of the half-regular promise. -/
theorem short_walks [DecidableEq V] (positive : ∀ v, 0 < R.degree v)
    (treeCount : R.edgeFinset.card + 1 = Fintype.card V) (hc : Rᶜ.Connected)
    (x y : Copies R ⊕ V) :
    ∃ p : (inflate R).Walk x y, p.length ≤ 3 := by
  apply PromiseDiameter.walk_le_three _ (connected_of_compl_connected R hc) _ x y
  intro u
  rw [Nat.card_eq_fintype_card, SimpleGraph.card_neighborSet_eq_degree,
    regular R positive treeCount, order R positive treeCount]
  have he : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  let v := he.some
  have h₁ := positive v
  have h₂ := R.degree_lt_card_verts v
  omega

section Isomorphism

variable {W : Type*} [Fintype W]
variable (S : SimpleGraph W) [DecidableRel S.Adj]

private def copyIso (e : R ≃g S) : Copies R ≃ Copies S := by
  refine Equiv.sigmaCongr e.toEquiv (fun v => finCongr (congrArg (fun n => n-1) ?_))
  rw [← SimpleGraph.card_neighborSet_eq_degree, ← SimpleGraph.card_neighborSet_eq_degree]
  exact Fintype.card_congr (e.toEquiv.subtypeEquiv (fun _ => e.map_rel_iff.symm))

/-- An isomorphism of exteriors lifts while respecting the marks. -/
def mapIso (e : R ≃g S) : inflate R ≃g inflate S where
  toEquiv := (copyIso R S e).sumCongr e.toEquiv
  map_rel_iff' := by
    rintro (a | u) (b | v)
    · exact (copyIso R S e).injective.ne_iff
    · change e a.1 = e v ↔ a.1 = v
      exact e.injective.eq_iff
    · change e b.1 = e u ↔ b.1 = u
      exact e.injective.eq_iff
    · change Sᶜ.Adj (e u) (e v) ↔ Rᶜ.Adj u v
      rw [SimpleGraph.compl_adj, SimpleGraph.compl_adj, e.injective.ne_iff, e.map_rel_iff]

/-- Recover exterior isomorphism exactly when isomorphisms respect the marked
partition and its specified exterior bijection. -/
theorem marked_iso_iff :
    Nonempty (R ≃g S) ↔ ∃ e : V ≃ W, CliqueIncidence.Extends (inflate R) (inflate S) e := by
  constructor
  · rintro ⟨e⟩
    exact ⟨e.toEquiv, copyIso R S e, mapIso R S e, rfl⟩
  · rintro ⟨e, f, iso, he⟩
    refine ⟨⟨e, fun {u v} => ?_⟩⟩
    have h := iso.map_rel_iff (a := Sum.inr u) (b := Sum.inr v)
    change (inflate S).Adj (iso.toEquiv (.inr u)) (iso.toEquiv (.inr v)) ↔ _ at h
    rw [he] at h
    change Sᶜ.Adj (e u) (e v) ↔ Rᶜ.Adj u v at h
    by_cases eq : u = v
    · subst v
      simp
    · have ne : e u ≠ e v := fun h => eq (e.injective h)
      rw [SimpleGraph.compl_adj, SimpleGraph.compl_adj] at h
      exact not_iff_not.mp ⟨fun hp => (h.mp ⟨ne,hp⟩).2, fun hp => (h.mpr ⟨eq,hp⟩).2⟩

end Isomorphism

end GraphIsoResearch.ExteriorInflation
