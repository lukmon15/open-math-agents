import DiameterTwoRecovery

namespace GraphIsoResearch.PrimeModules

variable {I J : Type*} {V : I → Type*} {W : J → Type*}

/-- Replace each quotient vertex by a graph, using complete joins for quotient edges. -/
def substitute (Q : SimpleGraph I) (G : ∀ i, SimpleGraph (V i)) :
    SimpleGraph (Σ i, V i) where
  Adj x y := Q.Adj x.1 y.1 ∨ ∃ h : x.1 = y.1, (G y.1).Adj (h ▸ x.2) y.2
  symm := ⟨by
    rintro ⟨i, x⟩ ⟨j, y⟩ (h | ⟨hij, h⟩)
    · exact Or.inl h.symm
    · change i = j at hij
      subst j
      exact Or.inr ⟨rfl, h.symm⟩⟩
  loopless := ⟨by
    rintro ⟨i, x⟩ (h | ⟨h, hx⟩)
    · exact h.ne rfl
    · exact hx.ne rfl⟩

/-- An isomorphism of quotient graphs lifts if it matches the isomorphism
types of the substituted graphs. -/
def substituteIso {Q : SimpleGraph I} {R : SimpleGraph J}
    {G : ∀ i, SimpleGraph (V i)} {H : ∀ j, SimpleGraph (W j)}
    (e : Q ≃g R) (f : ∀ i, G i ≃g H (e i)) : substitute Q G ≃g substitute R H := by
  refine ⟨Equiv.sigmaCongr e.toEquiv (fun i => (f i).toEquiv), ?_⟩
  rintro ⟨i, x⟩ ⟨j, y⟩
  change (R.Adj (e i) (e j) ∨ ∃ h : e i = e j, (H (e j)).Adj (h ▸ f i x) (f j y)) ↔
    (Q.Adj i j ∨ ∃ h : i = j, (G j).Adj (h ▸ x) y)
  rw [e.map_adj_iff]
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨h, hx⟩
    have hij := e.injective h
    subst j
    exact ⟨rfl, (f i).map_adj_iff.mp hx⟩
  · rintro ⟨rfl, hx⟩
    exact ⟨rfl, (f i).map_adj_iff.mpr hx⟩

section Switched

open DiameterTwoSwitch LiftOverlap

variable {n : ℕ} (S : SimpleGraph (Fin n))

/-- A module is a vertex subset seen uniformly by each outside vertex. -/
def IsModule {U : Type*} (G : SimpleGraph U) (M : Set U) : Prop :=
  ∀ ⦃x y z⦄, x ∈ M → y ∈ M → z ∉ M → (G.Adj x z ↔ G.Adj y z)

private def mate (x : Vertex n) : Vertex n := (x.1, !x.2)

private theorem mate_adj (x : Vertex n) : (switched S).Adj x (mate x) := by
  exact Or.inl ⟨rfl, by change x.2 ≠ !x.2; cases x.2 <;> decide⟩

private theorem exists_third (a : Bool) (t : Tag) :
    ∃ r : Tag, r ≠ t ∧ r ≠ partner a t := by
  obtain ⟨x, y⟩ := t
  exact ⟨partner (!a) (x, y), partner_ne _ _, by
    cases a <;> exact partner_distinct (by decide) _⟩

private theorem monochromatic_subsingleton {M : Set (Vertex n)}
    (hm : IsModule (switched S) M) (a : Bool)
    (hs : ∀ x ∈ M, x.2 = a) : M.Subsingleton := by
  have sameOriginal {u v : Vertex n} (hu : u ∈ M) (hv : v ∈ M)
      (horig : u.1.1 = v.1.1) : u = v := by
    have hout : mate u ∉ M := by
      intro h
      have he := hs _ h
      have he' := hs _ hu
      exact (mate_adj S u).elim (fun h => h.2 (he.trans he'.symm).symm)
        (fun h => h.1 rfl)
    have h := (hm hu hv hout).mp (mate_adj S u)
    rcases h with ⟨he, _⟩ | ⟨_, he, _⟩
    · exact (Prod.ext (show v.1 = u.1 from he) (hs _ hv |>.trans (hs _ hu).symm)).symm
    · have hcross : v.2 ≠ (mate u).2 := by
        rw [hs _ hv, ← hs _ hu]
        change u.2 ≠ !u.2
        cases u.2 <;> decide
      have hp := he.mp hcross
      change S.Adj v.1.1 u.1.1 at hp
      rw [horig] at hp
      exact (hp.ne rfl).elim
  intro u hu v hv
  by_contra hne
  have horig : u.1.1 ≠ v.1.1 := fun h => hne (sameOriginal hu hv h)
  have hout : mate u ∉ M := by
    intro h
    have he : (!u.2) = u.2 := (hs _ h).trans (hs _ hu).symm
    have hn (b : Bool) : (!b) ≠ b := by cases b <;> decide
    exact hn _ he
  have huv : S.Adj v.1.1 u.1.1 := by
    have h := (hm hu hv hout).mp (mate_adj S u)
    rcases h with ⟨he, _⟩ | ⟨_, he, _⟩
    · exact (horig (congrArg Prod.fst he).symm).elim
    · apply he.mp
      rw [hs _ hv, ← hs _ hu]
      change u.2 ≠ !u.2
      cases u.2 <;> decide
  obtain ⟨r, hru, hrd⟩ := exists_third u.2 u.1.2
  let z : Vertex n := ((u.1.1, r), u.2)
  have hb : u.1 ≠ z.1 := fun h => hru (congrArg Prod.snd h).symm
  have hzout : z ∉ M := fun h => hb (congrArg Prod.fst (sameOriginal hu h rfl))
  have huz : (switched S).Adj u z :=
    Or.inr ⟨hb, iff_of_false (not_not_intro rfl) (fun h => h.ne rfl),
      fun h => hrd (congrArg Prod.snd h.2).symm⟩
  have hvz := (hm hu hv hzout).mp huz
  rcases hvz with ⟨he, _⟩ | ⟨_, he, _⟩
  · exact horig (congrArg Prod.fst he).symm
  · exact (he.mpr huv) ((hs _ hv).trans (hs _ hu).symm)

private theorem exists_outside_neighbor {U : Type*} (G : SimpleGraph U) (M : Set U)
    {x z : U} (p : G.Walk x z) (hx : x ∈ M) (hz : z ∉ M) :
    ∃ u ∈ M, ∃ v ∉ M, G.Adj u v := by
  induction p with
  | nil => exact (hz hx).elim
  | cons h p ih =>
    rename_i a b c
    by_cases hb : b ∈ M
    · exact ih hb hz
    · exact ⟨a, hx, b, hb, h⟩

variable [DecidableRel S.Adj]

private theorem opposite_neighbors_card {d : ℕ} (bound : ∀ x, S.degree x ≤ d)
    (u : Vertex n) (b : Bool) (hb : u.2 ≠ b) (F : Finset (Vertex n))
    (hf : ∀ v ∈ F, v.2 = b ∧ (switched S).Adj u v) :
    F.card ≤ 4 * d + 1 := by
  let B : Finset (Clone n) :=
    insert u.1 ((S.neighborFinset u.1.1).product (Finset.univ : Finset Tag))
  have hc : B.card ≤ 4*d+1 := by
    apply (Finset.card_insert_le _ _).trans
    change ((S.neighborFinset u.1.1) ×ˢ (Finset.univ : Finset Tag)).card + 1 ≤ _
    rw [Finset.card_product, SimpleGraph.card_neighborFinset_eq_degree]
    have ht : (Finset.univ : Finset Tag).card = 4 := by decide
    rw [ht]
    have h := bound u.1.1
    omega
  refine (Finset.card_le_card_of_injOn Prod.fst ?_ ?_ : F.card ≤ B.card).trans hc
  · intro v hv
    obtain ⟨hvs, h⟩ := hf _ hv
    rcases h with ⟨he, _⟩ | ⟨_, he, _⟩
    · exact Finset.mem_insert.mpr (Or.inl he.symm)
    · exact Finset.mem_insert_of_mem
        (Finset.mem_product.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr
          (he.mp (fun h => hb (h.trans hvs))), Finset.mem_univ _⟩)
  · intro u hu v hv h
    exact Prod.ext h ((hf _ hu).1.trans (hf _ hv).1.symm)

private theorem mate_inj : Function.Injective (mate : Vertex n → Vertex n) := by
  rintro ⟨u,a⟩ ⟨v,b⟩ h
  have h1 : u = v := congrArg Prod.fst h
  have h2 : (!a) = !b := congrArg Prod.snd h
  have h3 : a = b := by cases a <;> cases b <;> simp_all
  exact Prod.ext h1 h3

private theorem cross_module_size {d : ℕ} (bound : ∀ x, S.degree x ≤ d)
    (large : 8*d+4 < 4*n) (F : Finset (Vertex n))
    (hm : IsModule (switched S) (F : Set (Vertex n)))
    (hne : F.Nonempty) (hproper : ∃ z, z ∉ F) : F.card ≤ 8*d+2 := by
  classical
  let sheet (a : Bool) := F.filter (fun x => x.2 = a)
  have hcard : (sheet false).card + (sheet true).card = F.card := by
    have h := F.card_filter_add_card_filter_not (fun x : Vertex n => x.2 = false)
    convert h using 2
    simp [sheet]
  have member {a : Bool} {x : Vertex n} : x ∈ sheet a ↔ x ∈ F ∧ x.2 = a :=
    Finset.mem_filter
  have opp {a : Bool} (u : Vertex n) (hu : u ∈ F) (v : Vertex n) (hv : v ∉ F)
      (hadj : (switched S).Adj u v) (hb : v.2 ≠ a) : (sheet a).card ≤ 4*d+1 :=
    opposite_neighbors_card S bound v a hb _ fun x hx =>
      ⟨(member.mp hx).2, ((hm hu (member.mp hx).1 hv).mp hadj).symm⟩
  suffices big : ∀ (a : Bool), (sheet (!a)).card ≤ (sheet a).card →
      (sheet a).card ≤ 4*d+1 by
    by_cases h : (sheet false).card ≤ (sheet true).card
    · have h' := big true h
      omega
    · have h' := big false (by change (sheet true).card ≤ (sheet false).card; omega)
      omega
  intro a ha
  by_cases hex : ∃ u ∈ sheet a, mate u ∉ F
  · obtain ⟨u, hu, hx⟩ := hex
    have ha' : (mate u).2 ≠ a := by
      change (!u.2) ≠ a
      rw [(member.mp hu).2]
      cases a <;> decide
    exact opp u (member.mp hu).1 (mate u) hx (mate_adj S u) ha'
  have hle : (sheet a).card ≤ (sheet (!a)).card := by
    apply Finset.card_le_card_of_injOn mate _ (fun _ _ _ _ h => mate_inj h)
    intro x hx
    exact member.mpr ⟨by by_contra hh; exact hex ⟨x, hx, hh⟩,
      show (!x.2) = !a from congrArg Bool.not (member.mp hx).2⟩
  obtain ⟨x, hx⟩ := hne
  obtain ⟨z, hz⟩ := hproper
  obtain ⟨p, _⟩ := walk_length_le_two S bound large x z
  obtain ⟨u, hu, v, hv, huv⟩ := exists_outside_neighbor (switched S) (F : Set _) p hx hz
  by_cases hv' : v.2 = a
  · have h := opp u hu v hv huv (show v.2 ≠ !a from by rw [hv']; cases a <;> decide)
    omega
  · exact opp u hu v hv huv hv'

/-- Sufficiently sparse switched lifts have no proper nonsingleton modules. -/
theorem switched_prime {d : ℕ} (bound : ∀ x, S.degree x ≤ d)
    (large : 16*d+4 < 4*n) {M : Set (Vertex n)}
    (hm : IsModule (switched S) M) (hproper : M ≠ Set.univ) : M.Subsingleton := by
  classical
  by_cases hmono : ∃ a : Bool, ∀ u ∈ M, u.2 = a
  · obtain ⟨a, ha⟩ := hmono
    exact monochromatic_subsingleton S hm a ha
  exfalso
  push Not at hmono
  obtain ⟨⟨x,a⟩, hx, ha⟩ := hmono true
  obtain ⟨⟨y,b⟩, hy, hb⟩ := hmono false
  have hab : a ≠ b := by cases a <;> cases b <;> simp_all
  let F := M.toFinset
  have hF : (F : Set _) = M := Set.coe_toFinset M
  have hf : F.card ≤ 8*d+2 := by
    apply cross_module_size S bound (by omega) F
    · rwa [hF]
    · exact ⟨(x,a), Set.mem_toFinset.mpr hx⟩
    · by_contra! hh
      exact hproper (Set.eq_univ_iff_forall.mpr (fun u => Set.mem_toFinset.mp (hh u)))
  let N := (switched S).neighborFinset (x,a)
  have hsub : N \ F ⊆ overlap (switched S) (x,a) (y,b) := by
    intro z hz
    obtain ⟨hn, hnF⟩ := Finset.mem_sdiff.mp hz
    have h := (SimpleGraph.mem_neighborFinset _ _ _).mp hn
    exact (mem_overlap _).mpr ⟨h, (hm hx hy
      (fun h => hnF (Set.mem_toFinset.mpr h))).mp h⟩
  have hc := (Finset.card_le_card hsub).trans
    (DiameterTwoRecovery.opposite_sheet_bound S bound x y hab)
  have hs := Finset.card_sdiff_add_card_inter N F
  have hle : (N ∩ F).card ≤ (F.erase (x,a)).card := by
    apply Finset.card_le_card
    intro z hz
    obtain ⟨hn, hz⟩ := Finset.mem_inter.mp hz
    exact Finset.mem_erase.mpr ⟨((SimpleGraph.mem_neighborFinset _ _ _).mp hn).ne.symm, hz⟩
  rw [Finset.card_erase_of_mem (Set.mem_toFinset.mpr hx : (x,a) ∈ F)] at hle
  change (N ∩ F).card ≤ F.card - 1 at hle
  have hd : N.card = 4*n-1 := by
    exact (SimpleGraph.card_neighborFinset_eq_degree _ _).trans (degree S _)
  have hp : 0 < F.card := Finset.card_pos.mpr ⟨(x,a), Set.mem_toFinset.mpr hx⟩
  omega

end Switched

end GraphIsoResearch.PrimeModules
