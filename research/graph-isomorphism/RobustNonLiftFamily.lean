import RobustNonLift
import LiftConnectivity
import LiftAntipodes
import Mathlib.Tactic

namespace GraphIsoResearch.RobustNonLiftFamily
open OMA.S_wpc_graph_isomorphism_in_p
open RootWalkSearch RobustNonLift LiftOverlap LiftGeometry BoundedSignPromise LiftConnectivity

abbrev V (t : ℕ) := Fin 8 × Fin t

def blowup (t : ℕ) : SimpleGraph (V t) where
  Adj x y := x ≠ y ∧ (x.1 = y.1 ∨ example8.Adj x.1 y.1)
  symm.symm := by intro x y h; exact ⟨h.1.symm, h.2.elim (fun e => Or.inl e.symm) (fun e => Or.inr e.symm)⟩
  loopless.irrefl := by intro x h; exact h.1 rfl

instance blowupDecidable (t : ℕ) : DecidableRel (blowup t).Adj := by
  intro x y
  exact inferInstanceAs (Decidable (x ≠ y ∧ (x.1 = y.1 ∨ example8.Adj x.1 y.1)))

def number (t : ℕ) : V t ≃ Fin (8*t) := finProdFinEquiv

def family (t : ℕ) : FiniteGraph := ⟨8*t, (blowup t).comap (number t).symm⟩

def numbered (t : ℕ) : (family t).graph ≃g blowup t := SimpleGraph.Iso.comap _ _

/-- A closed blowup neighborhood consists of four complete base fibers. -/
theorem closed_card (t : ℕ) (x : V t) :
    (LiftAntipodes.closedNeighbors (blowup t) x).card = 4*t := by
  classical
  have eq : LiftAntipodes.closedNeighbors (blowup t) x =
      (LiftAntipodes.closedNeighbors example8 x.1).product Finset.univ := by
    ext y
    simp only [Finset.product_eq_sprod, LiftAntipodes.mem_closedNeighbors, Finset.mem_product, Finset.mem_univ, and_true]
    change (y = x ∨ (x ≠ y ∧ (x.1 = y.1 ∨ example8.Adj x.1 y.1))) ↔
      (y.1 = x.1 ∨ example8.Adj x.1 y.1)
    by_cases h : x = y
    · subst y; simp
    · simp [h, Ne.symm h, eq_comm]
  rw [eq, Finset.product_eq_sprod, Finset.card_product, LiftAntipodes.closed_card, example8_regular, Finset.card_univ,
    Fintype.card_fin]

theorem degree (t : ℕ) (x : V t) : 2*((blowup t).degree x+1) = 8*t := by
  have h := closed_card t x
  rw [LiftAntipodes.closed_card] at h
  omega

/-- Every fiber survives deletion of fewer than t vertices. -/
theorem fiber_survives (t : ℕ) (D : Finset (V t)) (small : D.card < t) (u : Fin 8) :
    ∃ i : Fin t, (u,i) ∉ D := by
  by_contra hn
  have all : ∀ i : Fin t, (u,i) ∈ D := by simpa using hn
  have h : (Finset.univ.image (fun i : Fin t => (u,i))) ⊆ D := by
    intro z hz
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hz
    exact all i
  have hc := Finset.card_le_card h
  rw [Finset.card_image_of_injective _ (fun a b h => congrArg Prod.snd h), Finset.card_univ,
    Fintype.card_fin] at hc
  omega

/-- Deleting fewer than one whole fiber leaves a connected graph. -/
theorem deletion_connected (t : ℕ) (D : Finset (V t)) (small : D.card < t) :
    (deleteVertices (blowup t) D).Connected := by
  classical
  let pick (u : Fin 8) : {x : V t // x ∉ D} :=
    ⟨(u, Classical.choose (fiber_survives t D small u)),
      Classical.choose_spec (fiber_survives t D small u)⟩
  let f : example8 →g deleteVertices (blowup t) D := {
    toFun := pick
    map_rel' := by
      intro u v h
      change (u, Classical.choose (fiber_survives t D small u)) ≠
          (v, Classical.choose (fiber_survives t D small v)) ∧ _
      exact ⟨fun eq => h.ne (congrArg Prod.fst eq), Or.inr h⟩ }
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨pick 0, ?_⟩
  intro z
  have base : (deleteVertices (blowup t) D).Reachable (pick 0) (pick z.val.1) :=
    (example8_connected 0 z.val.1).map f
  have last : (deleteVertices (blowup t) D).Reachable (pick z.val.1) z := by
    by_cases eq : pick z.val.1 = z
    · rw [eq]
    · apply SimpleGraph.Adj.reachable
      change (pick z.val.1).val ≠ z.val ∧ _
      exact ⟨fun h => eq (Subtype.ext h), Or.inl rfl⟩
  exact base.trans last

/-- A blown-up triangle is a clique of size three times the fiber size. -/
def cliqueEmbedding (t : ℕ) : (⊤ : SimpleGraph (Fin (3*t))) ↪g blowup t where
  toFun i := let p := (finProdFinEquiv : Fin 3 × Fin t ≃ Fin (3*t)).symm i
    (triangleVertices p.1,p.2)
  inj' := by
    intro a b h
    apply (finProdFinEquiv : Fin 3 × Fin t ≃ Fin (3*t)).symm.injective
    have h1 := congrArg (fun q : V t => q.1) h
    have h2 := congrArg (fun q : V t => q.2) h
    exact Prod.ext (triangle_injective h1) h2
  map_rel_iff' := by
    intro a b
    change (_ ≠ _ ∧ _) ↔ a ≠ b
    constructor
    · intro h eq
      subst b
      exact h.1 rfl
    · intro h
      have hp : (finProdFinEquiv : Fin 3 × Fin t ≃ Fin (3*t)).symm a ≠
          (finProdFinEquiv : Fin 3 × Fin t ≃ Fin (3*t)).symm b := fun eq => h ((finProdFinEquiv : Fin 3 × Fin t ≃ Fin (3*t)).symm.injective eq)
      refine ⟨fun eq => hp ?_, ?_⟩
      · have h1 := congrArg (fun z : V t => z.1) eq
        have h2 := congrArg (fun z : V t => z.2) eq
        exact Prod.ext (triangle_injective h1) h2
      · by_cases hbase : ((finProdFinEquiv : Fin 3 × Fin t ≃ Fin (3*t)).symm a).1 =
          ((finProdFinEquiv : Fin 3 × Fin t ≃ Fin (3*t)).symm b).1
        · exact Or.inl (congrArg triangleVertices hbase)
        · exact Or.inr (triangleEmbedding.map_rel_iff.mpr hbase)

/-- Every copy of base vertex 2 has eccentricity at most two. -/
theorem radius_two (t : ℕ) (i : Fin t) (z : V t) :
    z = (2,i) ∨ (blowup t).Adj (2,i) z ∨
      ∃ w, (blowup t).Adj (2,i) w ∧ (blowup t).Adj w z := by
  rcases radius_two_at_two z.1 with h | h | ⟨w,h1,h2⟩
  · by_cases eq : z = (2,i)
    · exact Or.inl eq
    · right; left
      exact ⟨fun eq' => eq eq'.symm, Or.inl h.symm⟩
  · right; left
    exact ⟨fun eq => h.ne (congrArg Prod.fst eq), Or.inr h⟩
  · right; right
    refine ⟨(w,i), ?_, ?_⟩
    · exact ⟨fun eq => h1.ne (congrArg Prod.fst eq), Or.inr h1⟩
    · exact ⟨fun eq => h2.ne (congrArg Prod.fst eq), Or.inr h2⟩

/-- No graph in the positive blowup family is any two-sheet signed lift. -/
theorem not_signed_lift (t : ℕ) (positive : 0 < t) {N : ℕ} (S : SimpleGraph (Fin N)) :
    ¬ Nonempty ((family t).graph ≃g lift S) := by
  rintro ⟨f⟩
  let e : blowup t ≃g lift S := (numbered t).symm.trans f
  let x : V t := (2,⟨0,positive⟩)
  let u := (e x).1
  let b := (e x).2
  let v := e.symm (u,!b)
  have ev : e v = (u,!b) := e.apply_symm_apply _
  have ex : e x = (u,b) := (Prod.eta (e x)).symm
  have different : b ≠ !b := by cases b <;> decide
  rcases radius_two t ⟨0,positive⟩ v with eq | edge | ⟨w,hw1,hw2⟩
  · have h : (u,!b) = (u,b) := by
      have he : e v = e x := congrArg e eq
      rw [ev, ex] at he
      exact he
    exact different ((congrArg Prod.snd h).symm)
  · have h := e.map_rel_iff.mpr edge
    rw [ex,ev] at h
    exact h.1 rfl
  · have h1 := e.map_rel_iff.mpr hw1
    have h2 := e.map_rel_iff.mpr hw2
    rw [ex] at h1
    rw [ev] at h2
    exact mates_no_common_neighbor S u different (e w) ⟨h1,h2.symm⟩

/-- The full robust promise holds, including deletion resilience. -/
theorem robust (t : ℕ) (positive : 0 < t) : Robust (family t) := by
  classical
  let e := numbered t
  have connected : (blowup t).Connected := by
    have h := deletion_connected t ∅ (by simpa using positive)
    rw [SimpleGraph.connected_iff_exists_forall_reachable] at h ⊢
    obtain ⟨root, hr⟩ := h
    let inc : deleteVertices (blowup t) ∅ →g blowup t :=
      ⟨Subtype.val, fun h => h⟩
    refine ⟨root.val, fun z => ?_⟩
    exact (hr ⟨z, by simp⟩).map inc
  refine ⟨?_,?_,?_,?_⟩
  · intro u
    rw [Nat.card_congr (e.mapNeighborSet u), Nat.card_eq_fintype_card,
      SimpleGraph.card_neighborSet_eq_degree]
    exact degree t (e u)
  · intro u v
    have reg (w : V t) : 2 * (Nat.card ((blowup t).neighborSet w) + 1) = Fintype.card (V t) := by
      rw [Nat.card_eq_fintype_card, SimpleGraph.card_neighborSet_eq_degree]
      simpa [Fintype.card_prod] using degree t w
    obtain ⟨p,hp⟩ := PromiseDiameter.walk_le_three (blowup t) connected reg (e u) (e v)
    let mapped := p.map e.symm.toHom
    have bound : mapped.length ≤ 3 := by simpa [mapped] using hp
    let short := fun (x y : Fin (family t).n) =>
      ∃ q : (family t).graph.Walk x y, q.length ≤ 3
    exact (congrArg₂ short (e.toEquiv.left_inv u) (e.toEquiv.left_inv v)).mp ⟨mapped,bound⟩
  · have hsize : 3*(8*t)/8 = 3*t := by omega
    change Nonempty ((⊤ : SimpleGraph (Fin (3*(8*t)/8))) ↪g (family t).graph)
    rw [hsize]
    exact ⟨(cliqueEmbedding t).trans e.symm.toEmbedding⟩
  · intro D small
    let E := D.map e.toEquiv.toEmbedding
    have hsmall : E.card < t := by
      rw [show E.card = D.card from Finset.card_map _]
      change D.card < 8*t/32 at small
      omega
    exact (deletionIso e D).connected_iff.mpr (deletion_connected t E hsmall)

/-- At t≥8 the resilience clause certifies deletion of every single vertex. -/
theorem deletion_nonvacuous (t : ℕ) (large : 8 ≤ t) (v : Fin (family t).n) :
    ((family t).graph.induce {x | x ∉ ({v} : Finset (Fin (family t).n))}).Connected := by
  have h := (robust t (by omega)).2.2.2 ({v} : Finset (Fin (family t).n))
  have small : ({v} : Finset (Fin (family t).n)).card < (family t).n/32 := by
    simp only [Finset.card_singleton]
    change 1 < 8*t/32
    omega
  exact h small

theorem order_unbounded (k : ℕ) : ∃ t, 0 < t ∧ k < (family t).n := by
  refine ⟨k + 1, by omega, ?_⟩
  change k < 8 * (k + 1)
  omega

end GraphIsoResearch.RobustNonLiftFamily
