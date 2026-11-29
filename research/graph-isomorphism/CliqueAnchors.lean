import VertexSignature
import LiftTriangle
import Mathlib.Data.Finset.Card

/-! A marked anchor alignment extends by matching adjacency signatures. -/

namespace GraphIsomorphismResearch.CliqueAnchors

variable {n k : ℕ}

def tag (A : Fin k ↪ Fin n) (v : Fin n) : Option (Fin k) :=
  (List.finRange k).find? fun i => decide (A i = v)

theorem tag_eq_some (A : Fin k ↪ Fin n) (v : Fin n) (i : Fin k) :
    tag A v = some i ↔ A i = v := by
  unfold tag
  constructor
  · intro h
    exact of_decide_eq_true (List.find?_some (p := fun j => decide (A j = v)) h)
  · intro h
    cases e : (List.finRange k).find? (fun j => decide (A j = v)) with
    | none => exact ((List.find?_eq_none.mp e) i (List.mem_finRange i) (decide_eq_true h)).elim
    | some j =>
      have hj := of_decide_eq_true (List.find?_some (p := fun j => decide (A j = v)) e)
      rw [A.injective (hj.trans h.symm)]

variable (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

def row (A : Fin k ↪ Fin n) (v : Fin n) : List Bool :=
  List.ofFn fun i : Fin k => decide (G.Adj (A i) v)

def signature (A : Fin k ↪ Fin n) (v : Fin n) : Option (Fin k) × List Bool :=
  (tag A v, row G A v)

theorem injective_signature (A : Fin k ↪ Fin n)
    (outside : Set.InjOn (row G A) {v | tag A v = none}) :
    Function.Injective (signature G A) := by
  intro u v eq
  have ht : tag A u = tag A v := congrArg Prod.fst eq
  cases ha : tag A u with
  | none => exact outside ha (ht.symm.trans ha) (congrArg Prod.snd eq)
  | some i =>
    exact ((tag_eq_some A u i).mp ha).symm.trans
      ((tag_eq_some A v i).mp (ht.symm.trans ha))

variable (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]

theorem signature_preserved (A B : Fin k ↪ Fin n) (f : G ≃g H)
    (marked : ∀ i, f (A i) = B i) (v : Fin n) :
    signature H B (f v) = signature G A v := by
  have adj (i : Fin k) : H.Adj (B i) (f v) ↔ G.Adj (A i) v := by
    rw [← marked]
    exact f.map_rel_iff
  have atTag (i : Fin k) : B i = f v ↔ A i = v := by
    rw [← marked, f.injective.eq_iff]
  unfold signature row tag
  congr 2
  · funext i
    exact decide_eq_decide.mpr (atTag i)
  · funext i
    exact decide_eq_decide.mpr (adj i)

def check (A B : Fin k ↪ Fin n) : Bool :=
  signatureSearch G H (signature G A) (signature H B)

theorem check_iff (A B : Fin k ↪ Fin n)
    (outside : Set.InjOn (row H B) {v | tag B v = none}) :
    check G H A B = true ↔ ∃ f : G ≃g H, ∀ i, f (A i) = B i := by
  let S := signature G A
  let T := signature H B
  let candidate := signatureCandidate S T
  change signatureSearch G H S T = true ↔ _
  rw [signatureSearch, decide_eq_true_eq]
  constructor
  · intro h
    let e : Fin n ≃ Fin n :=
      Equiv.ofBijective candidate (Finite.injective_iff_bijective.mp (fun {u v} => h.2.1 u v))
    let f : G ≃g H := ⟨e, fun {u v} => (h.2.2 u v).symm⟩
    refine ⟨f, fun i => ?_⟩
    have he : tag B (f (A i)) = tag A (A i) := congrArg Prod.fst (h.1 (A i))
    exact ((tag_eq_some B (f (A i)) i).mp (he.trans ((tag_eq_some A (A i) i).mpr rfl))).symm
  · rintro ⟨f, hf⟩
    have hT := injective_signature H B outside
    have hinv := signature_preserved G H A B f hf
    have hc : candidate = (f : Fin n → Fin n) :=
      funext fun u => signatureCandidate_eq hT (hinv u)
    change (∀ u, T (candidate u) = S u) ∧
      (∀ u v, candidate u = candidate v → u = v) ∧
      ∀ u v, G.Adj u v ↔ H.Adj (candidate u) (candidate v)
    rw [hc]
    exact ⟨hinv, fun _ _ h => f.injective h, fun _ _ => f.map_rel_iff.symm⟩

theorem extension_unique (A B : Fin k ↪ Fin n)
    (outside : Set.InjOn (row H B) {v | tag B v = none})
    (e f : G ≃g H) (he : ∀ i, e (A i) = B i) (hf : ∀ i, f (A i) = B i) :
    e = f := by
  ext v
  apply congrArg Fin.val
  apply injective_signature H B outside
  exact (signature_preserved G H A B e he v).trans
    (signature_preserved G H A B f hf v).symm

/-- A seed recovers its clique by adjoining every common neighbor of the seed. -/
def recover (seed : Finset (Fin n)) : Finset (Fin n) :=
  seed ∪ Finset.univ.filter (fun v => ∀ u ∈ seed, G.Adj u v)

/-- If outside vertices have fewer clique neighbors than the seed's size,
then every clique seed of that size recovers the whole clique. -/
theorem recover_eq (clique seed : Finset (Fin n)) (hSeed : seed ⊆ clique)
    (complete : ∀ u ∈ clique, ∀ v ∈ clique, u ≠ v → G.Adj u v)
    (small : ∀ v ∉ clique, (clique.filter (fun u => G.Adj u v)).card < seed.card) :
    recover G seed = clique := by
  ext v
  simp only [recover, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro (hv | common)
    · exact hSeed hv
    · by_contra hv
      exact (Nat.not_lt_of_ge (Finset.card_le_card (show seed ⊆
        clique.filter (fun u => G.Adj u v) from
          fun u hu => Finset.mem_filter.mpr ⟨hSeed hu, common u hu⟩))) (small v hv)
  · intro hv
    by_cases h : v ∈ seed
    · exact Or.inl h
    · exact Or.inr fun u hu => complete u (hSeed hu) v hv (fun eq => h (eq ▸ hu))

section LiftObstruction

open GraphIsoResearch
open OMA.S_wpc_graph_isomorphism_in_p

/-- Every core vertex on the padding clique's sheet has the same all-true
incidence row. Even a pointwise marking of the padding cannot align the core. -/
theorem padding_rows_repeat (g : FiniteGraph) :
    ∃ u v : Fin (CompleteLift.query g).n, u ≠ v ∧
      (∀ i, LiftTriangle.query_clique g i ≠ u ∧ LiftTriangle.query_clique g i ≠ v) ∧
      ∀ i, (CompleteLift.query g).graph.Adj (LiftTriangle.query_clique g i) u ∧
        (CompleteLift.query g).graph.Adj (LiftTriangle.query_clique g i) v := by
  let e := CompleteLift.enumerate g.n
  let idx := LiftCancellation.indexEquiv g.n
  let core (x : Option (Fin (g.n+1))) := e (idx (.inl x), false)
  have core_inj : Function.Injective core := fun _ _ eq =>
    Sum.inl.inj (idx.injective (congrArg Prod.fst (e.injective eq)))
  have shape (i : Fin (3*g.n+5)) :
      LiftTriangle.query_clique g i = e (idx (.inr (finCongr (by omega) i)), false) := by
    rfl
  have different (i : Fin (3*g.n+5)) (x : Option (Fin (g.n+1))) :
      LiftTriangle.query_clique g i ≠ core x := by
    rw [shape]
    intro eq
    exact Sum.inr_ne_inl (idx.injective (congrArg Prod.fst (e.injective eq)))
  have adjacent (i : Fin (3*g.n+5)) (x : Option (Fin (g.n+1))) :
      (CompleteLift.query g).graph.Adj (LiftTriangle.query_clique g i) (core x) := by
    rw [shape]
    let j : Fin (3*(g.n+1)+2) := finCongr (by omega) i
    change (CompleteLift.embed g.graph).Adj (e.symm (e (idx (.inr j), false))) (e.symm (e (idx (.inl x), false)))
    rw [e.symm_apply_apply, e.symm_apply_apply]
    refine ⟨fun eq => Sum.inr_ne_inl (idx.injective eq), ?_⟩
    change ((false : Bool) ≠ false) ↔ (LiftCancellation.paddedCone _ _).Adj
      (idx.symm (idx (.inr j))) (idx.symm (idx (.inl x)))
    rw [idx.symm_apply_apply, idx.symm_apply_apply]
    simp [LiftCancellation.paddedCone]
  exact ⟨core none, core (some 0), (fun eq => by have bad := core_inj eq; cases bad),
    fun i => ⟨different i none, different i (some 0)⟩,
    fun i => ⟨adjacent i none, adjacent i (some 0)⟩⟩

end LiftObstruction

end GraphIsomorphismResearch.CliqueAnchors
