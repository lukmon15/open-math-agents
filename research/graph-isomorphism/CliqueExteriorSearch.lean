import CliqueEnumeration
import ExtCliquePresentation
import ExteriorEdgeCount
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import PermutationSearch
import Mathlib.Data.Finset.Sort

namespace GraphIsoResearch.CliqueExteriorSearch

open CliqueEnumeration GraphIsomorphismResearch

variable {n : ℕ}

/-- Number the vertices outside the clique in increasing order of input labels. -/
def numbering (C : Finset (Fin n)) : Fin Cᶜ.card ≃ {u // u ∉ C} :=
  (Cᶜ.orderIsoOfFin rfl).toEquiv.trans
    (Equiv.subtypeEquivRight (fun _ => Finset.mem_compl))

def exterior (G : SimpleGraph (Fin n)) (C : Finset (Fin n)) : SimpleGraph (Fin Cᶜ.card) :=
  (G.induce {u | u ∉ C}).comap (numbering C)

instance (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (C : Finset (Fin n)) :
    DecidableRel (exterior G C).Adj := fun u v =>
  inferInstanceAs (Decidable (G.Adj (numbering C u).val (numbering C v).val))

def exteriorIso (G : SimpleGraph (Fin n)) (C : Finset (Fin n)) :
    exterior G C ≃g G.induce {u | u ∉ C} := SimpleGraph.Iso.comap _ _

variable (G H : SimpleGraph (Fin n)) [DecidableRel G.Adj] [DecidableRel H.Adj]

/-- Fix one source clique. Only the target cliques need to be enumerated. -/
def search (d : ℕ) : Bool :=
  match (extremal G d).head? with
  | none => false
  | some C => (extremal H d).any fun D => graphSearch (exterior G C)ᶜ (exterior H D)ᶜ

theorem queries_are_smaller (C : Finset (Fin n)) {d : ℕ} (size : C.card = d) :
    Cᶜ.card = n-d := by simp [Finset.card_compl, size]

omit [DecidableRel G.Adj] [DecidableRel H.Adj] in
theorem transport (e : G ≃g H) (C : Finset (Fin n)) :
    Nonempty (exterior G C ≃g exterior H (C.map e.toEquiv.toEmbedding)) := by
  let D := C.map e.toEquiv.toEmbedding
  have eq (u) : u ∉ C ↔ e u ∉ D := by
    apply not_congr
    constructor
    · exact fun h => Finset.mem_map.mpr ⟨u,h,rfl⟩
    · intro h
      obtain ⟨v,hv,eq⟩ := Finset.mem_map.mp h
      exact e.injective eq ▸ hv
  let f : {u // u ∉ C} ≃ {v // v ∉ D} := e.toEquiv.subtypeEquiv eq
  let iso : (G.induce {u | u ∉ C}) ≃g (H.induce {u | u ∉ D}) :=
    { toEquiv := f, map_rel_iff' := fun {_ _} => e.map_rel_iff }
  exact ⟨((exteriorIso G C).trans iso).trans (exteriorIso H D).symm⟩

def complIso {V W : Type*} {P : SimpleGraph V} {Q : SimpleGraph W} (e : P ≃g Q) :
    Pᶜ ≃g Qᶜ where
  toEquiv := e.toEquiv
  map_rel_iff' := by simp [SimpleGraph.compl_adj, e.injective.eq_iff, e.map_rel_iff]

/-- Unmarked extremal-clique recognition and reduction to complementary exterior
graphs. The source clique is found from the original adjacency relation. -/
theorem correct {d : ℕ} (pos : 0 < d) (order : d+1 < n) (cg : G.Connected) (ch : H.Connected)
    (rg : ∀ u, G.degree u = d) (rh : ∀ u, H.degree u = d)
    (source : ∃ C : Finset (Fin n), C.card = d ∧ G.IsClique C) :
    search G H d = true ↔ Nonempty (G ≃g H) := by
  obtain ⟨C₀,h₀⟩ := source
  have hm := (mem_extremal G C₀ pos order cg rg).mpr h₀
  cases head : (extremal G d).head? with
  | none => simp [List.head?_eq_none_iff.mp head] at hm
  | some C =>
    have hc := (mem_extremal G C pos order cg rg).mp (List.mem_of_mem_head? head)
    simp only [search,head,List.any_eq_true,graphSearch_correct]
    constructor
    · rintro ⟨D,hd,⟨f⟩⟩
      have hD := (mem_extremal H D pos order ch rh).mp hd
      have ext : exterior G C ≃g exterior H D := by simpa only [compl_compl] using complIso f
      exact ExtCliquePresentation.lift G H C D hc.2 hD.2 hc.1 hD.1 rg rh
        ⟨((exteriorIso G C).symm.trans ext).trans (exteriorIso H D)⟩
    · rintro ⟨e⟩
      let D := C.map e.toEquiv.toEmbedding
      refine ⟨D,(mem_extremal H D pos order ch rh).mpr ⟨by simpa [D] using hc.1,?_⟩,?_⟩
      · intro x hx y hy different
        obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp hx
        obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hy
        exact e.map_rel_iff.mpr (hc.2 hu hv (fun eq => different (congrArg _ eq)))
      · obtain ⟨f⟩ := transport G H e C
        exact ⟨complIso f⟩

omit [DecidableRel H.Adj] in
/-- Every actual numbered query has one fewer edge than vertices on the
half-regular promise. Its connectivity is sufficient to conclude it is a tree. -/
theorem sparse (C : Finset (Fin n)) {d : ℕ} (clique : G.IsClique C) (size : C.card = d)
    (rg : ∀ u, G.degree u = d) (half : n = 2*(d+1)) :
    (exterior G C)ᶜ.edgeFinset.card + 1 = Cᶜ.card := by
  classical
  let e := complIso (exteriorIso G C)
  have h := ExteriorEdgeCount.edge_count G C clique rg size (by simpa using half)
  calc
    _ = ((ExtCliquePresentation.outside G C)ᶜ).edgeFinset.card + 1 :=
      congrArg (·+1) (SimpleGraph.Iso.card_edgeFinset_eq e)
    _ = _ := h.trans (by simpa using (Fintype.card_congr (numbering C)).symm)

omit [DecidableRel H.Adj] in
theorem tree_of_connected (C : Finset (Fin n)) {d : ℕ} (clique : G.IsClique C)
    (size : C.card = d) (rg : ∀ u, G.degree u = d) (half : n = 2*(d+1))
    (connected : (exterior G C)ᶜ.Connected) : (exterior G C)ᶜ.IsTree := by
  apply SimpleGraph.isTree_iff_connected_and_card.mpr
  refine ⟨connected, ?_⟩
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin, SimpleGraph.card_edgeSet]
  exact sparse G C clique size rg half

end GraphIsoResearch.CliqueExteriorSearch
