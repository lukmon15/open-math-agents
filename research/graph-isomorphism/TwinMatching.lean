import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Tactic

namespace GraphIsoResearch.TwinMatching

variable {V W I J : Type*}

/-- Add one perfect matching to each independent fiber of a graph blow-up. -/
def decorated (G : SimpleGraph V) (t : I → I) (inv : Function.Involutive t)
    (free : ∀ a, t a ≠ a) : SimpleGraph (V × I) where
  Adj x y := G.Adj x.1 y.1 ∨ (x.1 = y.1 ∧ t x.2 = y.2)
  symm.symm := by
    intro x y h
    rcases h with h | ⟨e,b⟩
    · exact Or.inl h.symm
    · exact Or.inr ⟨e.symm, b ▸ inv _⟩
  loopless.irrefl := by
    intro x h
    rcases h with h | ⟨_,h⟩
    · exact G.loopless.irrefl x.1 h
    · exact free _ h

def Twins (G : SimpleGraph V) (x y : V) : Prop :=
  ∀ z, (x = z ∨ G.Adj x z) ↔ (y = z ∨ G.Adj y z)

def trim (G : SimpleGraph V) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ ¬ Twins G x y
  symm.symm := fun _ _ h => ⟨h.1.symm, fun e => h.2 (fun z => (e z).symm)⟩
  loopless.irrefl := fun x h => G.loopless.irrefl x h.1

theorem twins_iso (G : SimpleGraph V) (H : SimpleGraph W) (e : G ≃g H) (x y : V) :
    Twins H (e x) (e y) ↔ Twins G x y := by
  constructor
  · intro h z
    simpa only [e.injective.eq_iff, e.map_rel_iff] using h (e z)
  · intro h z
    obtain ⟨w,rfl⟩ := e.surjective z
    simpa only [e.injective.eq_iff, e.map_rel_iff] using h w

def trimIso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) : trim G ≃g trim H where
  toEquiv := e.toEquiv
  map_rel_iff' := by
    intro x y
    change (H.Adj (e x) (e y) ∧ ¬Twins H (e x) (e y)) ↔ _
    exact and_congr e.map_rel_iff (not_congr (twins_iso G H e x y))

/-- Removing edges between equal closed neighborhoods recovers exactly the
independent blow-up. A third tag in the source fiber distinguishes the
endpoints of every edge between two adjacent fibers. -/
theorem trim_decorated (G : SimpleGraph V) (t : I → I) (inv : Function.Involutive t)
    (free : ∀ a, t a ≠ a) (third : ∀ a, ∃ c, c ≠ a ∧ c ≠ t a) :
    trim (decorated G t inv free) = G.comap Prod.fst := by
  ext x y
  obtain ⟨u,a⟩ := x
  obtain ⟨v,b⟩ := y
  change ((G.Adj u v ∨ (u = v ∧ t a = b)) ∧ ¬Twins _ (u,a) (v,b)) ↔ G.Adj u v
  constructor
  · rintro ⟨ha,hn⟩
    rcases ha with h | ⟨rfl,rfl⟩
    · exact h
    · exfalso
      apply hn
      rintro ⟨w,c⟩
      change ((u,a) = (w,c) ∨ G.Adj u w ∨ (u = w ∧ t a = c)) ↔
        ((u,t a) = (w,c) ∨ G.Adj u w ∨ (u = w ∧ t (t a) = c))
      simp only [Prod.mk.injEq, inv a]
      tauto
  · intro h
    refine ⟨Or.inl h, ?_⟩
    intro twins
    obtain ⟨c,ca,ct⟩ := third a
    have hz := (twins (u,c)).mpr (Or.inr (Or.inl h.symm))
    rcases hz with eq | edge | ⟨_,eq⟩
    · exact ca (congrArg Prod.snd eq).symm
    · exact G.loopless.irrefl _ edge
    · exact ct eq.symm

end GraphIsoResearch.TwinMatching
