import LiftOverlap
import LiftParity

/-! The rooted parity checker decides whether a specified base permutation lifts
to a graph isomorphism. -/

namespace GraphIsoResearch.LiftParity

open GraphIsoResearch.LiftOverlap

variable {n : ℕ}

private theorem edge_iff_difference :
    ∀ a b x y c d : Bool,
      (((a ^^ x) ≠ (b ^^ y) ↔ d = true) ↔ (a ≠ b ↔ c = true)) ↔
        (c ^^ d) = (x ^^ y) := by decide

private def alignedEquiv (p : Equiv.Perm (Fin n)) (flip : Fin n → Bool) :
    (Fin n × Bool) ≃ (Fin n × Bool) where
  toFun v := (p v.1, v.2 ^^ flip v.1)
  invFun v := (p.symm v.1, v.2 ^^ flip (p.symm v.1))
  left_inv := by rintro ⟨v, b⟩; simp
  right_inv := by rintro ⟨v, b⟩; simp

theorem fiber_xor {G H : SimpleGraph (Fin n)} (p : Equiv.Perm (Fin n))
    (f : lift G ≃g lift H) (covers : ∀ v, (f v).1 = p v.1) (v : Fin n) (b : Bool) :
    (f (v, b)).2 = (b ^^ (f (v, false)).2) := by
  have hne : (f (v, false)).2 ≠ (f (v, true)).2 := by
    intro h
    have eq : f (v, false) = f (v, true) :=
      Prod.ext ((covers (v, false)).trans (covers (v, true)).symm) h
    exact Bool.false_ne_true (congrArg Prod.snd (f.injective eq))
  cases b with
  | false => simp
  | true => cases h₀ : (f (v, false)).2 <;> cases h₁ : (f (v, true)).2 <;> simp_all

/-- Decide whether a proposed permutation of the complete quotient lifts.
The isomorphism may swap the two vertices of each fiber independently. -/
theorem check_eq_true_iff_lift_iso (G H : SimpleGraph (Fin n))
    [DecidableRel G.Adj] [DecidableRel H.Adj] (p : Equiv.Perm (Fin n)) (root : Fin n) :
    check (fun u v => decide (G.Adj u v)) (fun u v => decide (H.Adj u v)) p root = true ↔
      ∃ f : lift G ≃g lift H, ∀ v, (f v).1 = p v.1 := by
  rw [check_eq_true_iff]
  constructor
  · rintro ⟨flip, hf⟩
    refine ⟨{ toEquiv := alignedEquiv p flip, map_rel_iff' := ?_ }, fun _ => rfl⟩
    rintro ⟨u, a⟩ ⟨v, b⟩
    change (p u ≠ p v ∧ ((a ^^ flip u) ≠ (b ^^ flip v) ↔ H.Adj (p u) (p v))) ↔
      (u ≠ v ∧ (a ≠ b ↔ G.Adj u v))
    have h := (edge_iff_difference a b (flip u) (flip v)
      (decide (G.Adj u v)) (decide (H.Adj (p u) (p v)))).2 (hf u v)
    exact and_congr p.injective.ne_iff (by simpa only [decide_eq_true_eq] using h)
  · rintro ⟨f, covers⟩
    let flip v := (f (v, false)).2
    refine ⟨flip, fun u v => ?_⟩
    by_cases huv : u = v
    · subst v
      simp [difference, SimpleGraph.irrefl]
    · have hp : p u ≠ p v := p.injective.ne_iff.2 huv
      have h := f.map_rel_iff (a := (u, false)) (b := (v, false))
      change ((f (u, false)).1 ≠ (f (v, false)).1 ∧
        ((f (u, false)).2 ≠ (f (v, false)).2 ↔ H.Adj (f (u, false)).1 (f (v, false)).1)) ↔
        (u ≠ v ∧ (false ≠ false ↔ G.Adj u v)) at h
      rw [covers (u, false), covers (v, false), fiber_xor p f covers u false,
        fiber_xor p f covers v false] at h
      have hh : (((false ^^ flip u) ≠ (false ^^ flip v) ↔ H.Adj (p u) (p v)) ↔
          (false ≠ false ↔ G.Adj u v)) :=
        ⟨fun adj => (h.mp ⟨hp, adj⟩).2, fun adj => (h.mpr ⟨huv, adj⟩).2⟩
      apply (edge_iff_difference false false (flip u) (flip v)
        (decide (G.Adj u v)) (decide (H.Adj (p u) (p v)))).1
      simpa only [decide_eq_true_eq] using hh

end GraphIsoResearch.LiftParity
