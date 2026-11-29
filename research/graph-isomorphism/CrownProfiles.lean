import RootWalkSearch
import PromiseDiameter
import Mathlib.Tactic

namespace GraphIsoResearch.CrownProfiles
open RootWalkSearch

def side (u : Fin 8) : Bool := decide (u.val < 4)
def tag (u : Fin 8) : Fin 4 := ⟨u.val % 4, Nat.mod_lt _ (by decide)⟩
def mate (u : Fin 8) : Fin 8 := ⟨if u.val < 4 then u.val + 4 else u.val - 4, by have h := u.isLt; split_ifs <;> omega⟩

def crown : SimpleGraph (Fin 8) where
  Adj u v := side u ≠ side v ∧ tag u ≠ tag v
  symm.symm := by intro u v h; exact ⟨Ne.symm h.1, Ne.symm h.2⟩
  loopless.irrefl := by intro u h; exact h.1 rfl

instance : DecidableRel crown.Adj := fun u v => inferInstanceAs (Decidable (side u ≠ side v ∧ tag u ≠ tag v))

def pairSwap (u v : Fin 8) : Equiv.Perm (Fin 8) :=
  (Equiv.swap u v).trans (Equiv.swap (mate u) (mate v))

theorem swap_valid : ∀ r u v : Fin 8, side r = side u → side u = side v →
    r ≠ u → r ≠ v → (pairSwap u v) r = r ∧
      (pairSwap u v) u = v ∧
      ∀ a b, crown.Adj ((pairSwap u v) a) ((pairSwap u v) b) ↔ crown.Adj a b := by
  decide

theorem profile_same (r u v : Fin 8) (hru : side r = side u) (huv : side u = side v)
    (h1 : r ≠ u) (h2 : r ≠ v) : profile crown r u = profile crown r v := by
  obtain ⟨hr,hu,hiso⟩ := swap_valid r u v hru huv h1 h2
  let e : crown ≃g crown := ⟨pairSwap u v, by intro a b; exact hiso a b⟩
  have h := profile_iso crown crown e r u
  have he : e r = r := hr
  have hu' : e u = v := hu
  rw [he, hu'] at h
  exact h.symm

theorem three_same (r : Fin 8) : ∃ u v w : Fin 8,
    u ≠ v ∧ u ≠ w ∧ v ≠ w ∧
    profile crown r u = profile crown r v ∧ profile crown r u = profile crown r w := by
  have h : ∃ u v w : Fin 8, u ≠ v ∧ u ≠ w ∧ v ≠ w ∧
      side r = side u ∧ side u = side v ∧ side u = side w ∧
      r ≠ u ∧ r ≠ v ∧ r ≠ w := by fin_cases r <;> decide
  obtain ⟨u,v,w,huv,huw,hvw,hru,huv',huw',h1,h2,h3⟩ := h
  exact ⟨u,v,w,huv,huw,hvw,profile_same r u v hru huv' h1 h2,
    profile_same r u w hru huw' h1 h3⟩

theorem profile_class (r u v : Fin 8) (hru : side r = side u) (h1 : r ≠ u) :
    profile crown r u = profile crown r v ↔ side r = side v ∧ r ≠ v := by
  constructor
  · intro hp
    have h0 := congrArg (fun xs : List ℕ => xs[0]?) hp
    have h1' := congrArg (fun xs : List ℕ => xs[1]?) hp
    have h2 := congrArg (fun xs : List ℕ => xs[2]?) hp
    have test : ∀ a b c : Fin 8, side a = side b → a ≠ b →
        (column crown a 0).get b = (column crown a 0).get c →
        (column crown a 1).get b = (column crown a 1).get c →
        (column crown a 2).get b = (column crown a 2).get c →
        side a = side c ∧ a ≠ c := by decide
    apply test r u v hru h1
    · simpa [profile] using h0
    · simpa [profile] using h1'
    · simpa [profile] using h2
  · rintro ⟨h2, h3⟩
    exact profile_same r u v hru (hru.symm.trans h2) h1 h3

theorem profile_class_card (r u : Fin 8) (hru : side r = side u) (h1 : r ≠ u) :
    (Finset.univ.filter fun v => profile crown r u = profile crown r v).card = 3 := by
  classical
  have heq : (Finset.univ.filter fun v => profile crown r u = profile crown r v) =
      Finset.univ.filter (fun v : Fin 8 => side r = side v ∧ r ≠ v) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, profile_class r u v hru h1]
  rw [heq]
  have h : ∀ a : Fin 8, (Finset.univ.filter (fun v : Fin 8 => side a = side v ∧ a ≠ v)).card = 3 := by decide
  exact h r

theorem regular (v : Fin 8) : 2 * (Nat.card (crown.neighborSet v) + 1) = 8 := by
  have h : ∀ w : Fin 8, (crown.neighborFinset w).card = 3 := by decide
  have hd : crown.degree v = 3 := (crown.card_neighborFinset_eq_degree v).symm.trans (h v)
  simp [Nat.card_eq_fintype_card, crown.card_neighborSet_eq_degree, hd]

theorem connected : crown.Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨0, fun v => ?_⟩
  have h05 : crown.Adj 0 5 := by decide
  have h06 : crown.Adj 0 6 := by decide
  have h07 : crown.Adj 0 7 := by decide
  have h61 : crown.Adj 6 1 := by decide
  have h52 : crown.Adj 5 2 := by decide
  have h53 : crown.Adj 5 3 := by decide
  have h14 : crown.Adj 1 4 := by decide
  fin_cases v
  · exact ⟨.nil⟩
  · exact ⟨.cons h06 h61.toWalk⟩
  · exact ⟨.cons h05 h52.toWalk⟩
  · exact ⟨.cons h05 h53.toWalk⟩
  · exact ⟨.cons h06 (.cons h61 h14.toWalk)⟩
  · exact ⟨h05.toWalk⟩
  · exact ⟨h06.toWalk⟩
  · exact ⟨h07.toWalk⟩

theorem short_walks (u v : Fin 8) : ∃ p : crown.Walk u v, p.length ≤ 3 := by
  exact PromiseDiameter.walk_le_three crown connected (by simpa using regular) u v

end GraphIsoResearch.CrownProfiles
