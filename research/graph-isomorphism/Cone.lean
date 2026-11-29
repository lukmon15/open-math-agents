import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Logic.Equiv.Option

/-! Adding a universal vertex produces a connected graph. -/
namespace GraphCone

variable {α β : Type*}

def cone (G : SimpleGraph α) : SimpleGraph (Option α) where
  Adj a b := match a, b with
    | none, none => False
    | none, some _ => True
    | some _, none => True
    | some x, some y => G.Adj x y
  symm.symm := by
    intro a b
    cases a <;> cases b <;> simp_all [SimpleGraph.adj_comm]
  loopless.irrefl := by
    intro a
    cases a <;> simp

@[simp] theorem cone_some (G : SimpleGraph α) (x y : α) :
    (cone G).Adj (some x) (some y) ↔ G.Adj x y := Iff.rfl

theorem cone_universal (G : SimpleGraph α) : (cone G).IsUniversal none := by
  intro w h
  cases w with
  | none => exact (h rfl).elim
  | some x => trivial

theorem cone_connected (G : SimpleGraph α) : (cone G).Connected :=
  SimpleGraph.Connected.of_isUniversal (cone_universal G)

def coneIso {G : SimpleGraph α} {H : SimpleGraph β} (f : G ≃g H) : cone G ≃g cone H where
  toEquiv := f.toEquiv.optionCongr
  map_rel_iff' := by
    intro a b
    cases a <;> cases b <;> simp [cone, f.map_rel_iff]

lemma universal_image {G : SimpleGraph α} {H : SimpleGraph β} (f : G ≃g H)
    {x : α} (hx : G.IsUniversal x) : H.IsUniversal (f x) := by
  intro y h
  have hn : x ≠ f.symm y := by
    intro he
    apply h
    simp [he]
  simpa using (f.map_rel_iff).2 (hx hn)

noncomputable def unconeIso {G : SimpleGraph α} {H : SimpleGraph β} (f : cone G ≃g cone H) : G ≃g H where
  toEquiv := f.toEquiv.removeNone
  map_rel_iff' := by
    intro x y
    by_cases heq : x = y
    · subst y; simp
    · have huv : (cone H).IsUniversal (f none) := universal_image f (cone_universal G)
      have huinv : (cone G).IsUniversal (f.symm none) := universal_image f.symm (cone_universal H)
      cases hx : f (some x) with
      | none =>
        have hxf : f.symm none = some x := by simpa using (congrArg f.symm hx).symm
        have hxG : G.IsUniversal x := by
          intro z hz
          have := huinv (show f.symm none ≠ some z by simp [hxf, hz])
          rw [hxf] at this
          exact this
        have hm : some (f.toEquiv.removeNone x) = f none := Equiv.removeNone_none _ hx
        have hH : H.Adj (f.toEquiv.removeNone x) (f.toEquiv.removeNone y) := by
          have hne : f none ≠ some (f.toEquiv.removeNone y) := by
            rw [← hm]
            intro h
            exact heq (f.toEquiv.removeNone.injective (Option.some.inj h))
          have hh := huv hne
          rw [← hm] at hh
          exact hh
        exact iff_of_true hH (hxG heq)
      | some a =>
        cases hy : f (some y) with
        | none =>
          have hyf : f.symm none = some y := by simpa using (congrArg f.symm hy).symm
          have hyG : G.IsUniversal y := by
            intro z hz
            have := huinv (show f.symm none ≠ some z by simp [hyf, hz])
            rw [hyf] at this
            exact this
          have hm : some (f.toEquiv.removeNone y) = f none := Equiv.removeNone_none _ hy
          have hH : H.Adj (f.toEquiv.removeNone x) (f.toEquiv.removeNone y) := by
            have hne : f none ≠ some (f.toEquiv.removeNone x) := by
              rw [← hm]
              intro h
              exact heq ((f.toEquiv.removeNone.injective (Option.some.inj h)).symm)
            have hh := huv hne
            rw [← hm] at hh
            exact H.adj_symm hh
          exact iff_of_true hH (G.adj_symm (hyG (Ne.symm heq)))
        | some b =>
          have hmx : some (f.toEquiv.removeNone x) = f (some x) := Equiv.removeNone_some _ ⟨a, hx⟩
          have hmy : some (f.toEquiv.removeNone y) = f (some y) := Equiv.removeNone_some _ ⟨b, hy⟩
          have h := f.map_rel_iff (a := some x) (b := some y)
          rw [← hmx, ← hmy] at h
          exact h

 theorem cone_iso_iff (G : SimpleGraph α) (H : SimpleGraph β) :
    Nonempty (cone G ≃g cone H) ↔ Nonempty (G ≃g H) :=
  ⟨fun ⟨f⟩ => ⟨unconeIso f⟩, fun ⟨f⟩ => ⟨coneIso f⟩⟩

end GraphCone
