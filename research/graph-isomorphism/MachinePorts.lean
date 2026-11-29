import MachineSimulation

namespace GraphIsoResearch.MachinePorts

open GraphIsomorphismResearch.MachineSimulation
open Turing.TM2

variable {K J L P S T : Type} [DecidableEq K] [DecidableEq J] {A : K → Type} {B : J → Type}

/-- A subroutine's stack indices name distinct physical stacks. Local and
physical symbol alphabets agree through the supplied equivalences. -/
structure Ports (A : K → Type) (B : J → Type) where
  index : K ↪ J
  symbol : ∀ k, A k ≃ B (index k)

namespace Ports

variable (p : Ports A B)

/-- Install local stacks, retaining the caller's values everywhere else. -/
noncomputable def install (localStacks : ∀ k, List (A k)) (saved : ∀ j, List (B j))
    (j : J) : List (B j) := by
  classical
  exact if h : ∃ k, p.index k = j then
    h.choose_spec ▸ (localStacks h.choose).map (p.symbol h.choose)
  else saved j

omit [DecidableEq K] [DecidableEq J] in
theorem at_port (s : ∀ k, List (A k)) (saved : ∀ j, List (B j)) (k : K) :
    p.install s saved (p.index k) = (s k).map (p.symbol k) := by
  unfold install
  have h : ∃ i, p.index i = p.index k := ⟨k,rfl⟩
  rw [dif_pos h]
  have transport (i : K) (e : p.index i = p.index k) :
      (e ▸ (s i).map (p.symbol i)) = (s k).map (p.symbol k) := by
    obtain rfl := p.index.injective e
    rfl
  exact transport _ _

omit [DecidableEq K] [DecidableEq J] in
theorem off_port (s : ∀ k, List (A k)) (saved : ∀ j, List (B j)) (j : J)
    (h : ¬∃ k, p.index k = j) : p.install s saved j = saved j := by
  simp [install, h]

theorem install_update (s : ∀ k, List (A k)) (saved : ∀ j, List (B j)) (k : K) (xs : List (A k)) :
    p.install (Function.update s k xs) saved = Function.update (p.install s saved)
      (p.index k) (xs.map (p.symbol k)) := by
  funext j
  by_cases h : ∃ i, p.index i = j
  · obtain ⟨i, rfl⟩ := h
    by_cases hi : i = k
    · subst i; simp [at_port]
    · rw [at_port, Function.update_of_ne hi, Function.update_of_ne (fun he => hi (p.index.injective he)),
        at_port]
  · rw [off_port _ _ _ _ h, Function.update_of_ne (fun he => h ⟨k,he.symm⟩), off_port _ _ _ _ h]

omit [DecidableEq K] [DecidableEq J] in
theorem install_eq (s : ∀ k, List (A k)) (saved target : ∀ j, List (B j))
    (onPort : ∀ k, (s k).map (p.symbol k) = target (p.index k))
    (outside : ∀ j, (¬∃ k, p.index k = j) → saved j = target j) :
    p.install s saved = target := by
  funext j
  by_cases h : ∃ k, p.index k = j
  · obtain ⟨k,rfl⟩ := h
    exact (p.at_port s saved k).trans (onPort k)
  · exact (p.off_port s saved j h).trans (outside j h)

/-- Reuse any machine's finite register and label embeddings while assigning
its stacks to arbitrary distinct positions in the enclosing controller. -/
noncomputable def context (saved : ∀ j, List (B j)) (labels : L ↪ P) (ret : Option P)
    (reg : S → T) (read : T → S) (write : T → S → T)
    (hr : ∀ x, read (reg x) = x) (hw : ∀ x y, write (reg x) y = reg y) :
    Context A B L P S T where
  stack := p.index
  symbol := p.symbol
  label := labels
  reg := reg
  read := read
  write := write
  read_reg := hr
  write_reg := hw
  embedStacks s := p.install s saved
  lookup s := p.at_port s saved
  update s := p.install_update s saved
  finish := ret

theorem compile_saved (left right : ∀ j, List (B j)) (labels : L ↪ P) (ret : Option P)
    (reg : S → T) (read : T → S) (write : T → S → T)
    (hr : ∀ x, read (reg x) = x) (hw : ∀ x y, write (reg x) y = reg y)
    (q : Stmt A L S) :
    (p.context left labels ret reg read write hr hw).compile q =
    (p.context right labels ret reg read write hr hw).compile q := by
  induction q <;> simp_all [Context.compile, context] <;> rfl

end Ports
end GraphIsoResearch.MachinePorts
