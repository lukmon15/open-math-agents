import OMAStatements.S_opg_do_any_three_longest_paths_in_a_connected_graph_have_a_vertex_in_common
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic

/-! A finite edge-count certificate for the common-vertex problem.
In a certificate, three replacement paths per round together traverse every
edge of the three given paths at least as often, and some edge more often.
The paths in the certificate may repeat. -/
namespace OMA.R_opg_do_any_three_longest_paths_in_a_connected_graph_have_a_vertex_in_common_R2

open OMA.S_opg_do_any_three_longest_paths_in_a_connected_graph_have_a_vertex_in_common

private def common {V : Type} (P Q R : List V) : Prop :=
  ∃ v, v ∈ P ∧ v ∈ Q ∧ v ∈ R

private noncomputable def overlap {V : Type} (P Q : List V) : ℕ := by
  classical
  exact (P.toFinset ∩ Q.toFinset).card

private def largeOverlaps {V : Type} (P Q R : List V) : Prop :=
  6 ≤ overlap P Q ∧ 6 ≤ overlap Q R ∧ 6 ≤ overlap R P

/-- The at-most-five intersection theorem of Gutiérrez and Valqui,
arXiv:2101.07859, applied to any one of the three pairs. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.Connected →
  ∀ (a b c d e f : V) (p : G.Walk a b) (q : G.Walk c d) (r : G.Walk e f),
    IsLongestPath p → IsLongestPath q → IsLongestPath r →
    ¬ largeOverlaps p.support q.support r.support → common p.support q.support r.support

/-- For the remaining intersection patterns, find a list of replacement
paths witnessing strict domination of the aggregate undirected edge counts.
This is a finite packing problem for a specified triple of simple paths. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.Connected →
  ∀ (a b c d e f : V) (p : G.Walk a b) (q : G.Walk c d) (r : G.Walk e f),
    p.IsPath → q.IsPath → r.IsPath → largeOverlaps p.support q.support r.support →
    ¬ common p.support q.support r.support →
    ∃ (k : ℕ) (rows : List (List (Sym2 V))) (extra : List (Sym2 V)),
      extra ≠ [] ∧ rows.length = 3*k ∧
      (∀ row ∈ rows, ∃ (u v : V) (s : G.Walk u v), s.IsPath ∧ s.edges = row) ∧
      ((List.replicate k (p.edges ++ q.edges ++ r.edges)).flatten ++ extra).Perm rows.flatten

private theorem flat_bound {α : Type} (L : ℕ) (rows : List (List α))
    (h : ∀ row ∈ rows, row.length ≤ L) : rows.flatten.length ≤ rows.length*L := by
  induction rows with
  | nil => simp
  | cons row rows ih =>
    have hx := h row List.mem_cons_self
    have ht := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    rw [List.flatten_cons, List.length_append, List.length_cons, Nat.succ_mul,
      Nat.add_comm (rows.length*L) L]
    exact Nat.add_le_add hx ht

private theorem repeat_length {α : Type} (k : ℕ) (row : List α) :
    (List.replicate k row).flatten.length = k*row.length := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [List.replicate_succ, List.flatten_cons, List.length_append, ih, Nat.succ_mul]
    exact Nat.add_comm _ _

theorem main : H1 → H2 → type_of% @OMA.S_opg_do_any_three_longest_paths_in_a_connected_graph_have_a_vertex_in_common.main := by
  intro small packing V _ G connected a b c d e f p q r hp hq hr
  by_contra hnone
  have hd : largeOverlaps p.support q.support r.support := by
    by_contra hn
    exact hnone (small V G connected a b c d e f p q r hp hq hr hn)
  obtain ⟨k, rows, extra, hex, hnum, hrow, hperm⟩ :=
    packing V G connected a b c d e f p q r hp.1 hq.1 hr.1 hd hnone
  have hqeq : q.length = p.length :=
    Nat.le_antisymm (hp.2 c d q hq.1) (hq.2 a b p hp.1)
  have hreq : r.length = p.length :=
    Nat.le_antisymm (hp.2 e f r hr.1) (hr.2 a b p hp.1)
  have hu := flat_bound p.length rows (by
    intro es he
    obtain ⟨u,v,s,hs,rfl⟩ := hrow es he
    simpa only [SimpleGraph.Walk.length_edges] using hp.2 u v s hs)
  rw [hnum] at hu
  have hlen := hperm.length_eq
  simp only [List.length_append, repeat_length, SimpleGraph.Walk.length_edges,
    hqeq, hreq] at hlen
  have heq : k*(p.length+p.length+p.length) = 3*k*p.length := by ring
  have heq' : k*(p.length+(p.length+p.length)) = 3*k*p.length := by ring
  have hpos : 0 < extra.length := by
    cases extra with
    | nil => exact (hex rfl).elim
    | cons _ _ => simp
  omega

end OMA.R_opg_do_any_three_longest_paths_in_a_connected_graph_have_a_vertex_in_common_R2
