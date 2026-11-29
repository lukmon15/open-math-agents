import LiftBitLayout
import Mathlib.Combinatorics.SimpleGraph.Clique

/-! Triangle classification on the official row-major adjacency payload. -/
namespace GraphIsoResearch.TriangleMatrixScan

open OMA.S_wpc_graph_isomorphism_in_p

/-- Read a bit with a single forward scan from the start of the payload. -/
def atOffset : List Bool → ℕ → Bool
  | [], _ => false
  | b :: _, 0 => b
  | _ :: bs, k+1 => atOffset bs k

private theorem atOffset_eq (bits : List Bool) (k : ℕ) :
    atOffset bits k = (bits[k]?).getD false := by
  induction bits generalizing k with
  | nil => simp [atOffset]
  | cons b bs ih => cases k <;> simp [atOffset, ih]

def free (n : ℕ) (bits : List Bool) : Bool :=
  let vertices := List.finRange n
  let edge := fun (u v : Fin n) => atOffset bits (u.val*n+v.val)
  !(vertices.any fun u => vertices.any fun v => vertices.any fun w =>
    edge u v && edge u w && edge v w)

theorem correct (g : FiniteGraph) : free g.n (adjBits g) = true ↔ g.graph.CliqueFree 3 := by
  classical
  have bit (u v : Fin g.n) : atOffset (adjBits g) (u.val*g.n+v.val) =
      decide (g.graph.Adj u v) := by
    rw [atOffset_eq, LiftBitLayout.source_bit]; rfl
  simp only [free, bit, Bool.not_eq_true', List.any_eq_false, List.any_eq_true,
    List.mem_finRange, forall_const, true_and, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · intro no s hs
    obtain ⟨u,v,w,huv,huw,hvw,-⟩ := g.graph.is3Clique_iff.mp hs
    exact no u ⟨v,w,⟨huv,huw⟩,hvw⟩
  · rintro h u ⟨v,w,⟨huv,huw⟩,hvw⟩
    exact h _ (g.graph.is3Clique_triple_iff.mpr ⟨huv,huw,hvw⟩)

/-- Execute a forward lookup and count every inspected input bit. -/
def read : List Bool → ℕ → Bool × ℕ
  | [], _ => (false, 0)
  | b :: _, 0 => (b, 1)
  | _ :: bs, k+1 => let r := read bs k; (r.1, r.2+1)

theorem read_value (bits : List Bool) (k : ℕ) : (read bits k).1 = atOffset bits k := by
  induction bits generalizing k with
  | nil => cases k <;> rfl
  | cons b bs ih => cases k <;> simp [read, atOffset, ih]

theorem read_cost (bits : List Bool) (k : ℕ) : (read bits k).2 ≤ bits.length := by
  induction bits generalizing k with
  | nil => cases k <;> simp [read]
  | cons b bs ih => cases k <;> simp [read, ih]

/-- A costed short-circuiting `any`; only calls actually made are charged. -/
def anyCost {α : Type} (f : α → Bool × ℕ) : List α → Bool × ℕ
  | [] => (false, 0)
  | x :: xs =>
    let p := f x
    if p.1 then (true,p.2) else
      let q := anyCost f xs
      (q.1,p.2+q.2)

theorem anyCost_value {α : Type} (f : α → Bool × ℕ) (xs : List α) :
    (anyCost f xs).1 = xs.any (fun x => (f x).1) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [anyCost, List.any_cons]
    split <;> simp_all

theorem anyCost_bound {α : Type} (f : α → Bool × ℕ) (xs : List α) (cap : ℕ)
    (h : ∀ x, (f x).2 ≤ cap) : (anyCost f xs).2 ≤ xs.length * cap := by
  induction xs with
  | nil => simp [anyCost]
  | cons x xs ih =>
    simp only [anyCost, List.length_cons, Nat.succ_mul]
    split
    · have hx := h x
      omega
    · have hx := h x
      omega

/-- Read the ordered triple left to right, stopping on the first absent edge. -/
def triple (n : ℕ) (bits : List Bool) (u v w : Fin n) : Bool × ℕ :=
  let a := read bits (u.val*n+v.val)
  if a.1 then
    let b := read bits (u.val*n+w.val)
    if b.1 then
      let c := read bits (v.val*n+w.val)
      (c.1, a.2+b.2+c.2)
    else (false, a.2+b.2)
  else (false, a.2)

theorem triple_bound (n : ℕ) (bits : List Bool) (u v w : Fin n) :
    (triple n bits u v w).2 ≤ 3*bits.length := by
  have a := read_cost bits (u.val*n+v.val)
  have b := read_cost bits (u.val*n+w.val)
  have c := read_cost bits (v.val*n+w.val)
  dsimp [triple]
  split
  · split <;> omega
  · omega

/-- The scan follows the same nested short-circuiting search as `free` and
charges each bit inspected during each sequential lookup. -/
def scan (n : ℕ) (bits : List Bool) : Bool × ℕ :=
  let vs := List.finRange n
  let r := anyCost (fun u => anyCost (fun v => anyCost (triple n bits u v) vs) vs) vs
  (!r.1, r.2)

theorem scan_value (n : ℕ) (bits : List Bool) : (scan n bits).1 = free n bits := by
  simp only [scan, free, anyCost_value]
  congr 1
  apply List.any_congr rfl
  intro u
  apply List.any_congr rfl
  intro v
  apply List.any_congr rfl
  intro w
  simp only [triple, read_value]
  split <;> simp_all
  split <;> simp_all

theorem scan_cost (n : ℕ) (bits : List Bool) :
    (scan n bits).2 ≤ 3 * n^3 * bits.length := by
  have inner (u v : Fin n) :
      (anyCost (triple n bits u v) (List.finRange n)).2 ≤ n * (3*bits.length) := by
    simpa only [List.length_finRange] using
      anyCost_bound (triple n bits u v) (List.finRange n) (3*bits.length) (triple_bound n bits u v)
  have middle (u : Fin n) :
      (anyCost (fun v => anyCost (triple n bits u v) (List.finRange n)) (List.finRange n)).2 ≤
        n * (n * (3*bits.length)) := by
    simpa only [List.length_finRange] using anyCost_bound
      (fun v => anyCost (triple n bits u v) (List.finRange n)) (List.finRange n)
      (n * (3*bits.length)) (inner u)
  have outer := anyCost_bound
    (fun u => anyCost (fun v => anyCost (triple n bits u v) (List.finRange n)) (List.finRange n))
    (List.finRange n) (n * (n * (3*bits.length))) middle
  simp only [List.length_finRange] at outer
  change (anyCost (fun u => anyCost (fun v => anyCost (triple n bits u v) (List.finRange n))
    (List.finRange n)) (List.finRange n)).2 ≤ _
  convert outer using 1; ring

/-- On the official payload, actual sequential bit inspections are bounded
by three times the fifth power of the graph order. -/
theorem read_bound (g : FiniteGraph) :
    (scan g.n (adjBits g)).2 ≤ 3*g.n^5 := by
  have h := scan_cost g.n (adjBits g)
  rw [adjBits_length] at h
  convert h using 1; ring

end GraphIsoResearch.TriangleMatrixScan
