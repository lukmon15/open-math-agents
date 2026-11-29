import OMAStatements.S_wpc_graph_isomorphism_in_p

/-!
# Properties of the graph-isomorphism statement's input encoding

The framing recovers each component, and the adjacency bits recover the graph on its
fixed vertex set. The exact input length includes both adjacency matrices and their framing.
-/

namespace OMA.S_wpc_graph_isomorphism_in_p

theorem delimit_length (bits : List Bool) : (delimit bits).length = 2 * bits.length + 1 := by
  induction bits with
  | nil => rfl
  | cons bit bits ih => simp only [delimit, List.length_cons, ih]; omega

private theorem delimit_append_injective {first second rest suffix : List Bool}
    (h : delimit first ++ rest = delimit second ++ suffix) :
    first = second ∧ rest = suffix := by
  induction first generalizing second with
  | nil =>
    cases second with
    | nil => exact ⟨rfl, (List.cons.inj h).2⟩
    | cons bit bits => simp [delimit] at h
  | cons bit bits ih =>
    cases second with
    | nil => simp [delimit] at h
    | cons bit' bits' =>
      have h' : true :: bit :: (delimit bits ++ rest) =
          true :: bit' :: (delimit bits' ++ suffix) := h
      obtain ⟨rfl, ht⟩ := List.cons.inj (List.cons.inj h').2
      obtain ⟨rfl, rfl⟩ := ih ht
      exact ⟨rfl, rfl⟩

private theorem length_flatMap_of_constant_length {α β : Type}
    (rows : List α) (f : α → List β) (width : ℕ) (hf : ∀ x, (f x).length = width) :
    (rows.flatMap f).length = rows.length * width := by
  induction rows with
  | nil => simp
  | cons row rows ih =>
    simp [List.flatMap_cons, hf, ih, Nat.succ_mul, Nat.add_comm]

theorem adjBits_length (G : FiniteGraph) : (adjBits G).length = G.n ^ 2 := by
  unfold adjBits
  rw [length_flatMap_of_constant_length (width := G.n)]
  · simp [pow_two]
  · simp

theorem encodeGraphPair_length (p : FiniteGraph × FiniteGraph) :
    (encodeGraphPair p).length =
      2 * p.1.n ^ 2 + p.2.n ^ 2 +
        4 * (Computability.encodeNat p.1.n).length +
        2 * (Computability.encodeNat p.2.n).length + 4 := by
  simp only [encodeGraphPair, encodeGraph, List.length_append, delimit_length, adjBits_length]
  omega

private theorem flatMap_eq_rows {α β : Type} {f g : α → List β} {rows : List α}
    (hl : ∀ x, (f x).length = (g x).length) (h : rows.flatMap f = rows.flatMap g) :
    ∀ x ∈ rows, f x = g x := by
  induction rows with
  | nil => simp
  | cons row rows ih =>
    obtain ⟨hrow, hrows⟩ := List.append_inj
      (by simpa only [List.flatMap_cons] using h) (hl row)
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hrow
    · exact ih hrows x hx

theorem encodeGraph_injective : Function.Injective encodeGraph := by
  classical
  rintro ⟨n, G⟩ ⟨m, H⟩ h
  obtain ⟨hc, ha⟩ := delimit_append_injective h
  have hn : n = m := by
    simpa only [Computability.decode_encodeNat] using congrArg Computability.decodeNat hc
  subst m
  change (List.finRange n).flatMap (fun u => (List.finRange n).map
    (fun v => decide (G.Adj u v))) = (List.finRange n).flatMap
    (fun u => (List.finRange n).map (fun v => decide (H.Adj u v))) at ha
  have hg : G = H := by
    ext u v
    have hrow := flatMap_eq_rows (fun _ => by simp) ha u (List.mem_finRange u)
    have hbit := List.map_inj_left.mp hrow v (List.mem_finRange v)
    simpa using hbit
  rw [hg]

theorem encodeGraphPair_injective : Function.Injective encodeGraphPair := by
  intro p q h
  obtain ⟨h₁, h₂⟩ := delimit_append_injective h
  exact Prod.ext (encodeGraph_injective h₁) (encodeGraph_injective h₂)

end OMA.S_wpc_graph_isomorphism_in_p
