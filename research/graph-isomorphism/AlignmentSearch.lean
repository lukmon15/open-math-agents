import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Data.List.OfFn

/-! Recover an isomorphism from decisions about partial assignments. -/
namespace GraphIsoResearch.AlignmentSearch

abbrev Assignment (n : ℕ) := List (Fin n × Fin n)

variable {n : ℕ}

/-- A partial assignment is feasible when some isomorphism honors every listed pair. -/
def Feasible (G H : SimpleGraph (Fin n)) (p : Assignment n) : Prop :=
  ∃ f : G ≃g H, ∀ uv ∈ p, f uv.1 = uv.2

/-- Query each candidate until finding a feasible extension, counting every call. -/
private def pick (oracle : Assignment n → Bool) (p : Assignment n) (u : Fin n) :
    List (Fin n) → Option (Fin n) × ℕ
  | [] => (none, 0)
  | v :: vs =>
    if oracle ((u, v) :: p) then (some v, 1)
    else
      let result := pick oracle p u vs
      (result.1, result.2 + 1)

private theorem pick_bound (oracle : Assignment n → Bool) (p : Assignment n) (u : Fin n)
    (vs : List (Fin n)) : (pick oracle p u vs).2 ≤ vs.length := by
  induction vs with
  | nil => simp [pick]
  | cons v vs ih =>
    cases h : oracle ((u, v) :: p) <;> simp [pick, h, ih]

private theorem pick_yes (oracle : Assignment n → Bool) (p : Assignment n) (u : Fin n)
    (vs : List (Fin n)) {v : Fin n} (h : (pick oracle p u vs).1 = some v) :
    oracle ((u, v) :: p) = true := by
  induction vs with
  | nil => simp [pick] at h
  | cons w ws ih =>
    cases hw : oracle ((u, w) :: p) with
    | false => exact ih (by simpa [pick, hw] using h)
    | true =>
      have e : w = v := by simpa [pick, hw] using h
      simpa only [e] using hw

private theorem pick_none (oracle : Assignment n → Bool) (p : Assignment n) (u : Fin n)
    (vs : List (Fin n)) (h : (pick oracle p u vs).1 = none) :
    ∀ v ∈ vs, oracle ((u, v) :: p) = false := by
  induction vs with
  | nil => simp
  | cons w ws ih =>
    cases hw : oracle ((u, w) :: p) with
    | true => simp [pick, hw] at h
    | false =>
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact hw
      · exact ih (by simpa [pick, hw] using h) v hv

private def searchAux (oracle : Assignment n → Bool) :
    List (Fin n) → Assignment n → Option (Assignment n) × ℕ
  | [], p => (some p, 0)
  | u :: us, p =>
    let chosen := pick oracle p u (List.finRange n)
    match chosen.1 with
    | none => (none, chosen.2)
    | some v =>
      let result := searchAux oracle us ((u, v) :: p)
      (result.1, chosen.2 + result.2)

/-- Search the vertices in order and return the resulting assignment and query count. -/
def search (oracle : Assignment n → Bool) : Option (Assignment n) × ℕ :=
  searchAux oracle (List.finRange n) []

private theorem searchAux_bound (oracle : Assignment n → Bool) (us : List (Fin n))
    (p : Assignment n) : (searchAux oracle us p).2 ≤ us.length * n := by
  induction us generalizing p with
  | nil => simp [searchAux]
  | cons u us ih =>
    have hb : (pick oracle p u (List.finRange n)).2 ≤ n := by
      simpa using pick_bound oracle p u (List.finRange n)
    cases hp : (pick oracle p u (List.finRange n)).1 with
    | none =>
      rw [searchAux]
      simp only [hp, List.length_cons, Nat.succ_mul]
      exact Nat.le_trans hb (Nat.le_add_left _ _)
    | some v =>
      rw [searchAux]
      simp only [hp, List.length_cons, Nat.succ_mul]
      exact Nat.add_comm _ _ ▸ Nat.add_le_add (ih ((u, v) :: p)) hb

theorem search_bound (oracle : Assignment n → Bool) : (search oracle).2 ≤ n * n := by
  simpa [search] using searchAux_bound oracle (List.finRange n) []

variable {G H : SimpleGraph (Fin n)} {oracle : Assignment n → Bool}

/-- The oracle is exact on every partial assignment, including inconsistent ones. -/
def Exact (oracle : Assignment n → Bool) (G H : SimpleGraph (Fin n)) : Prop :=
  ∀ p, oracle p = true ↔ Feasible G H p

private theorem searchAux_sound (hex : Exact oracle G H) (us : List (Fin n))
    {p q : Assignment n} (hbase : us = [] → Feasible G H p)
    (hresult : (searchAux oracle us p).1 = some q) :
    Feasible G H q ∧ (∀ uv ∈ p, uv ∈ q) ∧ ∀ u ∈ us, ∃ v, (u, v) ∈ q := by
  induction us generalizing p with
  | nil =>
    have e : p = q := by simpa [searchAux] using hresult
    subst q
    exact ⟨hbase rfl, fun _ h => h, by simp⟩
  | cons u us ih =>
    cases hp : (pick oracle p u (List.finRange n)).1 with
    | none => simp [searchAux, hp] at hresult
    | some v =>
      have he := (hex ((u, v) :: p)).mp (pick_yes oracle p u _ hp)
      obtain ⟨hq, hkeep, hcover⟩ :=
        ih (p := (u, v) :: p) (fun _ => he) (by simpa [searchAux, hp] using hresult)
      refine ⟨hq, fun uv huv => hkeep uv (List.mem_cons_of_mem _ huv), ?_⟩
      intro w hw
      rcases List.mem_cons.mp hw with rfl | hw
      · exact ⟨v, hkeep (w, v) (List.mem_cons_self)⟩
      · exact hcover w hw

private theorem searchAux_complete (hex : Exact oracle G H) (us : List (Fin n))
    {p : Assignment n} (hp : Feasible G H p) :
    ∃ q, (searchAux oracle us p).1 = some q := by
  induction us generalizing p with
  | nil => exact ⟨p, rfl⟩
  | cons u us ih =>
    cases he : (pick oracle p u (List.finRange n)).1 with
    | none =>
      obtain ⟨f, hf⟩ := hp
      have hy : oracle ((u, f u) :: p) = true := (hex _).mpr
        ⟨f, by
          intro uv huv
          rcases List.mem_cons.mp huv with rfl | huv
          · rfl
          · exact hf uv huv⟩
      rw [pick_none oracle p u _ he (f u) (List.mem_finRange _)] at hy
      contradiction
    | some v =>
      obtain ⟨q, hq⟩ := ih ((hex _).mp (pick_yes oracle p u _ he))
      exact ⟨q, by simpa [searchAux, he] using hq⟩

theorem search_sound (hex : Exact oracle G H) {q : Assignment n}
    (hq : (search oracle).1 = some q) :
    Feasible G H q ∧ ∀ u, ∃ v, (u, v) ∈ q := by
  have hbase (h : List.finRange n = []) : Feasible G H [] := by
    have hz : n = 0 := by simpa using congrArg List.length h
    subst n
    exact ⟨⟨Equiv.refl _, fun {u} => Fin.elim0 u⟩, by simp⟩
  obtain ⟨hf, _, hcover⟩ := searchAux_sound hex (List.finRange n) hbase hq
  exact ⟨hf, fun u => hcover u (List.mem_finRange u)⟩

theorem search_complete (hex : Exact oracle G H) (h : Nonempty (G ≃g H)) :
    ∃ q, (search oracle).1 = some q := by
  obtain ⟨f⟩ := h
  exact searchAux_complete hex _ ⟨f, by simp⟩

/-- Read the forward map from a completed assignment. Its fallback is never used
on an assignment returned by a correct oracle. -/
def image : Assignment n → Fin n → Fin n
  | [], u => u
  | (a, b) :: p, u => if a = u then b else image p u

private theorem image_eq (p : Assignment n) (f : Fin n → Fin n) (u : Fin n)
    (hf : ∀ uv ∈ p, f uv.1 = uv.2) (hu : ∃ v, (u, v) ∈ p) : image p u = f u := by
  induction p with
  | nil => simp at hu
  | cons uv p ih =>
    obtain ⟨a, b⟩ := uv
    by_cases h : a = u
    · subst a
      simp only [image]
      exact (hf (u, b) List.mem_cons_self).symm
    · simp only [image, if_neg h]
      apply ih (fun uv huv => hf uv (List.mem_cons_of_mem _ huv))
      obtain ⟨v, hv⟩ := hu
      rcases List.mem_cons.mp hv with e | hv
      · exact (h (congrArg Prod.fst e).symm).elim
      · exact ⟨v, hv⟩

private theorem readbacks (hex : Exact oracle G H) {q : Assignment n}
    (hq : (search oracle).1 = some q) :
    ∃ f : G ≃g H, (∀ u, image q u = f u) ∧
      ∀ v, image (q.map Prod.swap) v = f.symm v := by
  obtain ⟨⟨f, hf⟩, hc⟩ := search_sound hex hq
  refine ⟨f, fun u => image_eq q f u hf (hc u), ?_⟩
  intro v
  apply image_eq _ f.symm v
  · intro uv huv
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp huv
    change f.symm w.2 = w.1
    rw [← hf w hw]
    exact RelIso.symm_apply_apply f w.1
  · obtain ⟨w, hw⟩ := hc (f.symm v)
    have he : v = w := (RelIso.apply_symm_apply f v).symm.trans (hf _ hw)
    subst w
    exact ⟨f.symm v, List.mem_map.mpr ⟨_, hw, rfl⟩⟩

/-- Package a successful assignment as an actual isomorphism. Both directions are
read from the computed list, with no choice of a bijection in the implementation. -/
def foundIso (hex : Exact oracle G H) {q : Assignment n}
    (hq : (search oracle).1 = some q) : G ≃g H where
  toEquiv :=
    { toFun := image q
      invFun := image (q.map Prod.swap)
      left_inv := by
        obtain ⟨f, hf, hi⟩ := readbacks hex hq
        intro u
        rw [hf, hi, RelIso.symm_apply_apply]
      right_inv := by
        obtain ⟨f, hf, hi⟩ := readbacks hex hq
        intro v
        rw [hi, hf, RelIso.apply_symm_apply] }
  map_rel_iff' := by
    obtain ⟨f, hf, _⟩ := readbacks hex hq
    intro u v
    change H.Adj (image q u) (image q v) ↔ G.Adj u v
    rw [hf, hf, f.map_rel_iff]

theorem search_correct (hex : Exact oracle G H) :
    (∃ q, (search oracle).1 = some q) ↔ Nonempty (G ≃g H) :=
  ⟨fun ⟨_, hq⟩ => ⟨foundIso hex hq⟩, search_complete hex⟩

/-- Return the computed permutation when the oracle admits a full alignment. -/
def solve (hex : Exact oracle G H) : Option (G ≃g H) :=
  match h : (search oracle).1 with
  | none => none
  | some q => some (foundIso hex (q := q) h)

theorem solve_correct (hex : Exact oracle G H) :
    (solve hex).isSome = true ↔ Nonempty (G ≃g H) := by
  rw [← search_correct hex]
  unfold solve
  split <;> simp_all

end GraphIsoResearch.AlignmentSearch
