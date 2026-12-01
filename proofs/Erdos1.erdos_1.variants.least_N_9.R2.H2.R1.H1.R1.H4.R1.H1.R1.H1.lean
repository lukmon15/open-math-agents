import OMAReductions.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H1_R1_H4_R1_H1_R1

/-! Complete verified core for Double-Exact Gap-Aware Envelope + V9 Truncated Search Engine. -/

namespace OMA.SumDistinct9Fast

open Finset

structure Holds (p : Prop) : Type where
  out : p

def rank (A : Finset ℕ) (t : ℤ) : ℕ :=
  ∑ S ∈ A.powerset, if ((S.sum id : ℕ) : ℤ) ≤ t then 1 else 0

theorem rank_insert {a : ℕ} {A : Finset ℕ} (ha : a ∉ A) (t : ℤ) :
    rank (insert a A) t = rank A t + rank A (t - a) := by
  unfold rank
  rw [sum_powerset_insert ha]
  congr 1
  refine sum_congr rfl fun s hs ↦ ?_
  rw [sum_insert (fun hh => ha (mem_powerset.mp hs hh)), id_eq, Nat.cast_add]
  change (if (a : ℤ) + ↑(s.sum id : ℕ) ≤ t then _ else _) =
    (if ↑(s.sum id : ℕ) ≤ t - ↑a then _ else _)
  split_ifs <;> omega

theorem rank_mono (A : Finset ℕ) {s t : ℤ} (h : s ≤ t) : rank A s ≤ rank A t := by
  unfold rank
  apply sum_le_sum
  intro S _
  split_ifs <;> omega

theorem rank_le (A : Finset ℕ) (t : ℤ) : rank A t ≤ 2 ^ A.card := by
  unfold rank
  calc
    _ ≤ ∑ _S ∈ A.powerset, 1 := sum_le_sum fun S _ => by split_ifs <;> omega
    _ = _ := by simp

def sums (A : Finset ℕ) := A.powerset.image (fun S => ((S.sum id : ℕ) : ℤ))

theorem rank_count {A : Finset ℕ} {N : ℕ} (h : Erdos1.IsSumDistinctSet A N) (t : ℤ) :
    rank A t = ((sums A).filter (· ≤ t)).card := by
  have inj : Set.InjOn (fun S : Finset ℕ => ((S.sum id : ℕ) : ℤ)) (A.powerset : Set _) := by
    intro S hs T ht he
    change ((S.sum id : ℕ) : ℤ) = ((T.sum id : ℕ) : ℤ) at he
    exact congrArg Subtype.val (@h.2 ⟨S, hs⟩ ⟨T, ht⟩ (Int.ofNat_inj.mp he))
  rw [card_filter]
  unfold rank sums
  rw [sum_image inj]

theorem window {A : Finset ℕ} {N : ℕ} (h : Erdos1.IsSumDistinctSet A N)
    (t : ℤ) (w : ℕ) : rank A (t+w) ≤ rank A t + w := by
  rw [rank_count h, rank_count h]
  let B := sums A
  have hs : B.filter (· ≤ t+w) ⊆ B.filter (· ≤ t) ∪ Ioc t (t+w) := by
    intro x hx
    obtain ⟨hx, hhi⟩ := mem_filter.mp hx
    by_cases hl : x ≤ t
    · exact mem_union_left _ (mem_filter.mpr ⟨hx,hl⟩)
    · exact mem_union_right _ (mem_Ioc.mpr ⟨by omega,hhi⟩)
  have hh := (card_le_card hs).trans (card_union_le _ _)
  simpa [B] using hh

theorem sumDistinct_subset {A B : Finset ℕ} {N M : ℕ} (h : Erdos1.IsSumDistinctSet A N)
    (hBA : B ⊆ A) (hBM : ∀ x ∈ B, x ≤ M) : Erdos1.IsSumDistinctSet B M := by
  refine ⟨fun x hx => mem_Icc.mpr ⟨(mem_Icc.mp (h.1 (hBA hx))).1, hBM x hx⟩, ?_⟩
  rintro ⟨S, hS⟩ ⟨T, hT⟩ he
  have e := @h.2 ⟨S, mem_powerset.mpr ((mem_powerset.mp hS).trans hBA)⟩
    ⟨T, mem_powerset.mpr ((mem_powerset.mp hT).trans hBA)⟩ he
  have hST : S = T := congrArg Subtype.val e
  exact Subtype.ext hST

theorem exists_rank {A : Finset ℕ} {N : ℕ} (h : Erdos1.IsSumDistinctSet A N)
    {m : ℕ} (hm : m ≤ 2 ^ A.card) : ∃ t : ℤ, rank A t = m := by
  have htotal : rank A (A.sum id : ℕ) = 2 ^ A.card := by
    unfold rank
    have he (s : Finset ℕ) (hs : s ∈ A.powerset) : ((s.sum id : ℕ) : ℤ) ≤ (A.sum id : ℕ) := by
      exact_mod_cast sum_le_sum_of_subset (mem_powerset.mp hs)
    rw [sum_congr rfl (fun s hs => if_pos (he s hs))]
    simp
  have hex : ∃ n : ℕ, m ≤ rank A ((n:ℤ)-1) :=
    ⟨A.sum id+1, by simpa only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right, htotal] using hm⟩
  let n := Nat.find hex
  have hn : m ≤ rank A ((n:ℤ)-1) := Nat.find_spec hex
  refine ⟨(n:ℤ)-1, le_antisymm ?_ hn⟩
  cases heq : n with
  | zero =>
    unfold rank
    rw [sum_eq_zero (fun S _ => if_neg (by omega : ¬ ((S.sum id : ℕ) : ℤ) ≤ (0:ℕ)-1))]
    omega
  | succ k =>
    have hlt : ¬ m ≤ rank A ((k:ℤ)-1) := Nat.find_min hex (by change k < n; omega)
    have hw := window h ((k:ℤ)-1) 1
    simp only [Nat.cast_one, sub_add_cancel] at hw
    simpa [heq] using (show rank A (k:ℤ) ≤ m by omega)

def row : ℕ → ℕ
  | 0 => 0x400
  | 1 => 0x200800
  | 2 => 0x40100400c00
  | 3 => 0x8020080200701c0601000
  | 4 => 0x10040100401003c0f03c0e0380d02c0b0280801400
  | 5 => 0x2008020080200801f07c1f07c1e0781e0741d0701a0681a06419060160581504c100400f0340a01800
  | 6 => 0x401004010040100400fc3f0fc3f0fc3e0f83e0f83d0f43d0f03c0ec390e4390e4380e0380dc370d8340d0340cc330c8300c02f0b42a0a82a0a4290a0260982508c200801f0741a05816054130400c01c00
  | 7 => 0x802008020080200802007f1fc7f1fc7f1fc7e1f87e1f87e1f47d1f47d1f07c1f07b1ec7a1e0781e0781e0771dc771dc761d8761d4751d0721c8721c8711c4711c0701bc6d1b46d1b06c1ac691a4681986318c6318c6218862184611805e1785e1745d1705a1685915c541505414c53148501404f1344a1284911c44100401003f0fc3e0f03c0ec390d8360d4330c02c0b02b0a4260881d0741c0681704c0e02000
  | 8 => 0x100401004010040100401003fcff3fcff3fcff3fcfe3f8fe3f8fe3f8fd3f4fd3f4fd3f0fc3f0fc3ecfb3ecfa3e8f93dcf73dcf73dcf73d8f63d8f63d8f53d4f53d4f43d0f43ccf33c8f03c0f03c0f03bcef3bcef3b8ee3b8ed3b4ec3a8ea3a8ea3a4e93a4e83a0e7394e5394e4390e3384e1380de36cdb36cdb36cda368da368d9364d9360d835cd5354d5354d4350d434cd3348d0340d033ccf338cc330cb324c6318c6318c5314c5310c430cc1304c1300c02fcbd2f4bc2e8b72dcb72d8b62d4b32ccb22c0ad2b4ac2a8a728ca328ca3288a2288a1284a02789e2789d2749c2689a26497250942509324c922409023c8d2288a2248721080200801fc7f1f87c1f07b1e4761d8751cc701b06c1ac69198621745d1745c1705b164591605614c53148501344912448118430fc3a0e8390dc340c02b094250902207c1b0581002400
  | _ => 0

def expand (n m : ℕ) := ((row n) >>> (10*m)) % 1024

def every (p : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => p n && every p n

theorem every_spec {p : ℕ → Bool} {n : ℕ} (h : every p n = true)
    {i : ℕ} (hi : i < n) : p i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    have hh : p n = true ∧ every p n = true := by simpa only [every, Bool.and_eq_true] using h
    by_cases he : i=n
    · simpa [he] using hh.1
    · exact ih hh.2 (by omega)

theorem every_intro {p : ℕ → Bool} {n : ℕ} (h : ∀ i, i < n → p i = true) :
    every p n = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [every,Bool.and_eq_true]
    exact ⟨h n (Nat.lt_succ_self n),ih fun i hi => h i (Nat.lt_succ_of_lt hi)⟩

def everyFrom (p : ℕ → Bool) (lo : ℕ) : ℕ → Bool
  | 0 => true
  | n+1 => p (lo+n) && everyFrom p lo n

theorem every_zero (p : ℕ → Bool) : every p 0 = true := rfl

theorem every_append {p : ℕ → Bool} {a n : ℕ} (c : ℕ) (h1 : every p a = true)
    (h2 : everyFrom p a n = true) (hc : a+n = c) : every p c = true := by
  subst hc
  induction n with
  | zero => exact h1
  | succ n ih =>
    have hh : p (a+n) = true ∧ everyFrom p a n = true := by
      simpa only [everyFrom,Bool.and_eq_true] using h2
    change every p (a+n+1) = true
    simp only [every,Bool.and_eq_true]
    exact ⟨hh.1,ih hh.2⟩

def rowCheck (n : ℕ) : Bool :=
  every (fun i => every (fun j => decide
    (expand (n+1) (i+j) ≤ expand n i + max i (expand n j))) (i+1)) (2^n+1)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem rowsChecked : every rowCheck 8 = true := by decide +kernel

theorem step_table (n : Fin 8) (i j : Fin (2^n.val+1)) (h : j ≤ i) :
    expand (n.val+1) (i.val+j.val) ≤ expand n.val i.val + max i.val (expand n.val j.val) := by
  have hx := every_spec rowsChecked n.isLt
  exact of_decide_eq_true (every_spec (every_spec (p := fun i => _) (show
    every _ (2^n.val+1) = true from hx) i.isLt) (Nat.lt_succ_of_le h))

theorem growth (A : Finset ℕ) (w : ℕ) (hw : ∀ x ∈ A, x ≤ w)
    (h8 : A.card ≤ 8) (t : ℤ) : expand A.card (rank A t) ≤ rank A (t+w) := by
  induction A using Finset.induction_on generalizing t with
  | empty =>
    simp only [rank, powerset_empty, sum_singleton, sum_empty, Nat.cast_zero, card_empty]
    split_ifs <;> first | decide | omega
  | @insert a A ha ih =>
    have hb : ∀ x ∈ A, x ≤ w := fun x hx => hw _ (mem_insert_of_mem hx)
    have haw := hw _ (mem_insert_self a A)
    rw [card_insert_of_notMem ha] at h8 ⊢
    rw [rank_insert ha, rank_insert ha]
    let i := rank A t
    let j := rank A (t-a)
    have ji : j ≤ i := rank_mono A (by omega)
    have hi := rank_le A t
    have hj := rank_le A (t-a)
    have hh := step_table ⟨A.card,by omega⟩ ⟨i, Nat.lt_succ_of_le hi⟩
      ⟨j,Nat.lt_succ_of_le hj⟩ ji
    have hb0 := ih hb (by omega) t
    have hb1 := ih hb (by omega) (t-a)
    have hs := rank_mono A (show t ≤ t + w - a by omega)
    have he : t - a + w = t + w - a := by ring
    rw [he] at hb1
    exact hh.trans (Nat.add_le_add hb0 (max_le hs hb1))

def minFrom (f : ℕ → ℕ) (lo : ℕ) : ℕ → ℕ
  | 0 => 512
  | n+1 => min (f (lo+n)) (minFrom f lo n)

theorem minFrom_le (f : ℕ → ℕ) (lo n a : ℕ) (hlo : lo ≤ a) (hi : a < lo+n) :
    minFrom f lo n ≤ f a := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : a = lo+n
    · rw [h]; exact min_le_left _ _
    · exact (min_le_right _ _).trans (ih (by omega))

theorem minFrom_mono (f g : ℕ → ℕ) (h : ∀ x, f x ≤ g x) (a l : ℕ) :
    minFrom f a l ≤ minFrom g a l := by
  induction l with
  | zero => exact le_rfl
  | succ l ih => exact min_le_min (h _) ih

def bell (n m b : ℕ) (f : ℕ → ℕ → ℕ) : ℕ :=
  minFrom (fun j =>
    let i := m-j
    let lo := expand n i-i
    let other := max (i-j) (expand n j-j)
    if lo+other ≤ b then minFrom (fun d => f i d + f j (b-d)) lo (b-other+1-lo)
    else 512) (m-2^n) (m/2+1-(m-2^n))

theorem bell_mono (n m b : ℕ) {f g : ℕ → ℕ → ℕ} (h : ∀ m b, f m b ≤ g m b) :
    bell n m b f ≤ bell n m b g := by
  unfold bell
  apply minFrom_mono; intro j; dsimp only; split_ifs
  · exact minFrom_mono _ _ (fun d => Nat.add_le_add (h _ _) (h _ _)) _ _
  · exact le_rfl

def bellExact (n m b : ℕ) (f : ℕ → ℕ → ℕ) : ℕ :=
  minFrom (fun j =>
    let i := m - j
    if expand n j ≤ i ∧ expand n i - i + (i - j) ≤ b then
      f i (b - (i - j)) + f j (i - j)
    else 512) (m - 2^n) (m/2 + 1 - (m - 2^n))

theorem bellExact_mono (n m b : ℕ) {f g : ℕ → ℕ → ℕ} (h : ∀ m b, f m b ≤ g m b) :
    bellExact n m b f ≤ bellExact n m b g := by
  unfold bellExact
  apply minFrom_mono; intro j; dsimp only; split_ifs
  · exact Nat.add_le_add (h _ _) (h _ _)
  · exact le_rfl

def bellGap (g m b : ℕ) (f : ℕ → ℕ → ℕ) : ℕ :=
  minFrom (fun j =>
    let i := m - j
    let dlo := expand 8 i - i
    let elo := max (i - j - g) (expand 8 j - j)
    let ehi := min (i - j) (b - dlo)
    if expand 8 j ≤ i ∧ dlo ≤ b ∧ elo ≤ ehi then
      minFrom (fun e => f i (b - e) + f j e) elo (ehi + 1 - elo)
    else 512) (m - 256) (m/2 + 1 - (m - 256))

theorem bellGap_mono (g m b : ℕ) {f g' : ℕ → ℕ → ℕ} (h : ∀ m b, f m b ≤ g' m b) :
    bellGap g m b f ≤ bellGap g m b g' := by
  unfold bellGap
  apply minFrom_mono; intro j; dsimp only; split_ifs
  · exact minFrom_mono _ _ (fun e => Nat.add_le_add (h _ _) (h _ _)) _ _
  · exact le_rfl

def bellExactMax8 (m N : ℕ) : ℕ :=
  minFrom (fun j =>
    let i := m - j
    if expand 8 j ≤ i ∧ expand 8 i - i + (i - j) ≤ N then
      (expand 8 i - i) + (expand 8 j - j)
    else 512) (m - 256) (m/2 + 1 - (m - 256))

theorem bellExactMax8_sound {A : Finset ℕ} {N M : ℕ} (h : Erdos1.IsSumDistinctSet A N)
    (hc : A.card = 9) (hNA : N ∈ A) (hM : ∀ x ∈ A.erase N, x ≤ M) (hMN : M ≤ N)
    (m : ℕ) (hm : m ≤ 512) : bellExactMax8 m N ≤ M := by
  obtain ⟨t, ht⟩ := exists_rank h (m := m) (by rw [hc]; exact hm)
  let U := A.erase N
  have hNU : N ∉ U := notMem_erase _ _
  have hUeq : insert N U = A := insert_erase hNA
  have hUcard : U.card = 8 := by rw [card_erase_of_mem hNA, hc]
  have hUleN : ∀ x ∈ U, x ≤ N := fun x hx => (hM x hx).trans hMN
  let i := rank U t
  let j := rank U (t - N)
  have hji : j ≤ i := rank_mono U (by omega)
  have hi : i ≤ 256 := by simpa [hUcard] using rank_le U t
  have hij : i + j = m := by rw [← ht, ← hUeq, rank_insert hNU]
  have hgiN : i ≤ rank U (t + N) := rank_mono U (by omega)
  have hgN0 : expand 8 i ≤ rank U (t + N) := by simpa [hUcard] using growth U N hUleN (by omega) t
  have hgN1 : expand 8 j ≤ i := by
    have h1 := growth U N hUleN (by omega) (t - N)
    have he : t - (N : ℤ) + (N : ℤ) = t := by ring
    rw [he, hUcard] at h1
    exact h1
  have hwinN : rank A (t + N) ≤ m + N := by rw [← ht]; exact window h t N
  rw [← hUeq, rank_insert hNU] at hwinN
  have heN : t + (N : ℤ) - (N : ℤ) = t := by ring
  rw [heN] at hwinN
  change rank U (t + N) + i ≤ m + N at hwinN
  have hgiM : i ≤ rank U (t + M) := rank_mono U (by omega)
  have hgjM : j ≤ rank U (t - N + M) := rank_mono U (by omega)
  have hgM0 : expand 8 i ≤ rank U (t + M) := by simpa [hUcard] using growth U M hM (by omega) t
  have hgM1 : expand 8 j ≤ rank U (t - N + M) := by simpa [hUcard] using growth U M hM (by omega) (t - N)
  have hwinM : rank A (t + M) ≤ m + M := by rw [← ht]; exact window h t M
  rw [← hUeq, rank_insert hNU] at hwinM
  have hshM : t + (M : ℤ) - (N : ℤ) = t - (N : ℤ) + (M : ℤ) := by ring
  rw [hshM] at hwinM
  change rank U (t + M) + rank U (t - N + M) ≤ m + M at hwinM
  unfold bellExactMax8
  refine (minFrom_le _ _ _ j (by omega) (by omega)).trans ?_
  dsimp only
  have hsub : m - j = i := by omega
  rw [hsub, if_pos ⟨hgN1, by omega⟩]
  omega

def envelope (r : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, m, _ => expand r m - m
  | k+1, m, b => bell (r + k) m b (envelope r k)

theorem envelope_sound (P B : Finset ℕ) (hd : Disjoint P B)
    (r w M : ℕ) (hr : B.card = r) (hw : ∀ x ∈ B, x ≤ w) (hwM : w ≤ M)
    (hP : ∀ x ∈ P, x ≤ M) (hsize : (P ∪ B).card ≤ 8) (t : ℤ) (b : ℕ)
    (hwin : rank (P ∪ B) (t+M) ≤ rank (P ∪ B) t + b) :
    envelope r P.card (rank (P ∪ B) t) b + rank (P ∪ B) t ≤ rank (P ∪ B) (t+w) := by
  induction P using Finset.induction_on generalizing b t with
  | empty =>
    simp only [empty_union, card_empty, envelope] at *
    have hh := growth B w hw (by omega) t
    rw [hr] at hh
    have hg := rank_mono B (show t ≤ t+w by omega)
    omega
  | @insert a P ha ih =>
    let U := P ∪ B
    have haB : a ∉ B := fun hx => disjoint_left.mp hd (mem_insert_self _ _) hx
    have haU : a ∉ U := fun hx => (mem_union.mp hx).elim ha haB
    have hdis : Disjoint P B := hd.mono_left (subset_insert _ _)
    have hcard : U.card = r + P.card := by rw [card_union_of_disjoint hdis, hr, Nat.add_comm]
    have hsmall : U.card ≤ 8 := by
      rw [insert_union, card_insert_of_notMem haU] at hsize; omega
    have hU : ∀ x ∈ U, x ≤ M := fun x hx =>
      (mem_union.mp hx).elim (fun h => hP _ (mem_insert_of_mem h)) (fun h => (hw _ h).trans hwM)
    have haM := hP _ (mem_insert_self _ _)
    let i := rank U t
    let j := rank U (t - a)
    let d := rank U (t + M) - i
    have hji : j ≤ i := rank_mono U (by omega)
    have hi := rank_le U t
    rw [hcard] at hi
    have h0 := growth U M hU hsmall t
    have h1 := growth U M hU hsmall (t - a)
    rw [hcard] at h0 h1
    have g0 := rank_mono U (show t ≤ t + M by omega)
    have g1 := rank_mono U (show t ≤ t + M - a by omega)
    have eqShift (z : ℕ) : t - a + z = t + z - a := by ring
    rw [eqShift] at h1
    rw [insert_union, rank_insert haU, rank_insert haU] at hwin
    change rank U (t + M) + rank U (t + M - a) ≤ i + j + b at hwin
    change expand (r + P.card) i ≤ rank U (t + M) at h0
    change expand (r + P.card) j ≤ rank U (t + M - a) at h1
    change i ≤ rank U (t + M) at g0
    change i ≤ rank U (t + M - a) at g1
    let L := expand (r + P.card) i - i
    let K := max (i - j) (expand (r + P.card) j - j)
    have hdlo : L ≤ d := by dsimp [L, d]; omega
    have hdhi : d + K ≤ b := by dsimp [d, K]; omega
    have e0 := ih hdis (fun x hx => hP _ (mem_insert_of_mem hx)) (by omega) t d (by
      change rank U (t + M) ≤ i + d; dsimp [d]; omega)
    have e1 := ih hdis (fun x hx => hP _ (mem_insert_of_mem hx)) (by omega) (t - a) (b - d) (by
      rw [eqShift]; change rank U (t + M - a) ≤ j + (b - d); dsimp [d]; omega)
    rw [eqShift] at e1
    rw [insert_union, rank_insert haU, rank_insert haU, card_insert_of_notMem ha]
    change bell (r + P.card) (i + j) b (envelope r P.card) + (i + j) ≤ rank U (t + w) + rank U (t + w - a)
    unfold bell
    refine Nat.le_trans (Nat.add_le_add_right (minFrom_le _ _ _ j (by omega) (by omega)) _) ?_
    dsimp only
    rw [Nat.add_sub_cancel]
    change (if L + K ≤ b then minFrom _ L (b - K + 1 - L) else 512) + (i + j) ≤ _
    rw [if_pos (by omega)]
    refine Nat.le_trans (Nat.add_le_add_right (minFrom_le _ _ _ d hdlo (by omega)) _) ?_
    change envelope r P.card i d + i ≤ rank U (t + w) at e0
    change envelope r P.card j (b - d) + j ≤ rank U (t + w - a) at e1
    omega

def envExact8 (r m b : ℕ) : ℕ :=
  bellExact 7 m b (envelope r (7 - r))

theorem envExact8_sound {U B : Finset ℕ} {r w M : ℕ}
    (hMU : M ∈ U) (hU : ∀ x ∈ U, x ≤ M) (hUcard : U.card = 8)
    (hBU : B ⊆ U.erase M) (hr : B.card = r)
    (hw : ∀ x ∈ B, x ≤ w) (hwM : w ≤ M) (t : ℤ) (b : ℕ)
    (hwin : rank U (t + M) ≤ rank U t + b) :
    envExact8 r (rank U t) b + rank U t ≤ rank U (t + w) := by
  let V := U.erase M
  have hMV : M ∉ V := notMem_erase _ _
  have hUeq : insert M V = U := insert_erase hMU
  have hVcard : V.card = 7 := by rw [card_erase_of_mem hMU, hUcard]
  have hVle : ∀ x ∈ V, x ≤ M := fun x hx => hU x (mem_of_mem_erase hx)
  let P := V \ B
  have hdis : Disjoint P B := disjoint_sdiff_self_left
  have hPB : P ∪ B = V := sdiff_union_of_subset hBU
  have hPcard : P.card = 7 - r := by rw [card_sdiff_of_subset hBU, hVcard, hr]
  have hPle : ∀ x ∈ P, x ≤ M := fun x hx => hVle x (mem_sdiff.mp hx).1
  let i := rank V t
  let j := rank V (t - M)
  have hji : j ≤ i := rank_mono V (by omega)
  have hi : i ≤ 128 := by simpa [hVcard] using rank_le V t
  have hgi : i ≤ rank V (t + M) := rank_mono V (by omega)
  have hg0 : expand 7 i ≤ rank V (t + M) := by simpa [hVcard] using growth V M hVle (by omega) t
  have hg1 : expand 7 j ≤ i := by
    have h1 := growth V M hVle (by omega) (t - M)
    have he : t - (M : ℤ) + (M : ℤ) = t := by ring
    rw [he, hVcard] at h1
    exact h1
  rw [← hUeq, rank_insert hMV, rank_insert hMV] at hwin ⊢
  have he2 : t + (M : ℤ) - (M : ℤ) = t := by ring
  rw [he2] at hwin
  change rank V (t + M) + i ≤ i + j + b at hwin
  have e0 := envelope_sound P B hdis r w M hr hw hwM hPle (by rw [hPB, hVcard]; omega)
    t (b - (i - j)) (by rw [hPB]; change rank V (t + M) ≤ i + (b - (i - j)); omega)
  have hshM : t - (M : ℤ) + (M : ℤ) = t := by ring
  have e1 := envelope_sound P B hdis r w M hr hw hwM hPle (by rw [hPB, hVcard]; omega)
    (t - M) (i - j) (by rw [hPB, hshM]; change i ≤ j + (i - j); omega)
  rw [hPB, hPcard] at e0 e1
  have hshw : t - (M : ℤ) + (w : ℤ) = t + (w : ℤ) - (M : ℤ) := by ring
  rw [hshw] at e1
  change envelope r (7 - r) i (b - (i - j)) + i ≤ rank V (t + w) at e0
  change envelope r (7 - r) j (i - j) + j ≤ rank V (t + w - M) at e1
  change bellExact 7 (i + j) b (envelope r (7 - r)) + (i + j) ≤ rank V (t + w) + rank V (t + w - M)
  unfold bellExact
  refine Nat.le_trans (Nat.add_le_add_right (minFrom_le _ _ _ j (by omega) (by omega)) _) ?_
  dsimp only
  rw [Nat.add_sub_cancel]
  rw [if_pos ⟨hg1, by omega⟩]
  omega

theorem gap_bound_on_subset {A B : Finset ℕ} {N M r m : ℕ}
    (h : Erdos1.IsSumDistinctSet A N) (hc : A.card = 9)
    (hNA : N ∈ A) (hMA : M ∈ A.erase N) (hMle : ∀ x ∈ A.erase N, x ≤ M) (hMN : M ≤ N)
    (hB : B ⊆ (A.erase N).erase M) (hne : B.Nonempty) (hr : B.card = r)
    (hm : m ≤ 512) :
    bellGap (N - M) m M (envExact8 r) ≤ B.max' hne := by
  obtain ⟨t, ht⟩ := exists_rank h (m := m) (by rw [hc]; exact hm)
  let U := A.erase N
  have hNU : N ∉ U := notMem_erase _ _
  have hUeq : insert N U = A := insert_erase hNA
  have hUcard : U.card = 8 := by rw [card_erase_of_mem hNA, hc]
  have hUsd : Erdos1.IsSumDistinctSet U M := sumDistinct_subset h (erase_subset _ _) hMle
  let w := B.max' hne
  have hw : ∀ x ∈ B, x ≤ w := fun x hx => le_max' B x hx
  have hwM : w ≤ M := hMle w (mem_of_mem_erase (hB (max'_mem B hne)))
  let i := rank U t
  let j := rank U (t - N)
  have hji : j ≤ i := rank_mono U (by omega)
  have hi : i ≤ 256 := by simpa [hUcard] using rank_le U t
  have hij : i + j = m := by rw [← ht, ← hUeq, rank_insert hNU]
  have hgi : i ≤ rank U (t + M) := rank_mono U (by omega)
  have hg0 : expand 8 i ≤ rank U (t + M) := by simpa [hUcard] using growth U M hMle (by omega) t
  have hg1 : expand 8 j ≤ rank U (t - N + M) := by simpa [hUcard] using growth U M hMle (by omega) (t - N)
  have hmono : rank U (t - N + M) ≤ i := rank_mono U (by omega)
  have hwinG : i ≤ rank U (t - N + M) + (N - M) := by
    have hw' := window hUsd (t - N + M) (N - M)
    have hadd : t - (N : ℤ) + (M : ℤ) + ((N - M : ℕ) : ℤ) = t := by omega
    rwa [hadd] at hw'
  have hwinA : rank A (t + M) ≤ m + M := by rw [← ht]; exact window h t M
  rw [← hUeq, rank_insert hNU] at hwinA
  have hsh : t + (M : ℤ) - (N : ℤ) = t - (N : ℤ) + (M : ℤ) := by ring
  rw [hsh] at hwinA
  change rank U (t + M) + rank U (t - N + M) ≤ m + M at hwinA
  let e := rank U (t - N + M) - j
  have hje : j ≤ rank U (t - N + M) := rank_mono U (by omega)
  have helo : max (i - j - (N - M)) (expand 8 j - j) ≤ e := by dsimp [e]; omega
  have hehi : e ≤ min (i - j) (M - (expand 8 i - i)) := by dsimp [e]; omega
  have e0 := envExact8_sound hMA hMle hUcard hB hr hw hwM t (M - e) (by
    change rank U (t + M) ≤ i + (M - e); dsimp [e]; omega)
  have e1 := envExact8_sound hMA hMle hUcard hB hr hw hwM (t - N) e (by
    change rank U (t - N + M) ≤ j + e; dsimp [e]; omega)
  have hshw : t - (N : ℤ) + (w : ℤ) = t + (w : ℤ) - (N : ℤ) := by ring
  rw [hshw] at e1
  change envExact8 r i (M - e) + i ≤ rank U (t + w) at e0
  change envExact8 r j e + j ≤ rank U (t + w - N) at e1
  have hwinW : rank A (t + w) ≤ m + w := by rw [← ht]; exact window h t w
  rw [← hUeq, rank_insert hNU] at hwinW
  change rank U (t + w) + rank U (t + w - N) ≤ m + w at hwinW
  have hstep : bellGap (N - M) m M (envExact8 r) ≤ envExact8 r i (M - e) + envExact8 r j e := by
    unfold bellGap
    refine (minFrom_le _ _ _ j (by omega) (by omega)).trans ?_
    dsimp only
    have hsub : m - j = i := by omega
    rw [hsub, if_pos ⟨hg1.trans hmono, by omega, helo.trans hehi⟩]
    exact minFrom_le _ _ _ e helo (by omega)
  omega

-- ==================== CERTIFIED STAGE TABLES ====================

def digit (x i : ℕ) := (x >>> (8*i)) % 256

def stageRow (s : ℕ × ℕ × ℕ × ℕ) (m : ℕ) : ℕ :=
  if m < s.1 then 0 else (s.2.2.2 >>> (s.2.2.1*(m-s.1))) % (1 <<< s.2.2.1)

def lookup (s : ℕ × ℕ × ℕ × ℕ) (m b : ℕ) : ℕ :=
  let v := stageRow s m
  let lo := digit v 0
  if m < s.2.1 ∧ lo ≤ b ∧ b < lo + digit v 1 then digit v (2+(b-lo)) else 0

def rowOK (s : ℕ × ℕ × ℕ × ℕ) (f : ℕ → ℕ → ℕ) (m : ℕ) : Bool :=
  let v := stageRow s m
  every (fun j =>
    let z := digit v (2+j)
    if z == 0 then true else decide (z ≤ f m (digit v 0+j))) (digit v 1)

def verifyStage (s : ℕ × ℕ × ℕ × ℕ) (f : ℕ → ℕ → ℕ) : Bool :=
  every (rowOK s f) s.2.1

theorem verifyStage_of_rows (s : ℕ × ℕ × ℕ × ℕ) (f : ℕ → ℕ → ℕ) (n : ℕ)
    (hn : s.2.1 = n) (h : every (rowOK s f) n = true) : verifyStage s f = true := by
  subst hn; exact h

theorem lookup_le {s : ℕ × ℕ × ℕ × ℕ} {f : ℕ → ℕ → ℕ}
    (h : verifyStage s f = true) (m b : ℕ) : lookup s m b ≤ f m b := by
  let v := stageRow s m
  let lo := digit v 0
  unfold lookup
  change (if m < s.2.1 ∧ lo ≤ b ∧ b < lo + digit v 1 then digit v (2+(b-lo)) else 0) ≤ _
  split_ifs with hb
  · have row := every_spec h hb.1
    change every (fun j => if digit v (2+j) == 0 then true else
      decide (digit v (2+j) ≤ f m (lo+j))) (digit v 1) = true at row
    have cell := every_spec row (i := b - lo) (by omega)
    by_cases hz : digit v (2+(b-lo)) = 0
    · rw [hz]; omega
    · simp only [beq_iff_eq, if_neg hz, decide_eq_true_eq] at cell
      rwa [show lo + (b - lo) = b by omega] at cell
  · omega

def certified (st : ℕ → ℕ → ℕ × ℕ × ℕ × ℕ) (r : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, m, _ => expand r m - m
  | k+1, m, b => lookup (st r (k+1)) m b

theorem certified_le_envelope (st : ℕ → ℕ → ℕ × ℕ × ℕ × ℕ) (r : ℕ) :
    ∀ k, (∀ j, j < k → verifyStage (st r (j+1)) (fun m b => bell (r+j) m b (certified st r j)) = true) →
    ∀ m b, certified st r k m b ≤ envelope r k m b := by
  intro k
  induction k with
  | zero => intro _ m b; exact le_rfl
  | succ k ih =>
    intro hv m b
    have hk := hv k (Nat.lt_succ_self k)
    have hprev := ih (fun j hj => hv j (Nat.lt_succ_of_lt hj))
    exact (lookup_le hk m b).trans (bell_mono (r + k) m b hprev)

theorem certified_exact8_le (st : ℕ → ℕ → ℕ × ℕ × ℕ × ℕ) (r : ℕ)
    (hinner : ∀ j, j < 7 - r → verifyStage (st r (j+1)) (fun m b => bell (r+j) m b (certified st r j)) = true)
    (hexact : verifyStage (st r (8 - r)) (fun m b => bellExact 7 m b (certified st r (7 - r))) = true)
    (m b : ℕ) :
    lookup (st r (8 - r)) m b ≤ envExact8 r m b := by
  exact (lookup_le hexact m b).trans (bellExact_mono 7 m b (certified_le_envelope st r (7 - r) hinner))

-- ==================== V9 TRUNCATED SEARCH ENGINE (160 / 320 / 480) ====================

def FZ (c : Nat) : Nat := Nat.sub (Nat.sub (Nat.pow 2 (2*c+1)) 1) (Nat.pow 2 c)
def F0 : Nat := FZ 1450
def maskPow (w : Nat) : Nat := Nat.sub (Nat.pow 2 w) 1
def MASK482 : Nat := maskPow 482
def MASK802 : Nat := maskPow 802
theorem MASK482_eq : MASK482 = maskPow 482 := rfl
theorem MASK802_eq : MASK802 = maskPow 802 := rfl
def fcommon (F p : Nat) : Nat := Nat.land (Nat.land F (Nat.mul F p)) (Nat.div F p)
def fopts (l p F : Nat) : Nat := Nat.land (Nat.shiftRight F 1450) (Nat.sub p l)

noncomputable def pickK (q : Nat → Bool → Bool) (fuel bits : Nat) (k : Bool) : Bool :=
  Nat.rec (motive := fun _ => Nat → Bool)
    (fun bits => Nat.rec (motive := fun _ => Bool) k (fun _ _ => true) bits)
    (fun _ ih bits => Nat.rec (motive := fun _ => Bool) k
        (fun m _ => q (Nat.sub bits (Nat.land bits m)) (ih (Nat.land bits m))) bits) fuel bits

noncomputable def k2V9 (l1 cand2 W2 : Nat) (k : Bool) : Bool :=
  pickK (fun q2 k' =>
    Nat.rec (motive := fun _ => Bool) k' (fun _ _ => true)
      (Nat.land (Nat.shiftRight (fcommon W2 q2) 160) (Nat.sub q2 l1)))
    160 cand2 k

noncomputable def k3V9 (l1 l2 l3 p W3 : Nat) (k : Bool) : Bool :=
  let U3 := Nat.land (Nat.shiftRight W3 160) MASK482
  let b1 := Nat.land (Nat.shiftRight U3 160) (Nat.sub p l1)
  Nat.rec (motive := fun _ => Bool) k
    (fun m1 _ =>
      let b2 := Nat.land b1 m1
      Nat.rec (motive := fun _ => Bool) k
        (fun m2 _ =>
          pickK (fun q3 k' =>
            let ok1 := Nat.land (Nat.shiftRight (fcommon U3 q3) 160) (Nat.sub q3 l1)
            Nat.rec (motive := fun _ => Bool) k'
              (fun mo _ =>
                let cand2 := Nat.land (Nat.land ok1 mo) (Nat.sub q3 l2)
                Nat.rec (motive := fun _ => Bool) k'
                  (fun _ _ => k2V9 l1 cand2 (Nat.land (Nat.shiftRight (fcommon W3 q3) 160) MASK482) k')
                  cand2)
              ok1)
            160 (Nat.land (Nat.land b2 m2) (Nat.sub p l3)) k)
        b2)
    b1

noncomputable def k4V9 (l1 l2 l3 l4 p F : Nat) (k : Bool) : Bool :=
  pickK (fun q4 k' => k3V9 l1 l2 l3 q4 (Nat.land (Nat.shiftRight (fcommon F q4) 1130) MASK802) k')
    160 (fopts l4 p F) k

noncomputable def levelK (nxt : Nat → Nat → Bool → Bool) (l p F : Nat) (k : Bool) : Bool :=
  pickK (fun q k' => nxt q (fcommon F q) k') 160 (fopts l p F) k

noncomputable def k5V9 (l1 l2 l3 l4 l5 : Nat) := levelK (k4V9 l1 l2 l3 l4) l5
noncomputable def k6V9 (l1 l2 l3 l4 l5 l6 : Nat) := levelK (k5V9 l1 l2 l3 l4 l5) l6
noncomputable def k7V9 (l1 l2 l3 l4 l5 l6 l7 : Nat) := levelK (k6V9 l1 l2 l3 l4 l5 l6) l7

theorem pickK_succ_succ (q : Nat → Bool → Bool) (n m : Nat) (k : Bool) :
    pickK q (n+1) (m+1) k = q ((m+1) - ((m+1) &&& m)) (pickK q n ((m+1) &&& m) k) := rfl

theorem low_bit (b : ℕ) : ∀ i, (b+1).testBit i = true →
    ((b+1) &&& b).testBit i = true ∨ (b+1) - ((b+1) &&& b) = 2^i := by
  induction b using Nat.strongRecOn with
  | _ b ih =>
    intro i hi
    rcases Nat.even_or_odd' b with ⟨h, hb | hb⟩
    · have e : (b+1) &&& b = b := by
        apply Nat.eq_of_testBit_eq; intro j; rw [Nat.testBit_and]
        cases j with
        | zero => simp [Nat.testBit_zero]; omega
        | succ j => rw [Nat.testBit_succ, Nat.testBit_succ, show (b+1)/2 = b/2 by omega]; simp
      rw [e]
      cases i with
      | zero => right; simp
      | succ i => left; rw [Nat.testBit_succ] at hi ⊢; rwa [show (b+1)/2 = b/2 by omega] at hi
    · have e : (b+1) &&& b = 2 * ((h+1) &&& h) := by
        apply Nat.eq_of_testBit_eq; intro j; rw [Nat.testBit_and]
        cases j with
        | zero => simp [Nat.testBit_zero]; omega
        | succ j =>
          rw [Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ,
            show (b+1)/2 = h+1 by omega, show b/2 = h by omega,
            show 2 * ((h+1) &&& h) / 2 = (h+1) &&& h by omega, Nat.testBit_and]
      rw [e]
      cases i with
      | zero => simp [Nat.testBit_zero] at hi; omega
      | succ i =>
        rw [Nat.testBit_succ, show (b+1)/2 = h+1 by omega] at hi
        rcases ih h (by omega) i hi with h1 | h1
        · left; rw [Nat.testBit_succ, show 2 * ((h+1) &&& h) / 2 = (h+1) &&& h by omega]; exact h1
        · right; rw [pow_succ]; omega

theorem clear_lsb_gt (b : ℕ) : ∀ i j, i < j → (b+1).testBit i = true → (b+1).testBit j = true →
    ((b+1) &&& b).testBit j = true := by
  induction b using Nat.strongRecOn with
  | _ b ih =>
    intro i j hij hi hj
    rcases Nat.even_or_odd' b with ⟨h, hb | hb⟩
    · have e : (b+1) &&& b = b := by
        apply Nat.eq_of_testBit_eq; intro k; rw [Nat.testBit_and]
        cases k with
        | zero => simp [Nat.testBit_zero]; omega
        | succ k => rw [Nat.testBit_succ, Nat.testBit_succ, show (b+1)/2 = b/2 by omega]; simp
      rw [e]
      cases j with
      | zero => omega
      | succ j => rw [Nat.testBit_succ] at hj ⊢; rwa [show (b+1)/2 = b/2 by omega] at hj
    · have e : (b+1) &&& b = 2 * ((h+1) &&& h) := by
        apply Nat.eq_of_testBit_eq; intro k; rw [Nat.testBit_and]
        cases k with
        | zero => simp [Nat.testBit_zero]; omega
        | succ k =>
          rw [Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ,
            show (b+1)/2 = h+1 by omega, show b/2 = h by omega,
            show 2 * ((h+1) &&& h) / 2 = (h+1) &&& h by omega, Nat.testBit_and]
      rw [e]
      cases i with
      | zero => simp [Nat.testBit_zero] at hi; omega
      | succ i =>
        cases j with
        | zero => omega
        | succ j =>
          rw [Nat.testBit_succ, show (b+1)/2 = h+1 by omega] at hi hj
          rw [Nat.testBit_succ, show 2 * ((h+1) &&& h) / 2 = (h+1) &&& h by omega]
          exact ih h (by omega) i j (by omega) hi hj

theorem pickK_true {q : Nat → Bool → Bool} (hq : ∀ p, q p true = true) :
    ∀ fuel bits, pickK q fuel bits true = true := by
  intro fuel
  induction fuel with
  | zero => intro bits; cases bits <;> rfl
  | succ n ih =>
    intro bits; cases bits with
    | zero => rfl
    | succ m => rw [pickK_succ_succ, ih]; exact hq _

theorem pickK_complete {q : Nat → Bool → Bool} (hq : ∀ p, q p true = true) {i : ℕ}
    (hi : ∀ k, q (2^i) k = true) :
    ∀ fuel bits k, bits.testBit i = true → pickK q fuel bits k = true := by
  intro fuel
  induction fuel with
  | zero => intro bits k hb; cases bits with | zero => simp at hb | succ m => rfl
  | succ n ih =>
    intro bits k hb
    cases bits with
    | zero => simp at hb
    | succ m =>
      rw [pickK_succ_succ]
      rcases low_bit m i hb with h | h
      · rw [ih _ k h]; exact hq _
      · rw [h]; exact hi _

def FreeSoundAt (c lo hi : ℕ) (P : Finset ℕ) (F : ℕ) : Prop :=
  ∀ n, c - lo ≤ n → n ≤ c + hi → F.testBit n = false →
    ∃ S ⊆ P, ∃ T ⊆ P, n + T.sum id = c + S.sum id

theorem FZ_bit (c n : ℕ) (hn : n ≤ 2*c) (hb : (FZ c).testBit n = false) : n = c := by
  have hx : 0 < 2^c := Nat.two_pow_pos c
  have e1 : (2:ℕ)^(2*c+1) = 2^(c+1) * 2^c := by rw [← pow_add]; congr 1; omega
  have e2 : (2:ℕ)^(c+1) = 2 * 2^c := by rw [pow_succ, mul_comm]
  have e : FZ c = 2^(c+1) * (2^c-1) + (2^c-1) := by
    change 2^(2*c+1) - 1 - 2^c = _
    rw [e1, Nat.mul_sub, mul_one]
    have h3 : 2^(c+1) ≤ 2^(c+1) * 2^c := Nat.le_mul_of_pos_right _ hx
    generalize 2^(c+1) * 2^c = y at *
    generalize (2:ℕ)^(c+1) = z at *
    generalize (2:ℕ)^c = x at *
    omega
  have hlt : 2^c-1 < 2^(c+1) := by
    generalize (2:ℕ)^(c+1) = z at *; generalize (2:ℕ)^c = x at *; omega
  rw [e, Nat.testBit_two_pow_mul_add _ hlt] at hb
  split_ifs at hb with h <;> simp only [Nat.testBit_two_pow_sub_one, decide_eq_false_iff_not] at hb <;> omega

theorem free_empty : FreeSoundAt 1450 1450 1450 ∅ F0 := by
  intro n _ hn hb
  have h := FZ_bit 1450 n (by omega) hb
  refine ⟨∅, Subset.rfl, ∅, Subset.rfl, ?_⟩
  simp only [sum_empty, Nat.add_zero]; omega

theorem fcommon_bit (F a n : ℕ) : (fcommon F (2^a)).testBit n =
    (F.testBit n && (decide (a ≤ n) && F.testBit (n-a)) && F.testBit (a+n)) := by
  have e : fcommon F (2^a) = F &&& (F <<< a) &&& (F >>> a) := by
    rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]; rfl
  rw [e]
  simp only [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftRight, ge_iff_le]

theorem free_insert_at {c lo hi a : ℕ} {P : Finset ℕ} {F : ℕ}
    (h : FreeSoundAt c lo hi P F) (ha : a ∉ P) (hlo : a ≤ lo) (hhi : a ≤ hi) (hc : lo ≤ c) :
    FreeSoundAt c (lo - a) (hi - a) (insert a P) (fcommon F (2^a)) := by
  intro n h1 h2 hb
  rw [fcommon_bit] at hb
  have hle : a ≤ n := by omega
  simp only [hle, decide_true, Bool.true_and, Bool.and_eq_false_iff] at hb
  rcases hb with (hb | hb) | hb
  · obtain ⟨S, hS, T, hT, he⟩ := h n (by omega) (by omega) hb
    exact ⟨S, hS.trans (subset_insert _ _), T, hT.trans (subset_insert _ _), he⟩
  · obtain ⟨S, hS, T, hT, he⟩ := h (n - a) (by omega) (by omega) hb
    refine ⟨insert a S, insert_subset_insert _ hS, T, hT.trans (subset_insert _ _), ?_⟩
    have hs' : (insert a S).sum id = a + S.sum id := sum_insert (fun hx => ha (hS hx))
    rw [hs']; omega
  · obtain ⟨S, hS, T, hT, he⟩ := h (a + n) (by omega) (by omega) hb
    refine ⟨S, hS.trans (subset_insert _ _), insert a T, insert_subset_insert _ hT, ?_⟩
    have hs' : (insert a T).sum id = a + T.sum id := sum_insert (fun hx => ha (hT hx))
    rw [hs']; omega

theorem free_crop {c lo hi c' lo' hi' shift w mask : ℕ} {P : Finset ℕ} {F : ℕ}
    (h : FreeSoundAt c lo hi P F) (hsh : c' + shift = c) (hlo' : lo' ≤ lo) (hhi' : hi' ≤ hi)
    (hlo_c : lo' ≤ c') (hw : c' + hi' < w) (hm : mask = maskPow w) :
    FreeSoundAt c' lo' hi' P (Nat.land (Nat.shiftRight F shift) mask) := by
  subst hm
  intro n h1 h2 hb
  have hmask : (2^w - 1).testBit n = true := by
    rw [Nat.testBit_two_pow_sub_one]; simp; omega
  have hbit : (Nat.land (Nat.shiftRight F shift) (maskPow w)).testBit n =
      F.testBit (shift + n) := by
    change ((F >>> shift) &&& (2^w - 1)).testBit n = _
    rw [Nat.testBit_and, Nat.testBit_shiftRight, hmask, Bool.and_true]
  rw [hbit] at hb
  obtain ⟨S, hS, T, hT, he⟩ := h (shift + n) (by omega) (by omega) hb
  exact ⟨S, hS, T, hT, by omega⟩

theorem opts_bit_at {c lo hi F x : ℕ} (h1 : lo ≤ x) (h2 : x < hi)
    (hf : F.testBit (c + x) = true) :
    (Nat.land (Nat.shiftRight F c) (Nat.sub (Nat.pow 2 hi) (Nat.pow 2 lo))).testBit x = true := by
  change ((F >>> c) &&& (2^hi - 2^lo)).testBit x = true
  have e2 : 2^hi - 2^lo = 2^lo * (2^(hi - lo) - 1) := by
    rw [Nat.mul_sub, mul_one, ← pow_add]; congr 2; omega
  rw [e2, Nat.testBit_and, Nat.testBit_shiftRight, hf, Nat.testBit_two_pow_mul]
  simp only [Nat.testBit_two_pow_sub_one, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq]
  omega

theorem free_allowed_at {A P : Finset ℕ} {N c lo hi F x : ℕ}
    (h : Erdos1.IsSumDistinctSet A N) (hP : P ⊆ A) (hF : FreeSoundAt c lo hi P F)
    (hxP : x ∉ P) (hxA : x ∈ A) (hxhi : x ≤ hi) :
    F.testBit (c + x) = true := by
  by_contra hb
  obtain ⟨S, hS, T, hT, he⟩ := hF (c + x) (by omega) (by omega) (by simpa using hb)
  have hT' : insert x T ⊆ A := insert_subset_iff.mpr ⟨hxA, hT.trans hP⟩
  have hSum : S.sum id = (insert x T).sum id := by
    have hs' : (insert x T).sum id = x + T.sum id := sum_insert (fun hx => hxP (hT hx))
    rw [hs']; omega
  have eqST := congrArg Subtype.val (@h.2 ⟨S, mem_powerset.mpr (hS.trans hP)⟩
    ⟨insert x T, mem_powerset.mpr hT'⟩ hSum)
  change S = insert x T at eqST
  exact hxP (hS (eqST.symm ▸ mem_insert_self x T))

def Ctx (A : Finset ℕ) (N M : ℕ) (bd : ℕ → ℕ) : Prop :=
  Erdos1.IsSumDistinctSet A N ∧ A.card = 9 ∧ N ≤ 160 ∧ M < N ∧
    ∀ (B : Finset ℕ), B ⊆ (A.erase N).erase M → ∀ hne : B.Nonempty, B.card ≤ 7 → bd B.card ≤ B.max' hne

def St (A : Finset ℕ) (N M j hi F : ℕ) : Prop :=
  ∃ B P : Finset ℕ, B.card = j ∧ P.card = 9 - j ∧ B ⊆ (A.erase N).erase M ∧ P ⊆ A ∧ Disjoint B P ∧
    FreeSoundAt 1450 (1450 - (9 - j) * 160) (1450 - (9 - j) * 160) P F ∧
    hi ≤ 160 ∧ ∀ x ∈ B, x < hi

theorem st_step {A : Finset ℕ} {N M : ℕ} {bd : ℕ → ℕ} (c : Ctx A N M bd) {j hi F : ℕ}
    (hj : j + 1 ≤ 7) (h : St A N M (j + 1) hi F) :
    ∃ a, bd (j + 1) ≤ a ∧ a < hi ∧ F.testBit (1450 + a) = true ∧
      St A N M j a (fcommon F (Nat.pow 2 a)) := by
  obtain ⟨B, P, hcard, hPcard, hBA, hPA, hdis, hF, hhi160, hlt⟩ := h
  have hne : B.Nonempty := card_pos.mp (by omega)
  let a := B.max' hne
  have haB : a ∈ B := max'_mem B hne
  have haP : a ∉ P := disjoint_left.mp hdis haB
  have haA : a ∈ A := mem_of_mem_erase (mem_of_mem_erase (hBA haB))
  have halt : a < hi := hlt a haB
  have habd : bd (j + 1) ≤ a := by
    have := c.2.2.2.2 B hBA hne (by omega); rwa [hcard] at this
  have hbit : F.testBit (1450 + a) = true :=
    free_allowed_at c.1 hPA hF haP haA (by omega)
  have hF' : FreeSoundAt 1450 (1450 - (9 - j) * 160) (1450 - (9 - j) * 160) (insert a P) (fcommon F (2^a)) := by
    have h0 := free_insert_at hF haP (by omega) (by omega) (by omega)
    intro n h1 h2 hb
    exact h0 n (by omega) (by omega) hb
  refine ⟨a, habd, halt, hbit, B.erase a, insert a P, ?_, ?_, (erase_subset _ _).trans hBA,
    insert_subset_iff.mpr ⟨haA, hPA⟩, ?_, hF', by omega, ?_⟩
  · rw [card_erase_of_mem haB, hcard]; rfl
  · rw [card_insert_of_notMem haP, hPcard]; omega
  · refine disjoint_left.mpr fun x hx hp => (mem_insert.mp hp).elim (mem_erase.mp hx).1
      (disjoint_left.mp hdis (mem_of_mem_erase hx))
  · intro x hx; exact lt_of_le_of_ne (le_max' B x (mem_of_mem_erase hx)) (mem_erase.mp hx).1

theorem k2V9_mono (l1 cand2 W2 : ℕ) : k2V9 l1 cand2 W2 true = true := by
  unfold k2V9
  exact pickK_true (fun q => by cases Nat.land (Nat.shiftRight (fcommon W2 q) 160) (Nat.sub q l1) <;> rfl) _ _

theorem k2V9_complete {A B P : Finset ℕ} {N M : ℕ} {bd : ℕ → ℕ} (c : Ctx A N M bd)
    {hi W2 cand2 : ℕ} (hhi : hi ≤ 160) (hcard : B.card = 2)
    (hBA : B ⊆ (A.erase N).erase M) (hPA : P ⊆ A) (hdis : Disjoint B P)
    (hF : FreeSoundAt 160 160 320 P W2) (hlt : ∀ x ∈ B, x < hi)
    (hne : B.Nonempty) (hcand : cand2.testBit (B.max' hne) = true) (k : Bool) :
    k2V9 (Nat.pow 2 (bd 1)) cand2 W2 k = true := by
  let a2 := B.max' hne
  have ha2B : a2 ∈ B := max'_mem B hne
  have ha2P : a2 ∉ P := disjoint_left.mp hdis ha2B
  have ha2A : a2 ∈ A := mem_of_mem_erase (mem_of_mem_erase (hBA ha2B))
  have ha2lt : a2 < hi := hlt a2 ha2B
  let B1 := B.erase a2
  have hB1card : B1.card = 1 := by rw [card_erase_of_mem ha2B, hcard]
  have hB1ne : B1.Nonempty := card_pos.mp (by omega)
  let a1 := B1.max' hB1ne
  have ha1B1 : a1 ∈ B1 := max'_mem B1 hB1ne
  have ha1B : a1 ∈ B := mem_of_mem_erase ha1B1
  have ha1lt : a1 < a2 := lt_of_le_of_ne (le_max' B a1 ha1B) (mem_erase.mp ha1B1).1
  have ha1bd : bd 1 ≤ a1 := by
    have := c.2.2.2.2 B1 ((erase_subset _ _).trans hBA) hB1ne (by omega); rwa [hB1card] at this
  have ha1P' : a1 ∉ insert a2 P := by
    intro hm; rcases mem_insert.mp hm with h | hp
    · omega
    · exact disjoint_left.mp hdis ha1B hp
  have ha1A : a1 ∈ A := mem_of_mem_erase (mem_of_mem_erase (hBA ha1B))
  have hF' : FreeSoundAt 160 (160 - a2) (320 - a2) (insert a2 P) (fcommon W2 (2^a2)) :=
    free_insert_at hF ha2P (by omega) (by omega) (by omega)
  have hbit : (fcommon W2 (2^a2)).testBit (160 + a1) = true :=
    free_allowed_at c.1 (insert_subset_iff.mpr ⟨ha2A, hPA⟩) hF' ha1P' ha1A (by omega)
  have hopts : (Nat.land (Nat.shiftRight (fcommon W2 (Nat.pow 2 a2)) 160) (Nat.sub (Nat.pow 2 a2) (Nat.pow 2 (bd 1)))).testBit a1 = true :=
    opts_bit_at ha1bd ha1lt hbit
  unfold k2V9
  refine pickK_complete (fun q => by cases Nat.land (Nat.shiftRight (fcommon W2 q) 160) (Nat.sub q (Nat.pow 2 (bd 1))) <;> rfl) ?_ _ _ _ hcand
  intro k'
  cases he : Nat.land (Nat.shiftRight (fcommon W2 (Nat.pow 2 a2)) 160) (Nat.sub (Nat.pow 2 a2) (Nat.pow 2 (bd 1))) with
  | zero => rw [he] at hopts; simp at hopts
  | succ m => rfl

theorem k3V9_mono (l1 l2 l3 p W3 : ℕ) : k3V9 l1 l2 l3 p W3 true = true := by
  unfold k3V9
  let U3 := Nat.land (Nat.shiftRight W3 160) MASK482
  let b1 := Nat.land (Nat.shiftRight U3 160) (Nat.sub p l1)
  change Nat.rec (motive := fun _ => Bool) true (fun m1 _ =>
    Nat.rec (motive := fun _ => Bool) true (fun m2 _ =>
      pickK (fun q3 k' =>
        let ok1 := Nat.land (Nat.shiftRight (fcommon U3 q3) 160) (Nat.sub q3 l1)
        Nat.rec (motive := fun _ => Bool) k' (fun mo _ =>
          Nat.rec (motive := fun _ => Bool) k'
            (fun _ _ => k2V9 l1 (Nat.land (Nat.land ok1 mo) (Nat.sub q3 l2)) (Nat.land (Nat.shiftRight (fcommon W3 q3) 160) MASK482) k')
            (Nat.land (Nat.land ok1 mo) (Nat.sub q3 l2))) ok1)
        160 (Nat.land (Nat.land (Nat.land b1 m1) m2) (Nat.sub p l3)) true)
      (Nat.land b1 m1)) b1 = true
  cases hb1 : b1 with
  | zero => rfl
  | succ m1 =>
    dsimp only
    cases hb2 : Nat.land (m1 + 1) m1 with
    | zero => rfl
    | succ m2 =>
      dsimp only
      refine pickK_true (fun q3 => ?_) _ _
      cases hok1 : Nat.land (Nat.shiftRight (fcommon U3 q3) 160) (Nat.sub q3 l1) with
      | zero => rfl
      | succ mo =>
        dsimp only
        cases hcand2 : Nat.land (Nat.land (mo + 1) mo) (Nat.sub q3 l2) with
        | zero => rfl
        | succ mc => exact k2V9_mono _ _ _

theorem k3V9_complete {A B P : Finset ℕ} {N M : ℕ} {bd : ℕ → ℕ} (c : Ctx A N M bd)
    {hi W3 : ℕ} (hhi : hi ≤ 160) (hcard : B.card = 3)
    (hBA : B ⊆ (A.erase N).erase M) (hPA : P ⊆ A) (hdis : Disjoint B P)
    (hF : FreeSoundAt 320 320 480 P W3) (hlt : ∀ x ∈ B, x < hi) (k : Bool) :
    k3V9 (Nat.pow 2 (bd 1)) (Nat.pow 2 (bd 2)) (Nat.pow 2 (bd 3)) (Nat.pow 2 hi) W3 k = true := by
  have hne : B.Nonempty := card_pos.mp (by omega)
  let a3 := B.max' hne
  have ha3B : a3 ∈ B := max'_mem B hne
  have ha3P : a3 ∉ P := disjoint_left.mp hdis ha3B
  have ha3A : a3 ∈ A := mem_of_mem_erase (mem_of_mem_erase (hBA ha3B))
  have ha3lt : a3 < hi := hlt a3 ha3B
  have ha3bd : bd 3 ≤ a3 := by
    have := c.2.2.2.2 B hBA hne (by omega); rwa [hcard] at this
  let B2 := B.erase a3
  have hB2card : B2.card = 2 := by rw [card_erase_of_mem ha3B, hcard]
  have hB2ne : B2.Nonempty := card_pos.mp (by omega)
  let a2 := B2.max' hB2ne
  have ha2B2 : a2 ∈ B2 := max'_mem B2 hB2ne
  have ha2B : a2 ∈ B := mem_of_mem_erase ha2B2
  have ha2lt : a2 < a3 := lt_of_le_of_ne (le_max' B a2 ha2B) (mem_erase.mp ha2B2).1
  have ha2bd : bd 2 ≤ a2 := by
    have := c.2.2.2.2 B2 ((erase_subset _ _).trans hBA) hB2ne (by omega); rwa [hB2card] at this
  let B1 := B2.erase a2
  have hB1card : B1.card = 1 := by rw [card_erase_of_mem ha2B2, hB2card]
  have hB1ne : B1.Nonempty := card_pos.mp (by omega)
  let a1 := B1.max' hB1ne
  have ha1B1 : a1 ∈ B1 := max'_mem B1 hB1ne
  have ha1B2 : a1 ∈ B2 := mem_of_mem_erase ha1B1
  have ha1B : a1 ∈ B := mem_of_mem_erase ha1B2
  have ha1lt : a1 < a2 := lt_of_le_of_ne (le_max' B2 a1 ha1B2) (mem_erase.mp ha1B1).1
  have ha1bd : bd 1 ≤ a1 := by
    have := c.2.2.2.2 B1 ((erase_subset _ _).trans ((erase_subset _ _).trans hBA)) hB1ne (by omega)
    rwa [hB1card] at this
  let U3 := Nat.land (Nat.shiftRight W3 160) MASK482
  have hU3 : FreeSoundAt 160 160 320 P U3 :=
    free_crop hF (by omega) (by omega) (by omega) (by omega) (by omega) MASK482_eq
  have hb1_a1 : (Nat.land (Nat.shiftRight U3 160) (Nat.sub (2^hi) (2^(bd 1)))).testBit a1 = true :=
    opts_bit_at ha1bd (by omega) (free_allowed_at c.1 hPA hU3 (disjoint_left.mp hdis ha1B) (mem_of_mem_erase (mem_of_mem_erase (hBA ha1B))) (by omega))
  have hb1_a2 : (Nat.land (Nat.shiftRight U3 160) (Nat.sub (2^hi) (2^(bd 1)))).testBit a2 = true :=
    opts_bit_at (by omega) (by omega) (free_allowed_at c.1 hPA hU3 (disjoint_left.mp hdis ha2B) (mem_of_mem_erase (mem_of_mem_erase (hBA ha2B))) (by omega))
  have hb1_a3 : (Nat.land (Nat.shiftRight U3 160) (Nat.sub (2^hi) (2^(bd 1)))).testBit a3 = true :=
    opts_bit_at (by omega) ha3lt (free_allowed_at c.1 hPA hU3 ha3P ha3A (by omega))
  unfold k3V9; dsimp only
  change Nat.rec (motive := fun _ => Bool) k _ (Nat.land (Nat.shiftRight U3 160) (Nat.sub (2^hi) (2^(bd 1)))) = true
  cases hb1eq : Nat.land (Nat.shiftRight U3 160) (Nat.sub (2^hi) (2^(bd 1))) with
  | zero => rw [hb1eq] at hb1_a1; simp at hb1_a1
  | succ m1 =>
    dsimp only
    rw [hb1eq] at hb1_a1 hb1_a2 hb1_a3
    have hb2_a2 : (Nat.land (m1 + 1) m1).testBit a2 = true := clear_lsb_gt m1 a1 a2 ha1lt hb1_a1 hb1_a2
    have hb2_a3 : (Nat.land (m1 + 1) m1).testBit a3 = true := clear_lsb_gt m1 a1 a3 (by omega) hb1_a1 hb1_a3
    cases hb2eq : Nat.land (m1 + 1) m1 with
    | zero => rw [hb2eq] at hb2_a2; simp at hb2_a2
    | succ m2 =>
      dsimp only
      rw [hb2eq] at hb2_a2 hb2_a3
      have hb3_a3 : ((m2 + 1) &&& m2).testBit a3 = true := clear_lsb_gt m2 a2 a3 ha2lt hb2_a2 hb2_a3
      have hmask3 : (2^hi - 2^(bd 3)).testBit a3 = true := by
        have e2 : 2^hi - 2^(bd 3) = 2^(bd 3) * (2^(hi - bd 3) - 1) := by
          rw [Nat.mul_sub, mul_one, ← pow_add]; congr 2; omega
        rw [e2, Nat.testBit_two_pow_mul, Nat.testBit_two_pow_sub_one]; simp; omega
      have hcand3 : (Nat.land (Nat.land (m2 + 1) m2) (Nat.sub (2^hi) (2^(bd 3)))).testBit a3 = true := by
        change (((m2 + 1) &&& m2) &&& (2^hi - 2^(bd 3))).testBit a3 = true
        rw [Nat.testBit_and, hb3_a3, hmask3]; rfl
      refine pickK_complete (fun q3 => ?_) ?_ _ _ _ hcand3
      · cases hok1 : Nat.land (Nat.shiftRight (fcommon U3 q3) 160) (Nat.sub q3 (Nat.pow 2 (bd 1))) with
        | zero => rfl
        | succ mo =>
          dsimp only
          cases hcand2 : Nat.land (Nat.land (mo + 1) mo) (Nat.sub q3 (Nat.pow 2 (bd 2))) with
          | zero => rfl
          | succ _ => exact k2V9_mono _ _ _
      · intro k'
        have hU3' : FreeSoundAt 160 (160 - a3) (320 - a3) (insert a3 P) (fcommon U3 (2^a3)) :=
          free_insert_at hU3 ha3P (by omega) (by omega) (by omega)
        have hPA' : insert a3 P ⊆ A := insert_subset_iff.mpr ⟨ha3A, hPA⟩
        have hok1_a1 : (Nat.land (Nat.shiftRight (fcommon U3 (2^a3)) 160) (Nat.sub (2^a3) (2^(bd 1)))).testBit a1 = true :=
          opts_bit_at ha1bd (by omega) (free_allowed_at c.1 hPA' hU3' (by intro hm; rcases mem_insert.mp hm with h | hp; omega; exact disjoint_left.mp hdis ha1B hp) (mem_of_mem_erase (mem_of_mem_erase (hBA ha1B))) (by omega))
        have hok1_a2 : (Nat.land (Nat.shiftRight (fcommon U3 (2^a3)) 160) (Nat.sub (2^a3) (2^(bd 1)))).testBit a2 = true :=
          opts_bit_at (by omega) ha2lt (free_allowed_at c.1 hPA' hU3' (by intro hm; rcases mem_insert.mp hm with h | hp; omega; exact disjoint_left.mp hdis ha2B hp) (mem_of_mem_erase (mem_of_mem_erase (hBA ha2B))) (by omega))
        cases hok1eq : Nat.land (Nat.shiftRight (fcommon U3 (2^a3)) 160) (Nat.sub (2^a3) (2^(bd 1))) with
        | zero => rw [hok1eq] at hok1_a1; simp at hok1_a1
        | succ mo =>
          dsimp only
          rw [hok1eq] at hok1_a1 hok1_a2
          have hok2_a2 : ((mo + 1) &&& mo).testBit a2 = true := clear_lsb_gt mo a1 a2 ha1lt hok1_a1 hok1_a2
          have hmask2 : (2^a3 - 2^(bd 2)).testBit a2 = true := by
            have e2 : 2^a3 - 2^(bd 2) = 2^(bd 2) * (2^(a3 - bd 2) - 1) := by
              rw [Nat.mul_sub, mul_one, ← pow_add]; congr 2; omega
            rw [e2, Nat.testBit_two_pow_mul, Nat.testBit_two_pow_sub_one]; simp; omega
          have hcand2_a2 : (Nat.land (Nat.land (mo + 1) mo) (Nat.sub (2^a3) (2^(bd 2)))).testBit a2 = true := by
            change (((mo + 1) &&& mo) &&& (2^a3 - 2^(bd 2))).testBit a2 = true
            rw [Nat.testBit_and, hok2_a2, hmask2]; rfl
          cases hcand2eq : Nat.land (Nat.land (mo + 1) mo) (Nat.sub (2^a3) (2^(bd 2))) with
          | zero => rw [hcand2eq] at hcand2_a2; simp at hcand2_a2
          | succ mc =>
            dsimp only
            rw [← hcand2eq]
            have hW3' : FreeSoundAt 320 (320 - a3) (480 - a3) (insert a3 P) (fcommon W3 (2^a3)) :=
              free_insert_at hF ha3P (by omega) (by omega) (by omega)
            have hW2 : FreeSoundAt 160 160 320 (insert a3 P) (Nat.land (Nat.shiftRight (fcommon W3 (2^a3)) 160) MASK482) :=
              free_crop hW3' (by omega) (by omega) (by omega) (by omega) (by omega) MASK482_eq
            refine k2V9_complete c (hi := a3) (by omega) hB2card ((erase_subset _ _).trans hBA) hPA' ?_ hW2 ?_ hB2ne hcand2_a2 k'
            · refine disjoint_left.mpr fun x hx hp => (mem_insert.mp hp).elim (mem_erase.mp hx).1
                (disjoint_left.mp hdis (mem_of_mem_erase hx))
            · intro x hx; exact lt_of_le_of_ne (le_max' B x (mem_of_mem_erase hx)) (mem_erase.mp hx).1

def Complete (A : Finset ℕ) (N M j : ℕ) (nxt : Nat → Nat → Bool → Bool) : Prop :=
  ∀ hi F, St A N M j hi F → ∀ k, nxt (Nat.pow 2 hi) F k = true

def Mono (nxt : Nat → Nat → Bool → Bool) : Prop := ∀ p F, nxt p F true = true

theorem k4V9_mono (l1 l2 l3 l4 : ℕ) : Mono (k4V9 l1 l2 l3 l4) :=
  fun _ _ => pickK_true (fun _ => k3V9_mono _ _ _ _ _) _ _

theorem k4V9_complete {A : Finset ℕ} {N M : ℕ} {bd : ℕ → ℕ} (c : Ctx A N M bd) :
    Complete A N M 4 (k4V9 (Nat.pow 2 (bd 1)) (Nat.pow 2 (bd 2)) (Nat.pow 2 (bd 3)) (Nat.pow 2 (bd 4))) := by
  intro hi F h k
  obtain ⟨a, h1, h2, hf, B, P, hBcard, _, hBA, hPA, hdis, hF, ha160, hlt⟩ := st_step c (by decide) h
  unfold k4V9
  refine pickK_complete (fun _ => k3V9_mono _ _ _ _ _) ?_ _ _ _ (opts_bit_at h1 h2 hf)
  intro k'
  have hW3 : FreeSoundAt 320 320 480 P (Nat.land (Nat.shiftRight (fcommon F (2^a)) 1130) MASK802) :=
    free_crop hF (by omega) (by omega) (by omega) (by omega) (by omega) MASK802_eq
  exact k3V9_complete c ha160 hBcard hBA hPA hdis hW3 hlt k'

theorem level_mono {nxt : Nat → Nat → Bool → Bool} (hm : Mono nxt) (l : ℕ) :
    Mono (levelK nxt l) := fun _ F => pickK_true (fun q => hm q (fcommon F q)) _ _

theorem range_true {A : Finset ℕ} {N M j : ℕ} {nxt : Nat → Nat → Bool → Bool}
    (hc : Complete A N M j nxt) (hm : Mono nxt) {lo hi a F : ℕ} (h1 : lo ≤ a) (h2 : a < hi)
    (hf : F.testBit (1450 + a) = true) (hst : St A N M j a (fcommon F (Nat.pow 2 a))) (k : Bool) :
    levelK nxt (Nat.pow 2 lo) (Nat.pow 2 hi) F k = true :=
  pickK_complete (q := fun q k' => nxt q (fcommon F q) k') (fun q => hm q (fcommon F q))
    (fun k' => hc a _ hst k') _ _ _ (opts_bit_at h1 h2 hf)

theorem level_complete {A : Finset ℕ} {N M : ℕ} {bd : ℕ → ℕ} (c : Ctx A N M bd) {j : ℕ}
    (hj : j + 1 ≤ 7) {nxt : Nat → Nat → Bool → Bool} (hc : Complete A N M j nxt) (hm : Mono nxt) :
    Complete A N M (j + 1) (levelK nxt (Nat.pow 2 (bd (j + 1)))) := by
  intro hi F h k
  obtain ⟨a, h1, h2, hf, hst⟩ := st_step c hj h
  exact range_true hc hm h1 h2 hf hst k

theorem k5V9_mono (l1 l2 l3 l4 l5 : ℕ) : Mono (k5V9 l1 l2 l3 l4 l5) := level_mono (k4V9_mono _ _ _ _) l5
theorem k6V9_mono (l1 l2 l3 l4 l5 l6 : ℕ) : Mono (k6V9 l1 l2 l3 l4 l5 l6) := level_mono (k5V9_mono _ _ _ _ _) l6
theorem k7V9_mono (l1 l2 l3 l4 l5 l6 l7 : ℕ) : Mono (k7V9 l1 l2 l3 l4 l5 l6 l7) := level_mono (k6V9_mono _ _ _ _ _ _) l7

theorem k5V9_complete {A : Finset ℕ} {N M : ℕ} {bd : ℕ → ℕ} (c : Ctx A N M bd) :
    Complete A N M 5 (k5V9 (Nat.pow 2 (bd 1)) (Nat.pow 2 (bd 2)) (Nat.pow 2 (bd 3)) (Nat.pow 2 (bd 4)) (Nat.pow 2 (bd 5))) :=
  level_complete c (by decide) (k4V9_complete c) (k4V9_mono _ _ _ _)

theorem k6V9_complete {A : Finset ℕ} {N M : ℕ} {bd : ℕ → ℕ} (c : Ctx A N M bd) :
    Complete A N M 6 (k6V9 (Nat.pow 2 (bd 1)) (Nat.pow 2 (bd 2)) (Nat.pow 2 (bd 3)) (Nat.pow 2 (bd 4)) (Nat.pow 2 (bd 5)) (Nat.pow 2 (bd 6))) :=
  level_complete c (by decide) (k5V9_complete c) (k5V9_mono _ _ _ _ _)

theorem k7V9_complete {A : Finset ℕ} {N M : ℕ} {bd : ℕ → ℕ} (c : Ctx A N M bd) :
    Complete A N M 7 (k7V9 (Nat.pow 2 (bd 1)) (Nat.pow 2 (bd 2)) (Nat.pow 2 (bd 3)) (Nat.pow 2 (bd 4)) (Nat.pow 2 (bd 5)) (Nat.pow 2 (bd 6)) (Nat.pow 2 (bd 7))) :=
  level_complete c (by decide) (k6V9_complete c) (k6V9_mono _ _ _ _ _ _)

theorem st_start_NM {A : Finset ℕ} {N M : ℕ} {bd : ℕ → ℕ} (c : Ctx A N M bd)
    (hNA : N ∈ A) (hMA : M ∈ A.erase N) (hMle : ∀ x ∈ A.erase N, x ≤ M) :
    St A N M 7 M (fcommon (fcommon F0 (Nat.pow 2 N)) (Nat.pow 2 M)) := by
  have hN160 : N ≤ 160 := c.2.2.1
  have hMNlt : M < N := c.2.2.2.1
  let B := (A.erase N).erase M
  let P : Finset ℕ := insert M {N}
  have hMN : M ≠ N := (mem_erase.mp hMA).1
  have hMnot : M ∉ ({N} : Finset ℕ) := by simp [hMN]
  have hF1 : FreeSoundAt 1450 (1450 - N) (1450 - N) {N} (fcommon F0 (2^N)) := by
    simpa using free_insert_at free_empty (notMem_empty N) (by omega) (by omega) (by omega)
  have hF2 : FreeSoundAt 1450 (1450 - 2 * 160) (1450 - 2 * 160) P (fcommon (fcommon F0 (2^N)) (2^M)) := by
    have h0 := free_insert_at hF1 hMnot (by omega) (by omega) (by omega)
    intro n h1 h2 hb
    exact h0 n (by omega) (by omega) hb
  refine ⟨B, P, ?_, ?_, Subset.rfl, ?_, ?_, hF2, by omega, ?_⟩
  · rw [card_erase_of_mem hMA, card_erase_of_mem hNA, c.2.1]
  · rw [card_insert_of_notMem hMnot, card_singleton]
  · exact insert_subset_iff.mpr ⟨mem_of_mem_erase hMA, singleton_subset_iff.mpr hNA⟩
  · refine disjoint_left.mpr fun x hx hp => ?_
    rcases mem_insert.mp hp with rfl | hN
    · exact (mem_erase.mp hx).1 rfl
    · rw [mem_singleton] at hN; subst hN; exact (mem_erase.mp (mem_of_mem_erase hx)).1 rfl
  · intro x hx
    exact lt_of_le_of_ne (hMle x (mem_of_mem_erase hx)) (mem_erase.mp hx).1

/-- Build Ctx A N M bd from verified exact8 table and per-r cuts for fixed (N, M)! -/
theorem mk_ctx {A : Finset ℕ} {N M : ℕ} {st : ℕ → ℕ → ℕ × ℕ × ℕ × ℕ} {cut bd : ℕ → ℕ}
    (h : Erdos1.IsSumDistinctSet A N) (hc : A.card = 9) (hN160 : N ≤ 160)
    (hNA : N ∈ A) (hMA : M ∈ A.erase N) (hMle : ∀ x ∈ A.erase N, x ≤ M) (hMN : M < N)
    (hcut : ∀ r, 1 ≤ r → r ≤ 7 → cut r ≤ 512)
    (hex8 : ∀ r, 1 ≤ r → r ≤ 7 → ∀ m b, lookup (st r (8 - r)) m b ≤ envExact8 r m b)
    (hbd : ∀ r, 1 ≤ r → r ≤ 7 → bd r ≤ bellGap (N - M) (cut r) M (lookup (st r (8 - r)))) :
    Ctx A N M bd := by
  refine ⟨h, hc, hN160, hMN, ?_⟩
  intro B hB hne hB7
  have hr1 : 1 ≤ B.card := card_pos.mpr hne
  have h1 := hbd B.card hr1 hB7
  have h2 := bellGap_mono (N - M) (cut B.card) M (hex8 B.card hr1 hB7)
  have h3 := gap_bound_on_subset h hc hNA hMA hMle (by omega) hB hne rfl (hcut B.card hr1 hB7)
  exact h1.trans (h2.trans h3)

/-- Turn a search refutation for fixed N, M into a collision theorem for A! -/
theorem slice_refute {A : Finset ℕ} {N M : ℕ} {st : ℕ → ℕ → ℕ × ℕ × ℕ × ℕ} {cut bd : ℕ → ℕ}
    (hA : A ⊆ Icc 1 N) (hNA : N ∈ A) (hMA : M ∈ A.erase N) (hMle : ∀ x ∈ A.erase N, x ≤ M)
    (hc : A.card = 9) (hN160 : N ≤ 160) (hMN : M < N)
    (hcut : ∀ r, 1 ≤ r → r ≤ 7 → cut r ≤ 512)
    (hex8 : ∀ r, 1 ≤ r → r ≤ 7 → ∀ m b, lookup (st r (8 - r)) m b ≤ envExact8 r m b)
    (hbd : ∀ r, 1 ≤ r → r ≤ 7 → bd r ≤ bellGap (N - M) (cut r) M (lookup (st r (8 - r))))
    (hrej : Ctx A N M bd → ¬ St A N M 7 M (fcommon (fcommon F0 (Nat.pow 2 N)) (Nat.pow 2 M))) :
    ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id := by
  by_contra hno
  have hsd : Erdos1.IsSumDistinctSet A N := by
    refine ⟨hA, ?_⟩
    rintro ⟨S, hS⟩ ⟨T, hT⟩ heq
    apply Subtype.ext
    by_contra hne
    exact hno ⟨S, mem_powerset.mp hS, T, mem_powerset.mp hT, hne, heq⟩
  have c := mk_ctx hsd hc hN160 hNA hMA hMle hMN hcut hex8 hbd
  exact hrej c (st_start_NM c hNA hMA hMle)

/-- General R-lemma for disposing of a range [lo, hi) at level j (j = 4, 5, 6)! -/
theorem R_range {A : Finset ℕ} {N M j : ℕ} {nxt : Nat → Nat → Bool → Bool}
    (hc : Complete A N M j nxt) (hm : Mono nxt) {lo hi a F : ℕ}
    (hch : levelK nxt (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false)
    (h1 : lo ≤ a) (h2 : a < hi) (hf : F.testBit (1450 + a) = true)
    (hst : St A N M j a (fcommon F (Nat.pow 2 a))) : False :=
  Bool.false_ne_true (hch.symm.trans (range_true hc hm h1 h2 hf hst false))

/-- General R-lemma for disposing of a range [lo, hi) at level 3 (inside k4V9)! -/
theorem R3_range {A : Finset ℕ} {N M : ℕ} {bd : ℕ → ℕ} (c : Ctx A N M bd) {lo hi a F : ℕ}
    (hch : k4V9 (Nat.pow 2 (bd 1)) (Nat.pow 2 (bd 2)) (Nat.pow 2 (bd 3)) (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false)
    (h1 : lo ≤ a) (h2 : a < hi) (hf : F.testBit (1450 + a) = true)
    (hst : St A N M 3 a (fcommon F (Nat.pow 2 a))) : False := by
  obtain ⟨B, P, hBcard, _, hBA, hPA, hdis, hF, ha160, hlt⟩ := hst
  have ht : k4V9 (Nat.pow 2 (bd 1)) (Nat.pow 2 (bd 2)) (Nat.pow 2 (bd 3)) (Nat.pow 2 lo) (Nat.pow 2 hi) F false = true := by
    unfold k4V9
    refine pickK_complete (fun _ => k3V9_mono _ _ _ _ _) ?_ _ _ _ (opts_bit_at h1 h2 hf)
    intro k'
    have hW3 : FreeSoundAt 320 320 480 P (Nat.land (Nat.shiftRight (fcommon F (2^a)) 1130) MASK802) :=
      free_crop hF (by omega) (by omega) (by omega) (by omega) (by omega) MASK802_eq
    exact k3V9_complete c ha160 hBcard hBA hPA hdis hW3 hlt k'
  exact Bool.false_ne_true (hch.symm.trans ht)

theorem rowOK_lt {s : ℕ × ℕ × ℕ × ℕ} {f : ℕ → ℕ → ℕ} {m : ℕ} (hm : m < s.1) :
    rowOK s f m = true := by
  unfold rowOK stageRow
  rw [if_pos hm]; rfl

theorem every_lt_start (s : ℕ × ℕ × ℕ × ℕ) (f : ℕ → ℕ → ℕ) :
    every (rowOK s f) s.1 = true :=
  every_intro fun _ hi => rowOK_lt hi

theorem erase_le_pred {A : Finset ℕ} {N : ℕ} (hA : A ⊆ Icc 1 N) :
    ∀ y ∈ A.erase N, y ≤ N - 1 := fun y hy => by
  have h1 := (mem_Icc.mp (hA (mem_of_mem_erase hy))).2
  have h2 := (mem_erase.mp hy).1
  omega

theorem by_max2 {A : Finset ℕ} {N lo hi : ℕ}
    (hA : A ⊆ Icc 1 N) (hNA : N ∈ A) (hc : A.card = 9)
    (hlo : lo ≤ bellExactMax8 178 N ∨ ∃ y ∈ A.erase N, lo ≤ y)
    (hhi : ∀ y ∈ A.erase N, y ≤ hi)
    (hcase : ∀ M, lo ≤ M → M < hi + 1 → M < N → M ∈ A.erase N → (∀ y ∈ A.erase N, y ≤ M) →
      ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id) :
    ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id := by
  by_contra hno
  have hsd : Erdos1.IsSumDistinctSet A N := by
    refine ⟨hA, ?_⟩
    rintro ⟨S, hS⟩ ⟨T, hT⟩ heq
    apply Subtype.ext
    by_contra hne
    exact hno ⟨S, mem_powerset.mp hS, T, mem_powerset.mp hT, hne, heq⟩
  have hne : (A.erase N).Nonempty := card_pos.mp (by rw [card_erase_of_mem hNA, hc]; omega)
  let M := (A.erase N).max' hne
  have hMA : M ∈ A.erase N := max'_mem _ hne
  have hMle : ∀ y ∈ A.erase N, y ≤ M := fun y hy => le_max' _ y hy
  have hMN : M < N := lt_of_le_of_ne (mem_Icc.mp (hA (mem_of_mem_erase hMA))).2 (mem_erase.mp hMA).1
  have hMhi : M ≤ hi := hhi M hMA
  have hMlo : lo ≤ M := by
    rcases hlo with hbell | ⟨y, hy, hylo⟩
    · exact hbell.trans (bellExactMax8_sound hsd hc hNA hMle (by omega) 178 (by omega))
    · exact hylo.trans (hMle y hy)
  exact hno (hcase M hMlo (by omega) hMN hMA hMle)

theorem split_range {P : ℕ → Prop} {lo mid hi : ℕ}
    (h1 : ∀ a, lo ≤ a → a < mid → P a) (h2 : ∀ a, mid ≤ a → a < hi → P a) :
    ∀ a, lo ≤ a → a < hi → P a := fun a hlo hhi =>
  if h : a < mid then h1 a hlo h else h2 a (Nat.le_of_not_lt h) hhi

theorem single_M {P : ℕ → Prop} {k : ℕ} (hk : P k) :
    ∀ M, k ≤ M → M < k + 1 → P M := fun M h1 h2 => by
  have heq : M = k := Nat.le_antisymm (Nat.lt_succ_iff.mp h2) h1
  subst heq; exact hk

theorem empty_range {P : ℕ → Prop} {lo hi : ℕ} (h : hi ≤ lo) :
    ∀ a, lo ≤ a → a < hi → P a := fun _ h1 h2 => False.elim (by omega)

theorem R_range_all {A : Finset ℕ} {N M j : ℕ} {nxt : Nat → Nat → Bool → Bool}
    (hc : Complete A N M j nxt) (hm : Mono nxt) {lo hi F : ℕ}
    (hch : levelK nxt (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false) :
    ∀ a, lo ≤ a → a < hi → F.testBit (1450 + a) = true →
      St A N M j a (fcommon F (Nat.pow 2 a)) → False :=
  fun _ h1 h2 hf hst => R_range hc hm hch h1 h2 hf hst

theorem R3_range_all {A : Finset ℕ} {N M : ℕ} {bd : ℕ → ℕ} (c : Ctx A N M bd) {lo hi F : ℕ}
    (hch : k4V9 (Nat.pow 2 (bd 1)) (Nat.pow 2 (bd 2)) (Nat.pow 2 (bd 3)) (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false) :
    ∀ a, lo ≤ a → a < hi → F.testBit (1450 + a) = true →
      St A N M 3 a (fcommon F (Nat.pow 2 a)) → False :=
  fun _ h1 h2 hf hst => R3_range c hch h1 h2 hf hst

theorem single_step {A : Finset ℕ} {N M j k F : ℕ} {bd : ℕ → ℕ} (c : Ctx A N M bd)
    (hj : j + 1 ≤ 7)
    (hsub : ∀ a, bd (j + 1) ≤ a → a < k → (fcommon F (Nat.pow 2 k)).testBit (1450 + a) = true →
      St A N M j a (fcommon (fcommon F (Nat.pow 2 k)) (Nat.pow 2 a)) → False) :
    ∀ a, k ≤ a → a < k + 1 → F.testBit (1450 + a) = true →
      St A N M (j + 1) a (fcommon F (Nat.pow 2 a)) → False := by
  intro a h1 h2 _ hst
  have heq : a = k := Nat.le_antisymm (Nat.lt_succ_iff.mp h2) h1
  subst heq
  obtain ⟨b, hb1, hb2, hbf, hbst⟩ := st_step c hj hst
  exact hsub b hb1 hb2 hbf hbst

theorem start_range {A : Finset ℕ} {N M hi7 F : ℕ} {bd : ℕ → ℕ} (c : Ctx A N M bd)
    (hsub : ∀ a, bd 7 ≤ a → a < hi7 → F.testBit (1450 + a) = true →
      St A N M 6 a (fcommon F (Nat.pow 2 a)) → False) :
    ¬ St A N M 7 hi7 F := by
  intro hst
  obtain ⟨a, ha1, ha2, haf, hast⟩ := st_step c (by decide) hst
  exact hsub a ha1 ha2 haf hast

theorem st_start_NM_hi {A : Finset ℕ} {N M hi7 : ℕ} {bd : ℕ → ℕ} (c : Ctx A N M bd)
    (hNA : N ∈ A) (hMA : M ∈ A.erase N) (hhi : hi7 ≤ 160)
    (hBle : ∀ x ∈ (A.erase N).erase M, x < hi7) :
    St A N M 7 hi7 (fcommon (fcommon F0 (Nat.pow 2 N)) (Nat.pow 2 M)) := by
  have hN160 : N ≤ 160 := c.2.2.1
  have hMNlt : M < N := c.2.2.2.1
  let B := (A.erase N).erase M
  let P : Finset ℕ := insert M {N}
  have hMN : M ≠ N := (mem_erase.mp hMA).1
  have hMnot : M ∉ ({N} : Finset ℕ) := by simp [hMN]
  have hF1 : FreeSoundAt 1450 (1450 - N) (1450 - N) {N} (fcommon F0 (2^N)) := by
    simpa using free_insert_at free_empty (notMem_empty N) (by omega) (by omega) (by omega)
  have hF2 : FreeSoundAt 1450 (1450 - 2 * 160) (1450 - 2 * 160) P (fcommon (fcommon F0 (2^N)) (2^M)) := by
    have h0 := free_insert_at hF1 hMnot (by omega) (by omega) (by omega)
    intro n h1 h2 hb
    exact h0 n (by omega) (by omega) hb
  refine ⟨B, P, ?_, ?_, Subset.rfl, ?_, ?_, hF2, hhi, hBle⟩
  · rw [card_erase_of_mem hMA, card_erase_of_mem hNA, c.2.1]
  · rw [card_insert_of_notMem hMnot, card_singleton]
  · exact insert_subset_iff.mpr ⟨mem_of_mem_erase hMA, singleton_subset_iff.mpr hNA⟩
  · refine disjoint_left.mpr fun x hx hp => ?_
    rcases mem_insert.mp hp with rfl | hN
    · exact (mem_erase.mp hx).1 rfl
    · rw [mem_singleton] at hN; subst hN; exact (mem_erase.mp (mem_of_mem_erase hx)).1 rfl

theorem slice_refute_hi {A : Finset ℕ} {N M hi7 : ℕ} {st : ℕ → ℕ → ℕ × ℕ × ℕ × ℕ} {cut bd : ℕ → ℕ}
    (hA : A ⊆ Icc 1 N) (hNA : N ∈ A) (hMA : M ∈ A.erase N) (hMle : ∀ x ∈ A.erase N, x ≤ M)
    (hc : A.card = 9) (hN160 : N ≤ 160) (hMN : M < N) (hhi7 : hi7 ≤ 160)
    (hBle : ∀ x ∈ (A.erase N).erase M, x < hi7)
    (hcut : ∀ r, 1 ≤ r → r ≤ 7 → cut r ≤ 512)
    (hex8 : ∀ r, 1 ≤ r → r ≤ 7 → ∀ m b, lookup (st r (8 - r)) m b ≤ envExact8 r m b)
    (hbd : ∀ r, 1 ≤ r → r ≤ 7 → bd r ≤ bellGap (N - M) (cut r) M (lookup (st r (8 - r))))
    (hrej : Ctx A N M bd → ¬ St A N M 7 hi7 (fcommon (fcommon F0 (Nat.pow 2 N)) (Nat.pow 2 M))) :
    ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id := by
  by_contra hno
  have hsd : Erdos1.IsSumDistinctSet A N := by
    refine ⟨hA, ?_⟩
    rintro ⟨S, hS⟩ ⟨T, hT⟩ heq
    apply Subtype.ext
    by_contra hne
    exact hno ⟨S, mem_powerset.mp hS, T, mem_powerset.mp hT, hne, heq⟩
  have c := mk_ctx hsd hc hN160 hNA hMA hMle hMN hcut hex8 hbd
  exact hrej c (st_start_NM_hi c hNA hMA hhi7 hBle)

theorem start_range_lo {A : Finset ℕ} {N M lo7 hi7 F : ℕ} {bd : ℕ → ℕ} (c : Ctx A N M bd)
    (hNA : N ∈ A) (hMA : M ∈ A.erase N) (hlo : ∃ y ∈ (A.erase N).erase M, lo7 ≤ y)
    (hsub : ∀ a, max lo7 (bd 7) ≤ a → a < hi7 → F.testBit (1450 + a) = true →
      St A N M 6 a (fcommon F (Nat.pow 2 a)) → False) :
    ¬ St A N M 7 hi7 F := by
  intro h
  obtain ⟨B, P, hcard, hPcard, hBA, hPA, hdis, hF, hhi160, hlt⟩ := h
  have hBcard : ((A.erase N).erase M).card = 7 := by
    rw [card_erase_of_mem hMA, card_erase_of_mem hNA, c.2.1]
  have hBeq : B = (A.erase N).erase M := eq_of_subset_of_card_le hBA (by omega)
  obtain ⟨y, hy, hylo⟩ := hlo
  have hne : B.Nonempty := card_pos.mp (by omega)
  let a := B.max' hne
  have haB : a ∈ B := max'_mem B hne
  have haP : a ∉ P := disjoint_left.mp hdis haB
  have haA : a ∈ A := mem_of_mem_erase (mem_of_mem_erase (hBA haB))
  have halt : a < hi7 := hlt a haB
  have halo : lo7 ≤ a := hylo.trans (le_max' B y (hBeq ▸ hy))
  have habd : bd 7 ≤ a := by
    have := c.2.2.2.2 B hBA hne (by omega); rwa [hcard] at this
  have hbit : F.testBit (1450 + a) = true :=
    free_allowed_at c.1 hPA hF haP haA (by omega)
  have hF' : FreeSoundAt 1450 (1450 - 3 * 160) (1450 - 3 * 160) (insert a P) (fcommon F (2^a)) := by
    have h0 := free_insert_at hF haP (by omega) (by omega) (by omega)
    intro n h1 h2 hb; exact h0 n (by omega) (by omega) hb
  refine hsub a (max_le halo habd) halt hbit ⟨B.erase a, insert a P, ?_, ?_, (erase_subset _ _).trans hBA,
    insert_subset_iff.mpr ⟨haA, hPA⟩, ?_, hF', by omega, ?_⟩
  · rw [card_erase_of_mem haB, hcard]
  · rw [card_insert_of_notMem haP, hPcard]
  · refine disjoint_left.mpr fun x hx hp => (mem_insert.mp hp).elim (mem_erase.mp hx).1
      (disjoint_left.mp hdis (mem_of_mem_erase hx))
  · intro x hx; exact lt_of_le_of_ne (le_max' B x (mem_of_mem_erase hx)) (mem_erase.mp hx).1

end OMA.SumDistinct9Fast

namespace OMA.SumDistinct9Fast
open Finset

-- ==================== CERTIFIED DOUBLE-EXACT TABLES ====================

def st_1_1 : ℕ × ℕ × ℕ × ℕ := (1, 4, 272, 0x101010101010101010101010101010101010101010101010101010101011e010000000000000000000000000000000000000000000000000000000000000000000001010101010101010101010101010101010101010101010101010101010101012002)
def st_1_2 : ℕ × ℕ × ℕ × ℕ := (1, 8, 272, 0x101010101010101010101010101010101010101010101010101011b010000000000000000000000000000000000000000000000000000000000000000000000000000010101010101010101010101010101010101010101010101010101011c030000000000000000000000000000000000000000000000000000000000000002010300000101010101010101010101010101010101010101010101010101010101011e040000000000000000000000000000000000000000000000000000000000000000000001010101010101010101010101010101010101010101010101010101010101012003)
def st_1_3 : ℕ × ℕ × ℕ × ℕ := (1, 16, 272, 0x101010101010101010101010101010101011201000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001010101010101010101010101010101010101130300000000000000000000000000000000000000000000000000000000000000000000000000000000000000010101010101010101010101010101010101010101010317040000000000000000000000000000000000000000000000000000000000000002010500000000000001010101010101010101010101010101010101010101010101011a060000000000000000000000000000000000000000000000000000000000000000000000000000010101010101010101010101010101010101010101010101010101011c070000000000000000000000000000000000000000000000000000000000000002010700000101010101010101010101010101010101010101010101010101010101031e060000000000000000000000000000000000000000000000000000000000000002010700000101010101010101010101010101010101010101010101010101010101011e070000000000000000000000000000000000000000000000000000000000000000000001010101010101010101010101010101010101010101010101010101010101012004)
def st_1_4 : ℕ × ℕ × ℕ × ℕ := (1, 32, 272, 0x101010101010101010101010101010f0100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010101010101010101010101010101010111030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001010101010101010101010101010101011105000000000000000000000000000000000000000000000000000000000000000401050000000000000000000000000000010101010101010101010101010101010103120600000000000000000000000000000000000000000000000000000000000000020107000000000000000000000000000000010101010101010101010101010101010111080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001010101010101010101010101010101011109000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010101010101010101010101010101010103120a0000000000000000000000000000000000000000000000000000000000000002010b0000000000000000000000000000010101010101010101010101010101010101120b0000000000000000000000000000000000000000000000000000000000000406020a0000000000000000000000010101010101010101010101010101010101010305150b0000000000000000000000000000000000000000000000000000000000000204020c0000000000000000000101010101010101010101010101010101010101010103170c0000000000000000000000000000000000000000000000000000000000000002010d0000000000000001010101010101010101010101010101010101010101010101190d0000000000000000000000000000000000000000000000000000000000000000000000000000010101010101010101010101010101010101010101010101010101011c0d0000000000000000000000000000000000000000000000000000000000000002010d00000101010101010101010101010101010101010101010101010101010101031e0c0000000000000000000000000000000000000000000000000000000002020204040a00000000010101010101010101010101010101010101010101010101010101031c0b0000000000000000000000000000000000000000000000000000000000000002010b00000101010101010101010101010101010101010101010101010101010101011e0a0000000000000000000000000000000000000000000000000000000000000000000001010101010101010101010101010101010101010101010101010101010101012005)
def st_1_5 : ℕ × ℕ × ℕ × ℕ := (1, 62, 256, 0x101030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010101030500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000101010101050606000000000000000000000000000000000000000000000000000000000004010700000000000000000000000000000000000000000000000001010101010306080000000000000000000000000000000000000000000000000000000000020109000000000000000000000000000000000000000000000001010101010101070a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010101010101010101010a0b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000101010101010101010101010c0d000000000000000000000000000000000000000000000000000000000004010d0000000000000000000000000000000101010101010101010101010101030f0e000000000000000000000000000000000000000000000000000000000002010f000000000000000000000000010101010101010101010101010101010101120f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000101010101010101010101010101010105111000000000000000000000000000000000000000000000000000000004060a030f000000000000000000000000010101010101010101010101010101030509121000000000000000000000000000000000000000000000000000000002040803110000000000000000000000000000000101010101010101010101010101050f1200000000000000000000000000000000000000000000000000000000040602120000000000000000000000000000000101010101010101010101010103050f130000000000000000000000000000000000000000000000000000000002040214000000000000000000000000000001010101010101010101010101010103101400000000000000000000000000000000000000000000000000000000000201150000000000000000000000000000000001010101010101010101010101010e1500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000101010101010101010101010101010f150000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001010101010101010101010101010103101600000000000000000000000000000000000000000000000000000000000201170000000000000000000000000000010101010101010101010101010101011017000000000000000000000000000000000000000000000000000000000406021600000000000000000000000001010101010101010101010101010101030512170000000000000000000000000000000000000000000000000000000202040317000000000000000000000000010101010101010101010101010101030303121600000000000000000000000000000000000000000000000002020204080a061400000000000000000000010101010101010101010101010101010103070914150000000000000000000000000000000000000000000000000000000004060216000000000000000000010101010101010101010101010101010101030507151600000000000000000000000000000000000000000000000000000002040603170000000000000000000101010101010101010101010101010101010103051517000000000000000000000000000000000000000000000000000002020204041600000000000000010101010101010101010101010101010101010101010317170000000000000000000000000000000000000000000000000000000000020117000000000001010101010101010101010101010101010101010101010101191600000000000000000000000000000000000000000000000000000000000000000000010101010000000000010101010101010101010101010101010101011c1500000000000000000000000000000000000000000000000000000000000201150100000000000000000000000001010101010101010101010101010101031e140000000000000000000000000000000000000000000000000000020202040412000000000000000101010101010101010101010101010101010103030305170f00000000000000000000000000000000000000000000000000000202020404100000000000000000000000010101010101010101010101010101010101031310000000000000000000000000000000000000000000000000000000000002010f000000000000000101010101010101010101010101010101010101010101170d00000000000000000000000000000000000000000000000000000000000000000101010101010101010101010101010101010101010101010101010101011e06)
def st_1_6 : ℕ × ℕ × ℕ × ℕ := (1, 101, 200, 0x601160000000000000000000000000000000000000003050b0f04150000000000000000000000000000000000000002040a0e0416000000000000000000000000000000000001010101090d0617000000000000000000000000000000000000000000060a021800000000000000000000000000000000000001010105090519000000000000000000000000000000000000000004060a03190000000000000000000000000000000000000001030509041a0000000000000000000000000000000000000000020408031b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020123000000000000000000000000000000000000000001010103230000000000000000000000000000000000000000000000000000000000000000000000000000000000000101010101050624000000000000000000000000000000000000000004060a032300000000000000000000000000010101010101010305090a240000000000000000000000000000000000000000020206032500000000000000000000000101010101010101010101050c26000000000000000000000000000000000000000000000000000000000000000000000000000000000001010101010101072d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000101010335000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001001260000000000000000000000000000000000000000000b0f0227000000000000000000000000000000000000000000080c0228000000000000000000000000000000000000000007090d0328000000000000000000000000000000000000000004060a032900000000000000000000000000000000000001030303070529000000000000000000000000000000000002020204080a0628000000000000000000000000000000000001010103070906290000000000000000000000000000000000000000000406022a0000000000000000000000000000000001010101030507072a0000000000000000000000000000000000000000020406032b0000000000000000000000000000010001000001010305092b0000000000000000000000000000000000000002020204042a0000000000000000000000000000000000000101010103052b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000101023000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a0128000000000000000000000000000000000000000000000701290000000000000000000000000000000000000000000608022900000000000000000000000000000000000003030505070528000000000000000000000000000000020204040406060608260000000000000000000000010103030305050507090d0f0c23000000000000000000000000000002020204040406080c0925000000000000000000000000000001010101010101030309290000000000000000000000000000000000000000000002012b0000000000000000000000000000010101010101010001092d0000000000000000000000000000000000000000000000000000000000000000000000000000000000010101000100010731000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010001033500000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000517230000000000000000000000000000000000000000000004012400000000000000000000000000000000000000000001030224000000000000000000000000000000000000000000000201230000000000000000000000000000000101010101010101082100000000000000000000000000000000000000000000000000000000000000000000000000000001010101010001000109210000000000000000000000000000000000000000000000000000000000000000000000000000000000010001000000010725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001012d0000000000000000000000000000000000000000000406021500000000000000000000000000000000000000000003050216000000000000000000000000000000000000000002020403160000000000000000000000000000000000000101010103051500000000000000000000000000000000000000000000020113000000000000000000000000000000010101010001000108150000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000100010519)
def st_1_7 : ℕ × ℕ × ℕ × ℕ := (27, 159, 112, 0x1a1e023c00000000000000000013171d033d00000000000000000c10161a043e0000000000000007090d1317053f00000000000006080a0e141a063f0000000000000005070b11170540000000000000000004040c100441000000000000000303070d110541000000000000000002040a0e0442000000000000000103090d11054200000000000000000600001004420000000000000000000000130142000000000000000000000c100243000000000000000000090b0f03440000000000000000080a0c100444000000000000000005070b0f044500000000000000000006080c034600000000000000000507090d044600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001014024b0000000000000000000b0d11034c0000000000000000060a0c10044d000000000000030307090d11064d000000000000020206080a0e064e00000001010101050507070b094e00000000000004040606080c064e0001010101010103030505050b5000000000000000000202040404520000000000000101010101030654000000000000000000000000000000000000000000010101010105580000000000000000000000000000000000000000000000010101035c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d0f024b000000000000000000080c0e034c00000000000000000305090b044d000000000000000204060a0c054d000000000000000001030709044e000000000000000000000406024e000000000001010103050709074d000000000000000002040608044e000000000001010101030507074e000000000000000002020006044d0100010000010000030303050c4b000000000000000000020204034c000000000000000001010103044c0000000000000000000000000000000000000000000000000101024f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a0a023c000000000909090b0d0f13150838000000060808080a0c0e121409390000050505070707090b0f110a3a0002040404060606080a0c100b3b0001010103030305050507090b3d000000000002020202020404073f00000000010101010101010308410000000000000000000000000000000000000000010101010101064500000000000000000000000000000000000000000000000000010149)
def st_2_1 : ℕ × ℕ × ℕ × ℕ := (1, 8, 200, 0x10101010101010101010a0100000000000000000000000202020202020202020202020c0200000000000000000202020202020202020202020202020f0300000000000000000000000000000000000000000000030103000000000101010101010101010101010101010101010113040000000002020202020202020202020202020202020202130402020202020202020202020202020202020202020202021703)
def st_2_2 : ℕ × ℕ × ℕ × ℕ := (1, 16, 200, 0x10101010101010101090100000000000000000000000000020202020202020202020a0200000000000000000000000000020202020202020202020a030000000000000000000000000000000000000000000000000000000000000000000000000000010101010101010101040a0400000000000000000000000000020202020202020202020a05000000000000000000000000000002020202020202020309060000000000000000000000000000000000000000000304020600000000000000000000000000010101010101010101040a0700000000000000000000020202020202020202020202040d070000000000000202020202020202020202020202020205110600000000000000000000000000000000000000000000030107000000000101010101010101010101010101010101010113070000000002020202020202020202020202020202020202130602020202020202020202020202020202020202020202021704)
def st_2_3 : ℕ × ℕ × ℕ × ℕ := (1, 32, 200, 0x101010101050100000000000000000000000000000000000002020202020502000000000000000000000000000000000000020202020205030000000000000000000000000000000000000000000000000000000000000000000000000000000000000001010101010505000000000000000000000000000000000002020202020506050000000000000000000000000000000000000202020203050600000000000000000000000000000000000000000000040107000000000000000000000000000000000101010101010407080000000000000000000000000000020202020202020206090800000000000000000000000000020202020202020203060a090000000000000000000000000000000000000000000304020a00000000000000000000000000010101010101010104060a0a00000000000000000000000000020202020202020202040a0b0000000000000000000000000000020202020202020202090b0000000000000000000000000000000000000000000609020a00000000000000000000000000010101010101010104070a0b0000000000000000000000000000020202020202020205090c00000000000000000000000000020202020202020303030a0c0000000000000000000000000000000000000000030304030d0000000000000000000000000000010101010101010405090d00000000000000000000000000020202020202020205060a0c00000000000000000000000000020202020202020203060a0d0000000000000000000000000000000000000000030306030d00000000000000000000000101010101010101010404060c0c0000000000000002020202020202020202020204040407100a0000000000000202020202020202020202020202020205110b0000000000000000000000000000000000000000000003010b0000000001010101010101010101010101010101010101130a0000000002020202020202020202020202020202020202130802020202020202020202020202020202020202020202021705)
def st_2_4 : ℕ × ℕ × ℕ × ℕ := (1, 58, 168, 0x6010600000000000000000000000000000000000004010700000000000000000000000000000000010105030800000000000000000000000000000002020205040900000000000000000000000000000202020203050a00000000000000000000000000000000000408020a00000000000000000000000000000101010408050b00000000000000000000000000000002020206040c00000000000000000000000000000000020306030d00000000000000000000000000000000030408030d00000000000000000000000000000001010406040e00000000000000000000000000000000020204030f00000000000000000000000000000002020202040f00000000000000000000000000000000000000000000000000000000000000000000000101010107051000000000000000000000000000020202050b0e060f0000000000000000000000000000020203090c05100000000000000000000000000000000004070a03110000000000000000000000000000000004050803120000000000000000000000000000000205050604120000000000000000000000000000000303030704130000000000000000000000000000000003040703140000000000000000000000000000000104050904140000000000000000000000000000000202020604150000000000000000000000000000020202060905150000000000000000000000000000000407080c04140000000000000000000000000101010405080c07150000000000000000000000020202020205050908160000000000000000000202020202030303070c0a160000000000000000000000000000030304070a051700000000000000000000010101010104040708091700000000000000000002020202020205060a0c0a160000000000000000000202020202020305080a0a1700000000000000000000000000000303060608051700000000000000000000000101010404060606081600000000000000000002020202040404070d100a1400000000000000000002020202020202050b0e0a150000000000000000000000000000000000060902160000000000000000000000010101010104070a0816000000000000000000000002020202020205080817000000000000000000000002020202030303060817000000000000000000000000000303030404040616000000000000000000010101010101010404050a17000000000000000000000002020202020205060817000000000000000000000002020203030306070816000000000000000000000003030304040407080814000000000000000000010101010104040405080a15000000000000000000000202020202020405080915000000000000000000020202020202020505080a1400000000000000000000000000030303060608061200000001010101010101010104040406060609100f00000002020202020202020202020204040407101000000202020202020202020202020202020205111000000000000000000000000000000000000003010f01000000010101010101010101010101010101130d000000000202020202020202020202020202020f0a000002020202020202020202020202020202021106)
def st_2_5 : ℕ × ℕ × ℕ × ℕ := (5, 88, 80, 0x90e021e000000000005090c031f0000000203070a0b051f00000407080b1014061e00000000000005070222000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010012a000000000c0f10140428000000000c0d1014042900000000090c0d11042a00000006090a0e14052a0000000407080c11052b00000405070a0a0e062b0000020205050808062d00000000020203030431000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a011f000000000406070a041e000204040407070a071c0202020202050505081c0000000000000303021e000001010001010106200000000000020202032200000000000002020224)
def st_2_6 : ℕ × ℕ × ℕ × ℕ := (46, 133, 72, 0x191e02480000000000151a02490000000014181b034900001213171a1b054813171a1b1f24280746101417181f24280747001114151c2125064800000f1213191e054a00000000001217024c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000181e02480000000000161a02490000000013141803490000101114181e054800000a0d0e1218054900000b0c0f1318054900000a0e11111505480007080c0f0f120649000007070a0a0d054b00000005050808044d)
def st_3_1 : ℕ × ℕ × ℕ × ℕ := (1, 16, 232, 0x1010101010101010101010b010000000000000000000000000000000002020202020202020202020b020000000000000000000000000000000003030303030303030303030b030000000000000000000000000000000003030303030303030303030b040000000000000000000000000000000004040404040404040404040b040000000000000000000000000000000004040404040404040404050b050000000000000000000000000000000003030303030303030303050b0600000000000000000000000000000000000000000000000000040602060000000000000000000000000101010101010101010101010101050f07000000000000000000020202020202020202020202020202020206120700000000000303030303030303030303030303030303030303060616060000000303030303030303030303030303030303030303030303031807000000040404040404040404040404040404040404040404040404180700000004040404040404040404040404040404040404040404040418060303030303030303030303030303030303030303030303030303031b04)
def st_3_2 : ℕ × ℕ × ℕ × ℕ := (1, 32, 232, 0x101010101010601000000000000000000000000000000000000000000020202020202060200000000000000000000000000000000000000000003030303030306030000000000000000000000000000000000000000000303030303030604000000000000000000000000000000000000000004040404040404070500000000000000000000000000000000000004040404040404040509050000000000000000000000000000000000030303030303030303060a0600000000000000000000000000000000000000000000000000000601070000000000000000000000000000000001010101010101010101050b080000000000000000000000000000000002020202020202020202080b080000000000000000000000000000000003030303030303030303070b090000000000000000000000000000000000030303030303030304040a0a0000000000000000000000000000000004040404040404040405090b0a0000000000000000000000000000000004040404040404040505060b0b0000000000000000000000000000000003030303030303050606090b0b000000000000000000000000000000000000000000040606060a0a060a0000000000000000000000000000000001010101010105070707070b0b0000000000000000000000000000000000020202020202060707080a0c0000000000000000000000000000000003030303030303060608090b0c0000000000000000000000000000000003030303030303030307090b0d0000000000000000000000000000000004040404040404040407090b0d00000000000000000000000000000404040404040404040404080a0d0c0000000000000000000000000000030303030303030303030305090d0d000000000000000000000000000000000000000000000000040408030d000000000000000000000101010101010101010101010101050509110c000000000000020202020202020202020202020202020206060909150a000000000003030303030303030303030303030303030303030606160b000000030303030303030303030303030303030303030303030303180b000000040404040404040404040404040404040404040404040404180a00000004040404040404040404040404040404040404040404040418080300000303030303030303030303030303030303030303030303031b05)
def st_3_3 : ℕ × ℕ × ℕ × ℕ := (1, 61, 208, 0x30104000000000000000000000000000000000000000000000404020500000000000000000000000000000000000000000004040403060000000000000000000000000000000000000003030303060506000000000000000000000000000000000000000000000007010700000000000000000000000000000000000001010101010706080000000000000000000000000000000000000002020202060509000000000000000000000000000000000000000303030303050a00000000000000000000000000000000000003030303040a060a000000000000000000000000000000000000040404040509060b000000000000000000000000000000000000000004040506040c000000000000000000000000000000000000000000030607030d00000000000000000000000000000000000000000006070c030d000000000000000000000000000000000000000000050809030e000000000000000000000000000000000000000000020809030f00000000000000000000000000000000000000000307090c040f0000000000000000000000000000000000000000040409090410000000000000000000000000000000000000000005090a0e041000000000000000000000000000000000000005060a0b0e0f060f0000000000000000000000000000000000000606090b0b0c06100000000000000000000000000000000000000006060a0a0d051100000000000000000000000000000000000000070707070d0512000000000000000000000000000000000000060707080c0f061200000000000000000000000000000000000303060608090f071300000000000000000000000000000000030303030307090d081400000000000000000000000000000404040404040407090f0a1400000000000000000000000000040404040404040404040a0b1500000000000000000000000000030303030303030303090d0b150000000000000000000000000000000000000000060a0c120414000000000000000000000000000001010101010105070b110a1500000000000000000000000000000202020202020206060c0a1600000000000000000000000000000003030303030303090f091600000000000000000000000000000000030303040404080c08170000000000000000000000000000000404040404050509090917000000000000000000000000000004040505050506060e120a16000000000000000000000000000003030505060606070b0f0a17000000000000000000000000000000040406060707080b0c0917000000000000000000000000000001050507070808090f120a16000000000000000000000000000206060808090c0f0f13130b1400000000000000000000000000000303060609090c0c10100a15000000000000000000000000000003030303070909090d0d0a1600000000000000000000000000000004040404080a0a0a0a09160000000000000000000000000000000004050505090a0a0b0817000000000000000000000000000000030505060609090b0c091700000000000000000000000000000404060606060a0a0c0d0a16000000000000000000000000000001010505070707070b0d0a17000000000000000000000000000202020206060707070b0d0b17000000000000000000000000000303030306060608080b0d0b16000000000000000000000003030303030307070808080c0e0d1400000000000000000000000404040404040404070707090d0d1500000000000000000000000404040404040404040406080c0d1500000000000000000003030303030303030303030307070b0f1400000000000000000000000000000000000004040408080c0612000000010101010101010101010101010105050509090c0c150f00000002020200000000020202020202020202020606090915100000030300000000000000000303030303030303030306061610030000000000000000000000030303030303030303030303180f0000000000000000000004040404040404040404040404040e0d000000000000040404040404040404040404040404040404120a0000000000000303030303030303030303030303030303031207)
def st_3_4 : ℕ × ℕ × ℕ × ℕ := (9, 99, 112, 0x120116000000000000000000000c1302170000000000000000000a0d130318000000000000000007070d1204190000000000000707080c0f16061900000000000000060608090f051b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010011e000000000000000000070d13031e000000000000000002060c10041f000000000000000003090d0f041f00000000000004080a0e161c061e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c012800000000000000000000161c022900000000000000000000161a022a00000000000000001014161c042a00000000000000000e101117042b0000000000000b0b0e101418062b00000000000a0a0b0d111416072b000000000000000707070a0c052f0000000000000000060607070432000000000000000000000019012a000000000000000014181a200428000000000000000d1315191f052900000000000000080e12141a052a00000000000000000d0f151d042a00000000000000000a0c1218042b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c0f110321000000000000000b0b0c0c0c0520000000000000000608080b0b0522000000030707070000000c10091f000404040000000007090b0f0b1e04040000000000040606060a0c1e0003000000000000030303030b20)
def st_3_5 : ℕ × ℕ × ℕ × ℕ := (50, 149, 72, 0x282b32034100000023282b32044200001b2126293005430015171d22252c0644000015191d2027054500000000001c1f02470000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000262c0248000000001b21270349000000181e242804490000001d2327290448002226282e363c0646001d212300353b064700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000023014e0000001c1f2327044d16191b1e222527074c00131617191d20064e0000121313161805500000000f11121304520000000000000000000000000000000000000000000000000000000000000000002c01480000000000272f0248000000000022280249000000191d1f2504490000001a1e242c044800000000151b23034900000012161c220449)
def st_4_1 : ℕ × ℕ × ℕ × ℕ := (1, 32, 208, 0x1010101010101010109010000000000000000000000000000020202020202020202020a020000000000000000000000000000000303030303030303030903000000000000000000000000000000040404040404040404090400000000000000000000000000000004040404040404040409050000000000000000000000000000050505050505050505050a050000000000000000000000000000000606060606060606060906000000000000000000000000000000060606060606060607090700000000000000000000000000000007070707070707070709080000000000000000000000000000070707070707070708080a080000000000000000000000000000060606060606060608090a090000000000000000000000000007070707070707070707090b0a00000000000000000000000007070707070707070708080a0c0a0000000000000000000000000606060606060606060809090c0b000000000000000000000000000404040404040407090a0a0b0b00000000000000000000000000000000000005080a0a0a0a060a0000000000000000000000000101010101010106090b0b0b0c0b0000000000000000000000000000020202020202070a0b0b0a0c0000000000000000000000000000030303030303080a0a0c0a0c00000000000000000000000000000404040404040408080b0a0d00000000000000000000000000040404040404040404090c0b0d0000000000000000000000050505050505050505050a0c0c0d0c000000000000000000000000060606060606060606060a0a0c0d00000000000000000000000000060606060606060606060b0b0d000000000000000000000007070707070707070707070b0b0d0c0000000000000000070707070707070707070707070a0a0a100a000000000000000006060606060606060606060606060606100b0000000000000000000707070707070707070707070707070f0b000000000000000707070707070707070707070707070707110a00000000060606060606060606060606060606060606060614080404040404040000040404040404040404040404040404041805)
def st_4_2 : ℕ × ℕ × ℕ × ℕ := (1, 60, 144, 0x4010500000000000000000000000000000505020600000000000000000000000006060606040600000000000000000000000606060607050700000000000000000000070707070708060800000000000000000007070707070708070900000000000000000606060606060609080a0000000000000707070707070707090a0a0a0000000000000000070707070707080b080b0000000000000000000606060606090b070c0000000000000000000404040404090a070d00000000000000000000000000080b0d030d00000000000000000001010101060b0c070e00000000000000000002020202020a0d070f00000000000000000003030303080d0e070f00000000000000000004040404040c0e0710000000000000000004040405050a0e0e08100000000000000505050506060e0f0f0f0a0f0000000000000000060606070c0f10100810000000000000000000070707080e10100711000000000000000000070808080c0f0f0712000000000000000000080808080d0d120712000000000000000000090909090909110713000000000000000000090a0a0a0a0a0f07140000000000000000000a0a0a0a0b0b130714000000000000000000090b0b0b0b0c11071500000000000000000a0a0b0b0c0c0d1308150000000000000a0a0a0a0c0c0d1114140a14000000000000000b0b0b0b0d0d0d12120915000000000000000a0b0b0c0c0d0d0e0e0916000000000000080a0a0c0c0c0c0e0f140a160000000000000408080b0d0d0d0d0f100a170000000000040404090c0d0d0d0e10140b170000000005050000000c0c0e0e1013150c1600000000060000000000000d0d0f0f110c17000000000000000000000d0d0e0e101306170000000000000000000b0c0e0f0f1414071600000000000000000a0a0f10101414140814000000000000000006060b0e10101010081500000000000000000007070c0f111111071600000000000000000708080d1011111208160000000000000000060808090e10101208170000000000000000070709090e0e11120817000000000000000000080a0a0f11111307160000000000000000000000090b0f0f12051700000000000000000000070a0a0b0e11061700000000000000000008080a0a0a0f12071600000000000000000808080b0b1012120814000000000000000004040409090c101008150000000000000000050505050a0a0c0e08150000000000000606060606060a0a0a0f0a140000000606060606060606060b0b0f0f0d12070707070707070707070b0b0b0e0e0e100f070707070707070707070707070a0a0a1010000606000606060606060606060606060f10000000000000070707070707070707070a0f000000000000070707070707070707070a0d000000000606060606060606060606060c0a040404040404040404040404040404041006)
def st_4_3 : ℕ × ℕ × ℕ × ℕ := (7, 91, 88, 0x1b011c000000000000001319021d000000000000111315031e000000000f1214151b051e0000000d0d12131519061f00000909111314151d071f0a000a0f1313151b1d091f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021012b0000000000001d1f25032a000016191d1f232626072800001216171d1f242407290000121213191d1e20072a0012121317191a1e20082a00001012120017171a072c000000000011000013042f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018011e000000000000000016011f000000000000001214021f00000000000e0e1012041e0000000a0a0a0e0e0e061d000000000606060a0a051f00000000000606060604210000000000000000070125)
def st_4_4 : ℕ × ℕ × ℕ × ℕ := (49, 136, 88, 0x3a014800000000000000303602490000000000002c3234034900000000292f323a40054800000000252a2c343a054900000024262832383c0649000026282e34383b43074825002c3236393b41430947000000000000003233024b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003e3e0246000000000000393c3c03470000000000313538380448000000002b31333438054800000000252b2d303205490000002123292c2e3006490000002327282a30320648000000002324262c2e0549000000000000242528034a000000000000000021014c)
def st_5_1 : ℕ × ℕ × ℕ × ℕ := (1, 61, 200, 0x401040000000000000000000000000000000000000000000505020500000000000000000000000000000000000000000505050306000000000000000000000000000000000000060606060605060000000000000000000000000000000000070707070707060700000000000000000000000000000000080808080808080708000000000000000000000000000000000808080808080907090000000000000000000000000000000000090909090909060a000000000000000000000000000000000a0a0a0a0a0a0a070a000000000000000000000000000000000a0a0a0a0a0b0b070b00000000000000000000000000000000000b0b0b0b0b0c060c00000000000000000000000000000000000b0b0b0b0c0c060d000000000000000000000000000000000a0a0a0a0c0d0d070d000000000000000000000000000000000b0b0b0b0b0d0e070e0000000000000000000000000000000000000c0c0c0c0e050f0000000000000000000000000000000000000c0d0d0d0f050f0000000000000000000000000000000000000d0d0e0e0e05100000000000000000000000000000000000000e0e0f0f0f0510000000000000000000000000000000000e0f0f0f0f0f0f070f000000000000000000000000000000000d0f1010101010071000000000000000000000000000000000000e1011111111061100000000000000000000000000000000000f0f111111110612000000000000000000000000000000000f1010121212120712000000000000000000000000000000000e101111121213071300000000000000000000000000000000000f11111111130614000000000000000000000000000000000d1012121212140714000000000000000000000000000000000e0e111212131307150000000000000000000000000000000e0f0f111113141408150000000000000000000000000a0d0f0f0f0f12141414140b14000000000000000000000001070b0e10101010131515150c1500000000000000000000000002080c0f101011111415150b1600000000000000000000000303090d0f0f1112121414160c1600000000000000000000000000000a0d0d10121212121509170000000000000000000000000000000a0e111313131316081700000000000000000000000000000b0f1213131414161609160000000000000000000000000000060c1012121414141409170000000000000000000000000000000d10101315151515081700000000000000000000000000000d0d111415151515150916000000000000000000000008080e1214141414141414140c1400000000000000000000000009090f12121515151515150b150000000000000000000000000a0a0a0f0f1315151515150b1600000000000000000000000a0a0a0a0a101313141414160c1600000000000000000000000000000b0b0b10101212121509170000000000000000000000000000000b0b0b0f0f0f1316081700000000000000000000000000000a0a0a0a0a10141616091600000000000000000000000000000b0b0b0b0b0b11141409170000000000000000000000000000000c0c0c0c0c111115081700000000000000000000000000000c0c0c0c0c0c121515091600000000000000000000000d0d0d0d0d0d0d12121414140c140000000000000000000000000d0d0d0d0d0d0d0d1111110b1500000000000000000000000c0c0c0c0c0c0c0c0c0c0c120c150000000000000000000d0d0d0d0d0d0d0d0d0d0d0d12120e1400000000000000000d0d0d0d0d0d0d0d0d0d0d0d1111110f1200000000000c0c0c0c0c0c000c0c0c0c0c0c0c0f0f0f0f120f00000000000a0a0a0a0a00000000000a0a0a0a0a0a0a0a121000000000000b0b0b00000000000000000b0b0b0b0b0b0b12100000000b0b000000000000000000000b0b0b0b0b0b0b0b140f0a00000000000000000000000a0a0a0a0a0a0a0a0a0a0a170d00000000000000000000000008080808080808080808080b0a00000000000000000000000005050505050505050505050b08)
def st_5_2 : ℕ × ℕ × ℕ × ℕ := (10, 95, 112, 0x1819021900000000000000000017171a031a00000000000000001718181a041b000000000000001416181819051c000000000010141417171a1c071c00000000000d141515151a1b071d0000000000000000000000000000000000000000000000001c1d021e0000000000000000000000000000000000000000000000001d1d021f000000000000000000001a1d022100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000252729032a000000000000000000202426032b000000000000001d1f1f2127052b00000000001e1e1e20242828072a001a1d1e1e1f1f25252828280b28001a1b1b1d1d1f00000025250b2900000000000000000000001901331300000000000000000021270c2a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c1c1c031e000000000000000000191919031f000000000000001212141416051f00000000000d0d1111000017071e00000000000000000c000c0c0423)
def st_5_3 : ℕ × ℕ × ℕ × ℕ := (52, 141, 104, 0x3f01470000000000000000373a40034700000000003337393d43450646000000003233363738404207470000000000003536373b3d0548000000002c3335373a3c420748000000000000000036393b034a000000000000000000000000000000000000000000004445024800000000000000000000000000000000000000000000000000000000000000000000004545024800000000000000000042420249000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003d43024b0000000000383a3c4044440649313133393b3b41414444440b4600002e3438383c3e4141410947000000313333393900003c0848000000303034000000393b08480000000000000000000000000000000000000000000000000000000000000000000000383e0248)
def st_6_1 : ℕ × ℕ × ℕ × ℕ := (8, 95, 112, 0x190119000000000000000000001a1a021a0000000000000000001a1a1b031b00000000000000001b1b1b1b041c0000000000001a1a1b1b1c1c061c00000000001a1a1a1a1a1c1d071d0000000000000000001b1b1d031e000000000000001c1c1c1c1e051e000000000000001c1c1d1d1d051f0000000000001d1d1d1e1e1e061f0000001c00001e1e1e1e1e1e091e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002a012a000000000000000000002828022b000000000000000000292929032b000000000000282929292929062a00000026282828282828282809280000232326262929292929290a290000232300232729292929290a2a1f000000002427272828282a0c2a000000000000240026262629062b00000000000000000000002a012b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001e1e021e000000000000000000001a1a021f00000000000000001414141b041f000000000000151515151b1b061e000000001515151515151a1a081d00000000000014001414141406200000000000000000001200120322)
def st_6_2 : ℕ × ℕ × ℕ × ℕ := (49, 139, 88, 0x43464603460000000000434344440447000000003d414445450548000000383d3e43434506490000000000003e4143034b0000000000000044460249000000003f4345454705480000000000444444460449000000004144454545054900000044454546464606484100004646464646460946000000454747474747064700000000000000004701480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004747470349003d434343464646460846003d3d3d3d420042420847003c3c3c3c00003c3c08483d3d3d00003d3d3d44094800000000003d3d3d3e0449000000003c3c3c3e440549000000003a3d3e434505480000000000003d3d3f034900000000003b3c3e4304490000000000000000440148)
def st_7_1 : ℕ × ℕ × ℕ × ℕ := (51, 142, 96, 0x4446024600000000000000444545034700000000004343454646054700000000414446464646064600000000000000454747034800000000000000000000000000000000000000000000000000000000000000000047014900000000000000004548024900000000000000464848034800000000000000464646034900000000000000474747034900000000004747474747054800004600004646464646084600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000049014c00000000000049494949044b000000484848484848480749464646464600000000460a46474747470000000047470a47000000000000004747470348000000000000004646480348000000000000004444470349000000000000000045480249000000000000004648480348000000000000000000460149)

def stTable : ℕ → ℕ → ℕ × ℕ × ℕ × ℕ
  | 1, 1 => st_1_1
  | 1, 2 => st_1_2
  | 1, 3 => st_1_3
  | 1, 4 => st_1_4
  | 1, 5 => st_1_5
  | 1, 6 => st_1_6
  | 1, 7 => st_1_7
  | 2, 1 => st_2_1
  | 2, 2 => st_2_2
  | 2, 3 => st_2_3
  | 2, 4 => st_2_4
  | 2, 5 => st_2_5
  | 2, 6 => st_2_6
  | 3, 1 => st_3_1
  | 3, 2 => st_3_2
  | 3, 3 => st_3_3
  | 3, 4 => st_3_4
  | 3, 5 => st_3_5
  | 4, 1 => st_4_1
  | 4, 2 => st_4_2
  | 4, 3 => st_4_3
  | 4, 4 => st_4_4
  | 5, 1 => st_5_1
  | 5, 2 => st_5_2
  | 5, 3 => st_5_3
  | 6, 1 => st_6_1
  | 6, 2 => st_6_2
  | 7, 1 => st_7_1
  | _, _ => (0, 0, 8, 0)

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_1_1_c0 : Holds (everyFrom (rowOK st_1_1 (fun m b => bell 1 m b (certified stTable 1 0))) 1 3 = true) := ⟨by decide +kernel⟩
theorem vst_1_1 : verifyStage (stTable 1 1) (fun m b => bell 1 m b (certified stTable 1 0)) = true := by
  refine verifyStage_of_rows st_1_1 (fun m b => bell 1 m b (certified stTable 1 0)) 4 rfl ?_
  have h0 : every (rowOK st_1_1 (fun m b => bell 1 m b (certified stTable 1 0))) 1 = true := every_lt_start st_1_1 (fun m b => bell 1 m b (certified stTable 1 0))
  have h1 : every (rowOK st_1_1 (fun m b => bell 1 m b (certified stTable 1 0))) 4 = true := every_append 4 h0 vst_1_1_c0.out rfl
  exact h1

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_1_2_c0 : Holds (everyFrom (rowOK st_1_2 (fun m b => bell 2 m b (certified stTable 1 1))) 1 7 = true) := ⟨by decide +kernel⟩
theorem vst_1_2 : verifyStage (stTable 1 2) (fun m b => bell 2 m b (certified stTable 1 1)) = true := by
  refine verifyStage_of_rows st_1_2 (fun m b => bell 2 m b (certified stTable 1 1)) 8 rfl ?_
  have h0 : every (rowOK st_1_2 (fun m b => bell 2 m b (certified stTable 1 1))) 1 = true := every_lt_start st_1_2 (fun m b => bell 2 m b (certified stTable 1 1))
  have h1 : every (rowOK st_1_2 (fun m b => bell 2 m b (certified stTable 1 1))) 8 = true := every_append 8 h0 vst_1_2_c0.out rfl
  exact h1

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_1_3_c0 : Holds (everyFrom (rowOK st_1_3 (fun m b => bell 3 m b (certified stTable 1 2))) 1 12 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_1_3_c1 : Holds (everyFrom (rowOK st_1_3 (fun m b => bell 3 m b (certified stTable 1 2))) 13 3 = true) := ⟨by decide +kernel⟩
theorem vst_1_3 : verifyStage (stTable 1 3) (fun m b => bell 3 m b (certified stTable 1 2)) = true := by
  refine verifyStage_of_rows st_1_3 (fun m b => bell 3 m b (certified stTable 1 2)) 16 rfl ?_
  have h0 : every (rowOK st_1_3 (fun m b => bell 3 m b (certified stTable 1 2))) 1 = true := every_lt_start st_1_3 (fun m b => bell 3 m b (certified stTable 1 2))
  have h1 : every (rowOK st_1_3 (fun m b => bell 3 m b (certified stTable 1 2))) 13 = true := every_append 13 h0 vst_1_3_c0.out rfl
  have h2 : every (rowOK st_1_3 (fun m b => bell 3 m b (certified stTable 1 2))) 16 = true := every_append 16 h1 vst_1_3_c1.out rfl
  exact h2

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_1_4_c0 : Holds (everyFrom (rowOK st_1_4 (fun m b => bell 4 m b (certified stTable 1 3))) 1 12 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_1_4_c1 : Holds (everyFrom (rowOK st_1_4 (fun m b => bell 4 m b (certified stTable 1 3))) 13 18 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_1_4_c2 : Holds (everyFrom (rowOK st_1_4 (fun m b => bell 4 m b (certified stTable 1 3))) 31 1 = true) := ⟨by decide +kernel⟩
theorem vst_1_4 : verifyStage (stTable 1 4) (fun m b => bell 4 m b (certified stTable 1 3)) = true := by
  refine verifyStage_of_rows st_1_4 (fun m b => bell 4 m b (certified stTable 1 3)) 32 rfl ?_
  have h0 : every (rowOK st_1_4 (fun m b => bell 4 m b (certified stTable 1 3))) 1 = true := every_lt_start st_1_4 (fun m b => bell 4 m b (certified stTable 1 3))
  have h1 : every (rowOK st_1_4 (fun m b => bell 4 m b (certified stTable 1 3))) 13 = true := every_append 13 h0 vst_1_4_c0.out rfl
  have h2 : every (rowOK st_1_4 (fun m b => bell 4 m b (certified stTable 1 3))) 31 = true := every_append 31 h1 vst_1_4_c1.out rfl
  have h3 : every (rowOK st_1_4 (fun m b => bell 4 m b (certified stTable 1 3))) 32 = true := every_append 32 h2 vst_1_4_c2.out rfl
  exact h3

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_1_5_c0 : Holds (everyFrom (rowOK st_1_5 (fun m b => bell 5 m b (certified stTable 1 4))) 1 12 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_1_5_c1 : Holds (everyFrom (rowOK st_1_5 (fun m b => bell 5 m b (certified stTable 1 4))) 13 14 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_1_5_c2 : Holds (everyFrom (rowOK st_1_5 (fun m b => bell 5 m b (certified stTable 1 4))) 27 20 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_1_5_c3 : Holds (everyFrom (rowOK st_1_5 (fun m b => bell 5 m b (certified stTable 1 4))) 47 15 = true) := ⟨by decide +kernel⟩
theorem vst_1_5 : verifyStage (stTable 1 5) (fun m b => bell 5 m b (certified stTable 1 4)) = true := by
  refine verifyStage_of_rows st_1_5 (fun m b => bell 5 m b (certified stTable 1 4)) 62 rfl ?_
  have h0 : every (rowOK st_1_5 (fun m b => bell 5 m b (certified stTable 1 4))) 1 = true := every_lt_start st_1_5 (fun m b => bell 5 m b (certified stTable 1 4))
  have h1 : every (rowOK st_1_5 (fun m b => bell 5 m b (certified stTable 1 4))) 13 = true := every_append 13 h0 vst_1_5_c0.out rfl
  have h2 : every (rowOK st_1_5 (fun m b => bell 5 m b (certified stTable 1 4))) 27 = true := every_append 27 h1 vst_1_5_c1.out rfl
  have h3 : every (rowOK st_1_5 (fun m b => bell 5 m b (certified stTable 1 4))) 47 = true := every_append 47 h2 vst_1_5_c2.out rfl
  have h4 : every (rowOK st_1_5 (fun m b => bell 5 m b (certified stTable 1 4))) 62 = true := every_append 62 h3 vst_1_5_c3.out rfl
  exact h4

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_1_6_c0 : Holds (everyFrom (rowOK st_1_6 (fun m b => bell 6 m b (certified stTable 1 5))) 1 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_1_6_c1 : Holds (everyFrom (rowOK st_1_6 (fun m b => bell 6 m b (certified stTable 1 5))) 25 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_1_6_c2 : Holds (everyFrom (rowOK st_1_6 (fun m b => bell 6 m b (certified stTable 1 5))) 49 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_1_6_c3 : Holds (everyFrom (rowOK st_1_6 (fun m b => bell 6 m b (certified stTable 1 5))) 73 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_1_6_c4 : Holds (everyFrom (rowOK st_1_6 (fun m b => bell 6 m b (certified stTable 1 5))) 97 4 = true) := ⟨by decide +kernel⟩
theorem vst_1_6 : verifyStage (stTable 1 6) (fun m b => bell 6 m b (certified stTable 1 5)) = true := by
  refine verifyStage_of_rows st_1_6 (fun m b => bell 6 m b (certified stTable 1 5)) 101 rfl ?_
  have h0 : every (rowOK st_1_6 (fun m b => bell 6 m b (certified stTable 1 5))) 1 = true := every_lt_start st_1_6 (fun m b => bell 6 m b (certified stTable 1 5))
  have h1 : every (rowOK st_1_6 (fun m b => bell 6 m b (certified stTable 1 5))) 25 = true := every_append 25 h0 vst_1_6_c0.out rfl
  have h2 : every (rowOK st_1_6 (fun m b => bell 6 m b (certified stTable 1 5))) 49 = true := every_append 49 h1 vst_1_6_c1.out rfl
  have h3 : every (rowOK st_1_6 (fun m b => bell 6 m b (certified stTable 1 5))) 73 = true := every_append 73 h2 vst_1_6_c2.out rfl
  have h4 : every (rowOK st_1_6 (fun m b => bell 6 m b (certified stTable 1 5))) 97 = true := every_append 97 h3 vst_1_6_c3.out rfl
  have h5 : every (rowOK st_1_6 (fun m b => bell 6 m b (certified stTable 1 5))) 101 = true := every_append 101 h4 vst_1_6_c4.out rfl
  exact h5

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_1_7_c0 : Holds (everyFrom (rowOK st_1_7 (fun m b => bellExact 7 m b (certified stTable 1 6))) 27 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_1_7_c1 : Holds (everyFrom (rowOK st_1_7 (fun m b => bellExact 7 m b (certified stTable 1 6))) 51 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_1_7_c2 : Holds (everyFrom (rowOK st_1_7 (fun m b => bellExact 7 m b (certified stTable 1 6))) 75 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_1_7_c3 : Holds (everyFrom (rowOK st_1_7 (fun m b => bellExact 7 m b (certified stTable 1 6))) 99 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_1_7_c4 : Holds (everyFrom (rowOK st_1_7 (fun m b => bellExact 7 m b (certified stTable 1 6))) 123 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_1_7_c5 : Holds (everyFrom (rowOK st_1_7 (fun m b => bellExact 7 m b (certified stTable 1 6))) 147 12 = true) := ⟨by decide +kernel⟩
theorem vst_1_7 : verifyStage (stTable 1 7) (fun m b => bellExact 7 m b (certified stTable 1 6)) = true := by
  refine verifyStage_of_rows st_1_7 (fun m b => bellExact 7 m b (certified stTable 1 6)) 159 rfl ?_
  have h0 : every (rowOK st_1_7 (fun m b => bellExact 7 m b (certified stTable 1 6))) 27 = true := every_lt_start st_1_7 (fun m b => bellExact 7 m b (certified stTable 1 6))
  have h1 : every (rowOK st_1_7 (fun m b => bellExact 7 m b (certified stTable 1 6))) 51 = true := every_append 51 h0 vst_1_7_c0.out rfl
  have h2 : every (rowOK st_1_7 (fun m b => bellExact 7 m b (certified stTable 1 6))) 75 = true := every_append 75 h1 vst_1_7_c1.out rfl
  have h3 : every (rowOK st_1_7 (fun m b => bellExact 7 m b (certified stTable 1 6))) 99 = true := every_append 99 h2 vst_1_7_c2.out rfl
  have h4 : every (rowOK st_1_7 (fun m b => bellExact 7 m b (certified stTable 1 6))) 123 = true := every_append 123 h3 vst_1_7_c3.out rfl
  have h5 : every (rowOK st_1_7 (fun m b => bellExact 7 m b (certified stTable 1 6))) 147 = true := every_append 147 h4 vst_1_7_c4.out rfl
  have h6 : every (rowOK st_1_7 (fun m b => bellExact 7 m b (certified stTable 1 6))) 159 = true := every_append 159 h5 vst_1_7_c5.out rfl
  exact h6

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_2_1_c0 : Holds (everyFrom (rowOK st_2_1 (fun m b => bell 2 m b (certified stTable 2 0))) 1 7 = true) := ⟨by decide +kernel⟩
theorem vst_2_1 : verifyStage (stTable 2 1) (fun m b => bell 2 m b (certified stTable 2 0)) = true := by
  refine verifyStage_of_rows st_2_1 (fun m b => bell 2 m b (certified stTable 2 0)) 8 rfl ?_
  have h0 : every (rowOK st_2_1 (fun m b => bell 2 m b (certified stTable 2 0))) 1 = true := every_lt_start st_2_1 (fun m b => bell 2 m b (certified stTable 2 0))
  have h1 : every (rowOK st_2_1 (fun m b => bell 2 m b (certified stTable 2 0))) 8 = true := every_append 8 h0 vst_2_1_c0.out rfl
  exact h1

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_2_2_c0 : Holds (everyFrom (rowOK st_2_2 (fun m b => bell 3 m b (certified stTable 2 1))) 1 15 = true) := ⟨by decide +kernel⟩
theorem vst_2_2 : verifyStage (stTable 2 2) (fun m b => bell 3 m b (certified stTable 2 1)) = true := by
  refine verifyStage_of_rows st_2_2 (fun m b => bell 3 m b (certified stTable 2 1)) 16 rfl ?_
  have h0 : every (rowOK st_2_2 (fun m b => bell 3 m b (certified stTable 2 1))) 1 = true := every_lt_start st_2_2 (fun m b => bell 3 m b (certified stTable 2 1))
  have h1 : every (rowOK st_2_2 (fun m b => bell 3 m b (certified stTable 2 1))) 16 = true := every_append 16 h0 vst_2_2_c0.out rfl
  exact h1

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_2_3_c0 : Holds (everyFrom (rowOK st_2_3 (fun m b => bell 4 m b (certified stTable 2 2))) 1 16 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_2_3_c1 : Holds (everyFrom (rowOK st_2_3 (fun m b => bell 4 m b (certified stTable 2 2))) 17 15 = true) := ⟨by decide +kernel⟩
theorem vst_2_3 : verifyStage (stTable 2 3) (fun m b => bell 4 m b (certified stTable 2 2)) = true := by
  refine verifyStage_of_rows st_2_3 (fun m b => bell 4 m b (certified stTable 2 2)) 32 rfl ?_
  have h0 : every (rowOK st_2_3 (fun m b => bell 4 m b (certified stTable 2 2))) 1 = true := every_lt_start st_2_3 (fun m b => bell 4 m b (certified stTable 2 2))
  have h1 : every (rowOK st_2_3 (fun m b => bell 4 m b (certified stTable 2 2))) 17 = true := every_append 17 h0 vst_2_3_c0.out rfl
  have h2 : every (rowOK st_2_3 (fun m b => bell 4 m b (certified stTable 2 2))) 32 = true := every_append 32 h1 vst_2_3_c1.out rfl
  exact h2

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_2_4_c0 : Holds (everyFrom (rowOK st_2_4 (fun m b => bell 5 m b (certified stTable 2 3))) 1 16 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_2_4_c1 : Holds (everyFrom (rowOK st_2_4 (fun m b => bell 5 m b (certified stTable 2 3))) 17 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_2_4_c2 : Holds (everyFrom (rowOK st_2_4 (fun m b => bell 5 m b (certified stTable 2 3))) 41 17 = true) := ⟨by decide +kernel⟩
theorem vst_2_4 : verifyStage (stTable 2 4) (fun m b => bell 5 m b (certified stTable 2 3)) = true := by
  refine verifyStage_of_rows st_2_4 (fun m b => bell 5 m b (certified stTable 2 3)) 58 rfl ?_
  have h0 : every (rowOK st_2_4 (fun m b => bell 5 m b (certified stTable 2 3))) 1 = true := every_lt_start st_2_4 (fun m b => bell 5 m b (certified stTable 2 3))
  have h1 : every (rowOK st_2_4 (fun m b => bell 5 m b (certified stTable 2 3))) 17 = true := every_append 17 h0 vst_2_4_c0.out rfl
  have h2 : every (rowOK st_2_4 (fun m b => bell 5 m b (certified stTable 2 3))) 41 = true := every_append 41 h1 vst_2_4_c1.out rfl
  have h3 : every (rowOK st_2_4 (fun m b => bell 5 m b (certified stTable 2 3))) 58 = true := every_append 58 h2 vst_2_4_c2.out rfl
  exact h3

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_2_5_c0 : Holds (everyFrom (rowOK st_2_5 (fun m b => bell 6 m b (certified stTable 2 4))) 5 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_2_5_c1 : Holds (everyFrom (rowOK st_2_5 (fun m b => bell 6 m b (certified stTable 2 4))) 29 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_2_5_c2 : Holds (everyFrom (rowOK st_2_5 (fun m b => bell 6 m b (certified stTable 2 4))) 53 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_2_5_c3 : Holds (everyFrom (rowOK st_2_5 (fun m b => bell 6 m b (certified stTable 2 4))) 77 11 = true) := ⟨by decide +kernel⟩
theorem vst_2_5 : verifyStage (stTable 2 5) (fun m b => bell 6 m b (certified stTable 2 4)) = true := by
  refine verifyStage_of_rows st_2_5 (fun m b => bell 6 m b (certified stTable 2 4)) 88 rfl ?_
  have h0 : every (rowOK st_2_5 (fun m b => bell 6 m b (certified stTable 2 4))) 5 = true := every_lt_start st_2_5 (fun m b => bell 6 m b (certified stTable 2 4))
  have h1 : every (rowOK st_2_5 (fun m b => bell 6 m b (certified stTable 2 4))) 29 = true := every_append 29 h0 vst_2_5_c0.out rfl
  have h2 : every (rowOK st_2_5 (fun m b => bell 6 m b (certified stTable 2 4))) 53 = true := every_append 53 h1 vst_2_5_c1.out rfl
  have h3 : every (rowOK st_2_5 (fun m b => bell 6 m b (certified stTable 2 4))) 77 = true := every_append 77 h2 vst_2_5_c2.out rfl
  have h4 : every (rowOK st_2_5 (fun m b => bell 6 m b (certified stTable 2 4))) 88 = true := every_append 88 h3 vst_2_5_c3.out rfl
  exact h4

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_2_6_c0 : Holds (everyFrom (rowOK st_2_6 (fun m b => bellExact 7 m b (certified stTable 2 5))) 46 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_2_6_c1 : Holds (everyFrom (rowOK st_2_6 (fun m b => bellExact 7 m b (certified stTable 2 5))) 70 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_2_6_c2 : Holds (everyFrom (rowOK st_2_6 (fun m b => bellExact 7 m b (certified stTable 2 5))) 94 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_2_6_c3 : Holds (everyFrom (rowOK st_2_6 (fun m b => bellExact 7 m b (certified stTable 2 5))) 118 15 = true) := ⟨by decide +kernel⟩
theorem vst_2_6 : verifyStage (stTable 2 6) (fun m b => bellExact 7 m b (certified stTable 2 5)) = true := by
  refine verifyStage_of_rows st_2_6 (fun m b => bellExact 7 m b (certified stTable 2 5)) 133 rfl ?_
  have h0 : every (rowOK st_2_6 (fun m b => bellExact 7 m b (certified stTable 2 5))) 46 = true := every_lt_start st_2_6 (fun m b => bellExact 7 m b (certified stTable 2 5))
  have h1 : every (rowOK st_2_6 (fun m b => bellExact 7 m b (certified stTable 2 5))) 70 = true := every_append 70 h0 vst_2_6_c0.out rfl
  have h2 : every (rowOK st_2_6 (fun m b => bellExact 7 m b (certified stTable 2 5))) 94 = true := every_append 94 h1 vst_2_6_c1.out rfl
  have h3 : every (rowOK st_2_6 (fun m b => bellExact 7 m b (certified stTable 2 5))) 118 = true := every_append 118 h2 vst_2_6_c2.out rfl
  have h4 : every (rowOK st_2_6 (fun m b => bellExact 7 m b (certified stTable 2 5))) 133 = true := every_append 133 h3 vst_2_6_c3.out rfl
  exact h4

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_3_1_c0 : Holds (everyFrom (rowOK st_3_1 (fun m b => bell 3 m b (certified stTable 3 0))) 1 10 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_3_1_c1 : Holds (everyFrom (rowOK st_3_1 (fun m b => bell 3 m b (certified stTable 3 0))) 11 5 = true) := ⟨by decide +kernel⟩
theorem vst_3_1 : verifyStage (stTable 3 1) (fun m b => bell 3 m b (certified stTable 3 0)) = true := by
  refine verifyStage_of_rows st_3_1 (fun m b => bell 3 m b (certified stTable 3 0)) 16 rfl ?_
  have h0 : every (rowOK st_3_1 (fun m b => bell 3 m b (certified stTable 3 0))) 1 = true := every_lt_start st_3_1 (fun m b => bell 3 m b (certified stTable 3 0))
  have h1 : every (rowOK st_3_1 (fun m b => bell 3 m b (certified stTable 3 0))) 11 = true := every_append 11 h0 vst_3_1_c0.out rfl
  have h2 : every (rowOK st_3_1 (fun m b => bell 3 m b (certified stTable 3 0))) 16 = true := every_append 16 h1 vst_3_1_c1.out rfl
  exact h2

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_3_2_c0 : Holds (everyFrom (rowOK st_3_2 (fun m b => bell 4 m b (certified stTable 3 1))) 1 9 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_3_2_c1 : Holds (everyFrom (rowOK st_3_2 (fun m b => bell 4 m b (certified stTable 3 1))) 10 18 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_3_2_c2 : Holds (everyFrom (rowOK st_3_2 (fun m b => bell 4 m b (certified stTable 3 1))) 28 4 = true) := ⟨by decide +kernel⟩
theorem vst_3_2 : verifyStage (stTable 3 2) (fun m b => bell 4 m b (certified stTable 3 1)) = true := by
  refine verifyStage_of_rows st_3_2 (fun m b => bell 4 m b (certified stTable 3 1)) 32 rfl ?_
  have h0 : every (rowOK st_3_2 (fun m b => bell 4 m b (certified stTable 3 1))) 1 = true := every_lt_start st_3_2 (fun m b => bell 4 m b (certified stTable 3 1))
  have h1 : every (rowOK st_3_2 (fun m b => bell 4 m b (certified stTable 3 1))) 10 = true := every_append 10 h0 vst_3_2_c0.out rfl
  have h2 : every (rowOK st_3_2 (fun m b => bell 4 m b (certified stTable 3 1))) 28 = true := every_append 28 h1 vst_3_2_c1.out rfl
  have h3 : every (rowOK st_3_2 (fun m b => bell 4 m b (certified stTable 3 1))) 32 = true := every_append 32 h2 vst_3_2_c2.out rfl
  exact h3

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_3_3_c0 : Holds (everyFrom (rowOK st_3_3 (fun m b => bell 5 m b (certified stTable 3 2))) 1 10 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_3_3_c1 : Holds (everyFrom (rowOK st_3_3 (fun m b => bell 5 m b (certified stTable 3 2))) 11 17 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_3_3_c2 : Holds (everyFrom (rowOK st_3_3 (fun m b => bell 5 m b (certified stTable 3 2))) 28 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_3_3_c3 : Holds (everyFrom (rowOK st_3_3 (fun m b => bell 5 m b (certified stTable 3 2))) 52 9 = true) := ⟨by decide +kernel⟩
theorem vst_3_3 : verifyStage (stTable 3 3) (fun m b => bell 5 m b (certified stTable 3 2)) = true := by
  refine verifyStage_of_rows st_3_3 (fun m b => bell 5 m b (certified stTable 3 2)) 61 rfl ?_
  have h0 : every (rowOK st_3_3 (fun m b => bell 5 m b (certified stTable 3 2))) 1 = true := every_lt_start st_3_3 (fun m b => bell 5 m b (certified stTable 3 2))
  have h1 : every (rowOK st_3_3 (fun m b => bell 5 m b (certified stTable 3 2))) 11 = true := every_append 11 h0 vst_3_3_c0.out rfl
  have h2 : every (rowOK st_3_3 (fun m b => bell 5 m b (certified stTable 3 2))) 28 = true := every_append 28 h1 vst_3_3_c1.out rfl
  have h3 : every (rowOK st_3_3 (fun m b => bell 5 m b (certified stTable 3 2))) 52 = true := every_append 52 h2 vst_3_3_c2.out rfl
  have h4 : every (rowOK st_3_3 (fun m b => bell 5 m b (certified stTable 3 2))) 61 = true := every_append 61 h3 vst_3_3_c3.out rfl
  exact h4

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_3_4_c0 : Holds (everyFrom (rowOK st_3_4 (fun m b => bell 6 m b (certified stTable 3 3))) 9 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_3_4_c1 : Holds (everyFrom (rowOK st_3_4 (fun m b => bell 6 m b (certified stTable 3 3))) 33 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_3_4_c2 : Holds (everyFrom (rowOK st_3_4 (fun m b => bell 6 m b (certified stTable 3 3))) 57 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_3_4_c3 : Holds (everyFrom (rowOK st_3_4 (fun m b => bell 6 m b (certified stTable 3 3))) 81 18 = true) := ⟨by decide +kernel⟩
theorem vst_3_4 : verifyStage (stTable 3 4) (fun m b => bell 6 m b (certified stTable 3 3)) = true := by
  refine verifyStage_of_rows st_3_4 (fun m b => bell 6 m b (certified stTable 3 3)) 99 rfl ?_
  have h0 : every (rowOK st_3_4 (fun m b => bell 6 m b (certified stTable 3 3))) 9 = true := every_lt_start st_3_4 (fun m b => bell 6 m b (certified stTable 3 3))
  have h1 : every (rowOK st_3_4 (fun m b => bell 6 m b (certified stTable 3 3))) 33 = true := every_append 33 h0 vst_3_4_c0.out rfl
  have h2 : every (rowOK st_3_4 (fun m b => bell 6 m b (certified stTable 3 3))) 57 = true := every_append 57 h1 vst_3_4_c1.out rfl
  have h3 : every (rowOK st_3_4 (fun m b => bell 6 m b (certified stTable 3 3))) 81 = true := every_append 81 h2 vst_3_4_c2.out rfl
  have h4 : every (rowOK st_3_4 (fun m b => bell 6 m b (certified stTable 3 3))) 99 = true := every_append 99 h3 vst_3_4_c3.out rfl
  exact h4

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_3_5_c0 : Holds (everyFrom (rowOK st_3_5 (fun m b => bellExact 7 m b (certified stTable 3 4))) 50 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_3_5_c1 : Holds (everyFrom (rowOK st_3_5 (fun m b => bellExact 7 m b (certified stTable 3 4))) 74 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_3_5_c2 : Holds (everyFrom (rowOK st_3_5 (fun m b => bellExact 7 m b (certified stTable 3 4))) 98 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_3_5_c3 : Holds (everyFrom (rowOK st_3_5 (fun m b => bellExact 7 m b (certified stTable 3 4))) 122 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_3_5_c4 : Holds (everyFrom (rowOK st_3_5 (fun m b => bellExact 7 m b (certified stTable 3 4))) 146 3 = true) := ⟨by decide +kernel⟩
theorem vst_3_5 : verifyStage (stTable 3 5) (fun m b => bellExact 7 m b (certified stTable 3 4)) = true := by
  refine verifyStage_of_rows st_3_5 (fun m b => bellExact 7 m b (certified stTable 3 4)) 149 rfl ?_
  have h0 : every (rowOK st_3_5 (fun m b => bellExact 7 m b (certified stTable 3 4))) 50 = true := every_lt_start st_3_5 (fun m b => bellExact 7 m b (certified stTable 3 4))
  have h1 : every (rowOK st_3_5 (fun m b => bellExact 7 m b (certified stTable 3 4))) 74 = true := every_append 74 h0 vst_3_5_c0.out rfl
  have h2 : every (rowOK st_3_5 (fun m b => bellExact 7 m b (certified stTable 3 4))) 98 = true := every_append 98 h1 vst_3_5_c1.out rfl
  have h3 : every (rowOK st_3_5 (fun m b => bellExact 7 m b (certified stTable 3 4))) 122 = true := every_append 122 h2 vst_3_5_c2.out rfl
  have h4 : every (rowOK st_3_5 (fun m b => bellExact 7 m b (certified stTable 3 4))) 146 = true := every_append 146 h3 vst_3_5_c3.out rfl
  have h5 : every (rowOK st_3_5 (fun m b => bellExact 7 m b (certified stTable 3 4))) 149 = true := every_append 149 h4 vst_3_5_c4.out rfl
  exact h5

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_4_1_c0 : Holds (everyFrom (rowOK st_4_1 (fun m b => bell 4 m b (certified stTable 4 0))) 1 12 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_4_1_c1 : Holds (everyFrom (rowOK st_4_1 (fun m b => bell 4 m b (certified stTable 4 0))) 13 18 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_4_1_c2 : Holds (everyFrom (rowOK st_4_1 (fun m b => bell 4 m b (certified stTable 4 0))) 31 1 = true) := ⟨by decide +kernel⟩
theorem vst_4_1 : verifyStage (stTable 4 1) (fun m b => bell 4 m b (certified stTable 4 0)) = true := by
  refine verifyStage_of_rows st_4_1 (fun m b => bell 4 m b (certified stTable 4 0)) 32 rfl ?_
  have h0 : every (rowOK st_4_1 (fun m b => bell 4 m b (certified stTable 4 0))) 1 = true := every_lt_start st_4_1 (fun m b => bell 4 m b (certified stTable 4 0))
  have h1 : every (rowOK st_4_1 (fun m b => bell 4 m b (certified stTable 4 0))) 13 = true := every_append 13 h0 vst_4_1_c0.out rfl
  have h2 : every (rowOK st_4_1 (fun m b => bell 4 m b (certified stTable 4 0))) 31 = true := every_append 31 h1 vst_4_1_c1.out rfl
  have h3 : every (rowOK st_4_1 (fun m b => bell 4 m b (certified stTable 4 0))) 32 = true := every_append 32 h2 vst_4_1_c2.out rfl
  exact h3

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_4_2_c0 : Holds (everyFrom (rowOK st_4_2 (fun m b => bell 5 m b (certified stTable 4 1))) 1 17 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_4_2_c1 : Holds (everyFrom (rowOK st_4_2 (fun m b => bell 5 m b (certified stTable 4 1))) 18 21 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_4_2_c2 : Holds (everyFrom (rowOK st_4_2 (fun m b => bell 5 m b (certified stTable 4 1))) 39 21 = true) := ⟨by decide +kernel⟩
theorem vst_4_2 : verifyStage (stTable 4 2) (fun m b => bell 5 m b (certified stTable 4 1)) = true := by
  refine verifyStage_of_rows st_4_2 (fun m b => bell 5 m b (certified stTable 4 1)) 60 rfl ?_
  have h0 : every (rowOK st_4_2 (fun m b => bell 5 m b (certified stTable 4 1))) 1 = true := every_lt_start st_4_2 (fun m b => bell 5 m b (certified stTable 4 1))
  have h1 : every (rowOK st_4_2 (fun m b => bell 5 m b (certified stTable 4 1))) 18 = true := every_append 18 h0 vst_4_2_c0.out rfl
  have h2 : every (rowOK st_4_2 (fun m b => bell 5 m b (certified stTable 4 1))) 39 = true := every_append 39 h1 vst_4_2_c1.out rfl
  have h3 : every (rowOK st_4_2 (fun m b => bell 5 m b (certified stTable 4 1))) 60 = true := every_append 60 h2 vst_4_2_c2.out rfl
  exact h3

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_4_3_c0 : Holds (everyFrom (rowOK st_4_3 (fun m b => bell 6 m b (certified stTable 4 2))) 7 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_4_3_c1 : Holds (everyFrom (rowOK st_4_3 (fun m b => bell 6 m b (certified stTable 4 2))) 31 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_4_3_c2 : Holds (everyFrom (rowOK st_4_3 (fun m b => bell 6 m b (certified stTable 4 2))) 55 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_4_3_c3 : Holds (everyFrom (rowOK st_4_3 (fun m b => bell 6 m b (certified stTable 4 2))) 79 12 = true) := ⟨by decide +kernel⟩
theorem vst_4_3 : verifyStage (stTable 4 3) (fun m b => bell 6 m b (certified stTable 4 2)) = true := by
  refine verifyStage_of_rows st_4_3 (fun m b => bell 6 m b (certified stTable 4 2)) 91 rfl ?_
  have h0 : every (rowOK st_4_3 (fun m b => bell 6 m b (certified stTable 4 2))) 7 = true := every_lt_start st_4_3 (fun m b => bell 6 m b (certified stTable 4 2))
  have h1 : every (rowOK st_4_3 (fun m b => bell 6 m b (certified stTable 4 2))) 31 = true := every_append 31 h0 vst_4_3_c0.out rfl
  have h2 : every (rowOK st_4_3 (fun m b => bell 6 m b (certified stTable 4 2))) 55 = true := every_append 55 h1 vst_4_3_c1.out rfl
  have h3 : every (rowOK st_4_3 (fun m b => bell 6 m b (certified stTable 4 2))) 79 = true := every_append 79 h2 vst_4_3_c2.out rfl
  have h4 : every (rowOK st_4_3 (fun m b => bell 6 m b (certified stTable 4 2))) 91 = true := every_append 91 h3 vst_4_3_c3.out rfl
  exact h4

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_4_4_c0 : Holds (everyFrom (rowOK st_4_4 (fun m b => bellExact 7 m b (certified stTable 4 3))) 49 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_4_4_c1 : Holds (everyFrom (rowOK st_4_4 (fun m b => bellExact 7 m b (certified stTable 4 3))) 73 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_4_4_c2 : Holds (everyFrom (rowOK st_4_4 (fun m b => bellExact 7 m b (certified stTable 4 3))) 97 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_4_4_c3 : Holds (everyFrom (rowOK st_4_4 (fun m b => bellExact 7 m b (certified stTable 4 3))) 121 15 = true) := ⟨by decide +kernel⟩
theorem vst_4_4 : verifyStage (stTable 4 4) (fun m b => bellExact 7 m b (certified stTable 4 3)) = true := by
  refine verifyStage_of_rows st_4_4 (fun m b => bellExact 7 m b (certified stTable 4 3)) 136 rfl ?_
  have h0 : every (rowOK st_4_4 (fun m b => bellExact 7 m b (certified stTable 4 3))) 49 = true := every_lt_start st_4_4 (fun m b => bellExact 7 m b (certified stTable 4 3))
  have h1 : every (rowOK st_4_4 (fun m b => bellExact 7 m b (certified stTable 4 3))) 73 = true := every_append 73 h0 vst_4_4_c0.out rfl
  have h2 : every (rowOK st_4_4 (fun m b => bellExact 7 m b (certified stTable 4 3))) 97 = true := every_append 97 h1 vst_4_4_c1.out rfl
  have h3 : every (rowOK st_4_4 (fun m b => bellExact 7 m b (certified stTable 4 3))) 121 = true := every_append 121 h2 vst_4_4_c2.out rfl
  have h4 : every (rowOK st_4_4 (fun m b => bellExact 7 m b (certified stTable 4 3))) 136 = true := every_append 136 h3 vst_4_4_c3.out rfl
  exact h4

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_5_1_c0 : Holds (everyFrom (rowOK st_5_1 (fun m b => bell 5 m b (certified stTable 5 0))) 1 11 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_5_1_c1 : Holds (everyFrom (rowOK st_5_1 (fun m b => bell 5 m b (certified stTable 5 0))) 12 18 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_5_1_c2 : Holds (everyFrom (rowOK st_5_1 (fun m b => bell 5 m b (certified stTable 5 0))) 30 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_5_1_c3 : Holds (everyFrom (rowOK st_5_1 (fun m b => bell 5 m b (certified stTable 5 0))) 54 7 = true) := ⟨by decide +kernel⟩
theorem vst_5_1 : verifyStage (stTable 5 1) (fun m b => bell 5 m b (certified stTable 5 0)) = true := by
  refine verifyStage_of_rows st_5_1 (fun m b => bell 5 m b (certified stTable 5 0)) 61 rfl ?_
  have h0 : every (rowOK st_5_1 (fun m b => bell 5 m b (certified stTable 5 0))) 1 = true := every_lt_start st_5_1 (fun m b => bell 5 m b (certified stTable 5 0))
  have h1 : every (rowOK st_5_1 (fun m b => bell 5 m b (certified stTable 5 0))) 12 = true := every_append 12 h0 vst_5_1_c0.out rfl
  have h2 : every (rowOK st_5_1 (fun m b => bell 5 m b (certified stTable 5 0))) 30 = true := every_append 30 h1 vst_5_1_c1.out rfl
  have h3 : every (rowOK st_5_1 (fun m b => bell 5 m b (certified stTable 5 0))) 54 = true := every_append 54 h2 vst_5_1_c2.out rfl
  have h4 : every (rowOK st_5_1 (fun m b => bell 5 m b (certified stTable 5 0))) 61 = true := every_append 61 h3 vst_5_1_c3.out rfl
  exact h4

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_5_2_c0 : Holds (everyFrom (rowOK st_5_2 (fun m b => bell 6 m b (certified stTable 5 1))) 10 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_5_2_c1 : Holds (everyFrom (rowOK st_5_2 (fun m b => bell 6 m b (certified stTable 5 1))) 34 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_5_2_c2 : Holds (everyFrom (rowOK st_5_2 (fun m b => bell 6 m b (certified stTable 5 1))) 58 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_5_2_c3 : Holds (everyFrom (rowOK st_5_2 (fun m b => bell 6 m b (certified stTable 5 1))) 82 13 = true) := ⟨by decide +kernel⟩
theorem vst_5_2 : verifyStage (stTable 5 2) (fun m b => bell 6 m b (certified stTable 5 1)) = true := by
  refine verifyStage_of_rows st_5_2 (fun m b => bell 6 m b (certified stTable 5 1)) 95 rfl ?_
  have h0 : every (rowOK st_5_2 (fun m b => bell 6 m b (certified stTable 5 1))) 10 = true := every_lt_start st_5_2 (fun m b => bell 6 m b (certified stTable 5 1))
  have h1 : every (rowOK st_5_2 (fun m b => bell 6 m b (certified stTable 5 1))) 34 = true := every_append 34 h0 vst_5_2_c0.out rfl
  have h2 : every (rowOK st_5_2 (fun m b => bell 6 m b (certified stTable 5 1))) 58 = true := every_append 58 h1 vst_5_2_c1.out rfl
  have h3 : every (rowOK st_5_2 (fun m b => bell 6 m b (certified stTable 5 1))) 82 = true := every_append 82 h2 vst_5_2_c2.out rfl
  have h4 : every (rowOK st_5_2 (fun m b => bell 6 m b (certified stTable 5 1))) 95 = true := every_append 95 h3 vst_5_2_c3.out rfl
  exact h4

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_5_3_c0 : Holds (everyFrom (rowOK st_5_3 (fun m b => bellExact 7 m b (certified stTable 5 2))) 52 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_5_3_c1 : Holds (everyFrom (rowOK st_5_3 (fun m b => bellExact 7 m b (certified stTable 5 2))) 76 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_5_3_c2 : Holds (everyFrom (rowOK st_5_3 (fun m b => bellExact 7 m b (certified stTable 5 2))) 100 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_5_3_c3 : Holds (everyFrom (rowOK st_5_3 (fun m b => bellExact 7 m b (certified stTable 5 2))) 124 17 = true) := ⟨by decide +kernel⟩
theorem vst_5_3 : verifyStage (stTable 5 3) (fun m b => bellExact 7 m b (certified stTable 5 2)) = true := by
  refine verifyStage_of_rows st_5_3 (fun m b => bellExact 7 m b (certified stTable 5 2)) 141 rfl ?_
  have h0 : every (rowOK st_5_3 (fun m b => bellExact 7 m b (certified stTable 5 2))) 52 = true := every_lt_start st_5_3 (fun m b => bellExact 7 m b (certified stTable 5 2))
  have h1 : every (rowOK st_5_3 (fun m b => bellExact 7 m b (certified stTable 5 2))) 76 = true := every_append 76 h0 vst_5_3_c0.out rfl
  have h2 : every (rowOK st_5_3 (fun m b => bellExact 7 m b (certified stTable 5 2))) 100 = true := every_append 100 h1 vst_5_3_c1.out rfl
  have h3 : every (rowOK st_5_3 (fun m b => bellExact 7 m b (certified stTable 5 2))) 124 = true := every_append 124 h2 vst_5_3_c2.out rfl
  have h4 : every (rowOK st_5_3 (fun m b => bellExact 7 m b (certified stTable 5 2))) 141 = true := every_append 141 h3 vst_5_3_c3.out rfl
  exact h4

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_6_1_c0 : Holds (everyFrom (rowOK st_6_1 (fun m b => bell 6 m b (certified stTable 6 0))) 8 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_6_1_c1 : Holds (everyFrom (rowOK st_6_1 (fun m b => bell 6 m b (certified stTable 6 0))) 32 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_6_1_c2 : Holds (everyFrom (rowOK st_6_1 (fun m b => bell 6 m b (certified stTable 6 0))) 56 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_6_1_c3 : Holds (everyFrom (rowOK st_6_1 (fun m b => bell 6 m b (certified stTable 6 0))) 80 15 = true) := ⟨by decide +kernel⟩
theorem vst_6_1 : verifyStage (stTable 6 1) (fun m b => bell 6 m b (certified stTable 6 0)) = true := by
  refine verifyStage_of_rows st_6_1 (fun m b => bell 6 m b (certified stTable 6 0)) 95 rfl ?_
  have h0 : every (rowOK st_6_1 (fun m b => bell 6 m b (certified stTable 6 0))) 8 = true := every_lt_start st_6_1 (fun m b => bell 6 m b (certified stTable 6 0))
  have h1 : every (rowOK st_6_1 (fun m b => bell 6 m b (certified stTable 6 0))) 32 = true := every_append 32 h0 vst_6_1_c0.out rfl
  have h2 : every (rowOK st_6_1 (fun m b => bell 6 m b (certified stTable 6 0))) 56 = true := every_append 56 h1 vst_6_1_c1.out rfl
  have h3 : every (rowOK st_6_1 (fun m b => bell 6 m b (certified stTable 6 0))) 80 = true := every_append 80 h2 vst_6_1_c2.out rfl
  have h4 : every (rowOK st_6_1 (fun m b => bell 6 m b (certified stTable 6 0))) 95 = true := every_append 95 h3 vst_6_1_c3.out rfl
  exact h4

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_6_2_c0 : Holds (everyFrom (rowOK st_6_2 (fun m b => bellExact 7 m b (certified stTable 6 1))) 49 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_6_2_c1 : Holds (everyFrom (rowOK st_6_2 (fun m b => bellExact 7 m b (certified stTable 6 1))) 73 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_6_2_c2 : Holds (everyFrom (rowOK st_6_2 (fun m b => bellExact 7 m b (certified stTable 6 1))) 97 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_6_2_c3 : Holds (everyFrom (rowOK st_6_2 (fun m b => bellExact 7 m b (certified stTable 6 1))) 121 18 = true) := ⟨by decide +kernel⟩
theorem vst_6_2 : verifyStage (stTable 6 2) (fun m b => bellExact 7 m b (certified stTable 6 1)) = true := by
  refine verifyStage_of_rows st_6_2 (fun m b => bellExact 7 m b (certified stTable 6 1)) 139 rfl ?_
  have h0 : every (rowOK st_6_2 (fun m b => bellExact 7 m b (certified stTable 6 1))) 49 = true := every_lt_start st_6_2 (fun m b => bellExact 7 m b (certified stTable 6 1))
  have h1 : every (rowOK st_6_2 (fun m b => bellExact 7 m b (certified stTable 6 1))) 73 = true := every_append 73 h0 vst_6_2_c0.out rfl
  have h2 : every (rowOK st_6_2 (fun m b => bellExact 7 m b (certified stTable 6 1))) 97 = true := every_append 97 h1 vst_6_2_c1.out rfl
  have h3 : every (rowOK st_6_2 (fun m b => bellExact 7 m b (certified stTable 6 1))) 121 = true := every_append 121 h2 vst_6_2_c2.out rfl
  have h4 : every (rowOK st_6_2 (fun m b => bellExact 7 m b (certified stTable 6 1))) 139 = true := every_append 139 h3 vst_6_2_c3.out rfl
  exact h4

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_7_1_c0 : Holds (everyFrom (rowOK st_7_1 (fun m b => bellExact 7 m b (certified stTable 7 0))) 51 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_7_1_c1 : Holds (everyFrom (rowOK st_7_1 (fun m b => bellExact 7 m b (certified stTable 7 0))) 75 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_7_1_c2 : Holds (everyFrom (rowOK st_7_1 (fun m b => bellExact 7 m b (certified stTable 7 0))) 99 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_7_1_c3 : Holds (everyFrom (rowOK st_7_1 (fun m b => bellExact 7 m b (certified stTable 7 0))) 123 19 = true) := ⟨by decide +kernel⟩
theorem vst_7_1 : verifyStage (stTable 7 1) (fun m b => bellExact 7 m b (certified stTable 7 0)) = true := by
  refine verifyStage_of_rows st_7_1 (fun m b => bellExact 7 m b (certified stTable 7 0)) 142 rfl ?_
  have h0 : every (rowOK st_7_1 (fun m b => bellExact 7 m b (certified stTable 7 0))) 51 = true := every_lt_start st_7_1 (fun m b => bellExact 7 m b (certified stTable 7 0))
  have h1 : every (rowOK st_7_1 (fun m b => bellExact 7 m b (certified stTable 7 0))) 75 = true := every_append 75 h0 vst_7_1_c0.out rfl
  have h2 : every (rowOK st_7_1 (fun m b => bellExact 7 m b (certified stTable 7 0))) 99 = true := every_append 99 h1 vst_7_1_c1.out rfl
  have h3 : every (rowOK st_7_1 (fun m b => bellExact 7 m b (certified stTable 7 0))) 123 = true := every_append 123 h2 vst_7_1_c2.out rfl
  have h4 : every (rowOK st_7_1 (fun m b => bellExact 7 m b (certified stTable 7 0))) 142 = true := every_append 142 h3 vst_7_1_c3.out rfl
  exact h4

theorem hex8_all : ∀ r, 1 ≤ r → r ≤ 7 → ∀ m b, lookup (stTable r (8 - r)) m b ≤ envExact8 r m b := by
  intro r hr1 hr7
  have h : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine certified_exact8_le stTable 1 (fun j hj => ?_) vst_1_7
    have hj' : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
    rcases hj' with rfl | rfl | rfl | rfl | rfl | rfl
    · exact vst_1_1
    · exact vst_1_2
    · exact vst_1_3
    · exact vst_1_4
    · exact vst_1_5
    · exact vst_1_6
  · refine certified_exact8_le stTable 2 (fun j hj => ?_) vst_2_6
    have hj' : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
    rcases hj' with rfl | rfl | rfl | rfl | rfl
    · exact vst_2_1
    · exact vst_2_2
    · exact vst_2_3
    · exact vst_2_4
    · exact vst_2_5
  · refine certified_exact8_le stTable 3 (fun j hj => ?_) vst_3_5
    have hj' : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases hj' with rfl | rfl | rfl | rfl
    · exact vst_3_1
    · exact vst_3_2
    · exact vst_3_3
    · exact vst_3_4
  · refine certified_exact8_le stTable 4 (fun j hj => ?_) vst_4_4
    have hj' : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases hj' with rfl | rfl | rfl
    · exact vst_4_1
    · exact vst_4_2
    · exact vst_4_3
  · refine certified_exact8_le stTable 5 (fun j hj => ?_) vst_5_3
    have hj' : j = 0 ∨ j = 1 := by omega
    rcases hj' with rfl | rfl
    · exact vst_5_1
    · exact vst_5_2
  · refine certified_exact8_le stTable 6 (fun j hj => ?_) vst_6_2
    have hj' : j = 0 := by omega
    rcases hj' with rfl
    · exact vst_6_1
  · refine certified_exact8_le stTable 7 (fun j hj => ?_) vst_7_1
    omega

def cut_143 : ℕ → ℕ
  | 1 => 219
  | 2 => 182
  | 3 => 182
  | 4 => 185
  | 5 => 187
  | 6 => 187
  | 7 => 180
  | _ => 0
def bd_143 : ℕ → ℕ
  | 1 => 21
  | 2 => 66
  | 3 => 100
  | 4 => 125
  | 5 => 137
  | 6 => 140
  | 7 => 142
  | _ => 0
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def hbd_143_chk : Holds (21 ≤ bellGap 12 219 143 (lookup st_1_7) ∧ 66 ≤ bellGap 12 182 143 (lookup st_2_6) ∧ 100 ≤ bellGap 12 182 143 (lookup st_3_5) ∧ 125 ≤ bellGap 12 185 143 (lookup st_4_4) ∧ 137 ≤ bellGap 12 187 143 (lookup st_5_3) ∧ 140 ≤ bellGap 12 187 143 (lookup st_6_2) ∧ 142 ≤ bellGap 12 180 143 (lookup st_7_1)) := ⟨by decide +kernel⟩
theorem hcut_143 : ∀ r, 1 ≤ r → r ≤ 7 → cut_143 r ≤ 512 := by
  intro r h1 h7; have h : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
theorem hbd_143 : ∀ r, 1 ≤ r → r ≤ 7 → bd_143 r ≤ bellGap (155 - 143) (cut_143 r) 143 (lookup (stTable r (8 - r))) := by
  intro r h1 h7; have h : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 := by omega
  obtain ⟨h1', h2', h3', h4', h5', h6', h7'⟩ := hbd_143_chk.out
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h1'
  · exact h2'
  · exact h3'
  · exact h4'
  · exact h5'
  · exact h6'
  · exact h7'

def cut_144 : ℕ → ℕ
  | 1 => 221
  | 2 => 182
  | 3 => 182
  | 4 => 183
  | 5 => 186
  | 6 => 186
  | 7 => 184
  | _ => 0
def bd_144 : ℕ → ℕ
  | 1 => 17
  | 2 => 62
  | 3 => 94
  | 4 => 119
  | 5 => 134
  | 6 => 136
  | 7 => 141
  | _ => 0
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def hbd_144_chk : Holds (17 ≤ bellGap 11 221 144 (lookup st_1_7) ∧ 62 ≤ bellGap 11 182 144 (lookup st_2_6) ∧ 94 ≤ bellGap 11 182 144 (lookup st_3_5) ∧ 119 ≤ bellGap 11 183 144 (lookup st_4_4) ∧ 134 ≤ bellGap 11 186 144 (lookup st_5_3) ∧ 136 ≤ bellGap 11 186 144 (lookup st_6_2) ∧ 141 ≤ bellGap 11 184 144 (lookup st_7_1)) := ⟨by decide +kernel⟩
theorem hcut_144 : ∀ r, 1 ≤ r → r ≤ 7 → cut_144 r ≤ 512 := by
  intro r h1 h7; have h : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
theorem hbd_144 : ∀ r, 1 ≤ r → r ≤ 7 → bd_144 r ≤ bellGap (155 - 144) (cut_144 r) 144 (lookup (stTable r (8 - r))) := by
  intro r h1 h7; have h : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 := by omega
  obtain ⟨h1', h2', h3', h4', h5', h6', h7'⟩ := hbd_144_chk.out
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h1'
  · exact h2'
  · exact h3'
  · exact h4'
  · exact h5'
  · exact h6'
  · exact h7'

def cut_145 : ℕ → ℕ
  | 1 => 222
  | 2 => 183
  | 3 => 184
  | 4 => 183
  | 5 => 184
  | 6 => 179
  | 7 => 184
  | _ => 0
def bd_145 : ℕ → ℕ
  | 1 => 14
  | 2 => 53
  | 3 => 80
  | 4 => 108
  | 5 => 125
  | 6 => 131
  | 7 => 141
  | _ => 0
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def hbd_145_chk : Holds (14 ≤ bellGap 10 222 145 (lookup st_1_7) ∧ 53 ≤ bellGap 10 183 145 (lookup st_2_6) ∧ 80 ≤ bellGap 10 184 145 (lookup st_3_5) ∧ 108 ≤ bellGap 10 183 145 (lookup st_4_4) ∧ 125 ≤ bellGap 10 184 145 (lookup st_5_3) ∧ 131 ≤ bellGap 10 179 145 (lookup st_6_2) ∧ 141 ≤ bellGap 10 184 145 (lookup st_7_1)) := ⟨by decide +kernel⟩
theorem hcut_145 : ∀ r, 1 ≤ r → r ≤ 7 → cut_145 r ≤ 512 := by
  intro r h1 h7; have h : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
theorem hbd_145 : ∀ r, 1 ≤ r → r ≤ 7 → bd_145 r ≤ bellGap (155 - 145) (cut_145 r) 145 (lookup (stTable r (8 - r))) := by
  intro r h1 h7; have h : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 := by omega
  obtain ⟨h1', h2', h3', h4', h5', h6', h7'⟩ := hbd_145_chk.out
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h1'
  · exact h2'
  · exact h3'
  · exact h4'
  · exact h5'
  · exact h6'
  · exact h7'

def cut_146 : ℕ → ℕ
  | 1 => 221
  | 2 => 183
  | 3 => 182
  | 4 => 183
  | 5 => 196
  | 6 => 182
  | 7 => 184
  | _ => 0
def bd_146 : ℕ → ℕ
  | 1 => 11
  | 2 => 48
  | 3 => 72
  | 4 => 102
  | 5 => 119
  | 6 => 131
  | 7 => 141
  | _ => 0
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def hbd_146_chk : Holds (11 ≤ bellGap 9 221 146 (lookup st_1_7) ∧ 48 ≤ bellGap 9 183 146 (lookup st_2_6) ∧ 72 ≤ bellGap 9 182 146 (lookup st_3_5) ∧ 102 ≤ bellGap 9 183 146 (lookup st_4_4) ∧ 119 ≤ bellGap 9 196 146 (lookup st_5_3) ∧ 131 ≤ bellGap 9 182 146 (lookup st_6_2) ∧ 141 ≤ bellGap 9 184 146 (lookup st_7_1)) := ⟨by decide +kernel⟩
theorem hcut_146 : ∀ r, 1 ≤ r → r ≤ 7 → cut_146 r ≤ 512 := by
  intro r h1 h7; have h : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
theorem hbd_146 : ∀ r, 1 ≤ r → r ≤ 7 → bd_146 r ≤ bellGap (155 - 146) (cut_146 r) 146 (lookup (stTable r (8 - r))) := by
  intro r h1 h7; have h : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 := by omega
  obtain ⟨h1', h2', h3', h4', h5', h6', h7'⟩ := hbd_146_chk.out
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h1'
  · exact h2'
  · exact h3'
  · exact h4'
  · exact h5'
  · exact h6'
  · exact h7'

def cut_147 : ℕ → ℕ
  | 1 => 205
  | 2 => 181
  | 3 => 182
  | 4 => 182
  | 5 => 196
  | 6 => 182
  | 7 => 186
  | _ => 0
def bd_147 : ℕ → ℕ
  | 1 => 9
  | 2 => 44
  | 3 => 66
  | 4 => 98
  | 5 => 117
  | 6 => 130
  | 7 => 140
  | _ => 0
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def hbd_147_chk : Holds (9 ≤ bellGap 8 205 147 (lookup st_1_7) ∧ 44 ≤ bellGap 8 181 147 (lookup st_2_6) ∧ 66 ≤ bellGap 8 182 147 (lookup st_3_5) ∧ 98 ≤ bellGap 8 182 147 (lookup st_4_4) ∧ 117 ≤ bellGap 8 196 147 (lookup st_5_3) ∧ 130 ≤ bellGap 8 182 147 (lookup st_6_2) ∧ 140 ≤ bellGap 8 186 147 (lookup st_7_1)) := ⟨by decide +kernel⟩
theorem hcut_147 : ∀ r, 1 ≤ r → r ≤ 7 → cut_147 r ≤ 512 := by
  intro r h1 h7; have h : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
theorem hbd_147 : ∀ r, 1 ≤ r → r ≤ 7 → bd_147 r ≤ bellGap (155 - 147) (cut_147 r) 147 (lookup (stTable r (8 - r))) := by
  intro r h1 h7; have h : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 := by omega
  obtain ⟨h1', h2', h3', h4', h5', h6', h7'⟩ := hbd_147_chk.out
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h1'
  · exact h2'
  · exact h3'
  · exact h4'
  · exact h5'
  · exact h6'
  · exact h7'

def cut_148 : ℕ → ℕ
  | 1 => 204
  | 2 => 180
  | 3 => 182
  | 4 => 187
  | 5 => 195
  | 6 => 182
  | 7 => 198
  | _ => 0
def bd_148 : ℕ → ℕ
  | 1 => 8
  | 2 => 40
  | 3 => 60
  | 4 => 94
  | 5 => 115
  | 6 => 129
  | 7 => 138
  | _ => 0
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def hbd_148_chk : Holds (8 ≤ bellGap 7 204 148 (lookup st_1_7) ∧ 40 ≤ bellGap 7 180 148 (lookup st_2_6) ∧ 60 ≤ bellGap 7 182 148 (lookup st_3_5) ∧ 94 ≤ bellGap 7 187 148 (lookup st_4_4) ∧ 115 ≤ bellGap 7 195 148 (lookup st_5_3) ∧ 129 ≤ bellGap 7 182 148 (lookup st_6_2) ∧ 138 ≤ bellGap 7 198 148 (lookup st_7_1)) := ⟨by decide +kernel⟩
theorem hcut_148 : ∀ r, 1 ≤ r → r ≤ 7 → cut_148 r ≤ 512 := by
  intro r h1 h7; have h : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
theorem hbd_148 : ∀ r, 1 ≤ r → r ≤ 7 → bd_148 r ≤ bellGap (155 - 148) (cut_148 r) 148 (lookup (stTable r (8 - r))) := by
  intro r h1 h7; have h : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 := by omega
  obtain ⟨h1', h2', h3', h4', h5', h6', h7'⟩ := hbd_148_chk.out
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h1'
  · exact h2'
  · exact h3'
  · exact h4'
  · exact h5'
  · exact h6'
  · exact h7'

def cut_149 : ℕ → ℕ
  | 1 => 137
  | 2 => 179
  | 3 => 208
  | 4 => 180
  | 5 => 193
  | 6 => 185
  | 7 => 198
  | _ => 0
def bd_149 : ℕ → ℕ
  | 1 => 5
  | 2 => 37
  | 3 => 59
  | 4 => 90
  | 5 => 112
  | 6 => 128
  | 7 => 138
  | _ => 0
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def hbd_149_chk : Holds (5 ≤ bellGap 6 137 149 (lookup st_1_7) ∧ 37 ≤ bellGap 6 179 149 (lookup st_2_6) ∧ 59 ≤ bellGap 6 208 149 (lookup st_3_5) ∧ 90 ≤ bellGap 6 180 149 (lookup st_4_4) ∧ 112 ≤ bellGap 6 193 149 (lookup st_5_3) ∧ 128 ≤ bellGap 6 185 149 (lookup st_6_2) ∧ 138 ≤ bellGap 6 198 149 (lookup st_7_1)) := ⟨by decide +kernel⟩
theorem hcut_149 : ∀ r, 1 ≤ r → r ≤ 7 → cut_149 r ≤ 512 := by
  intro r h1 h7; have h : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
theorem hbd_149 : ∀ r, 1 ≤ r → r ≤ 7 → bd_149 r ≤ bellGap (155 - 149) (cut_149 r) 149 (lookup (stTable r (8 - r))) := by
  intro r h1 h7; have h : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 := by omega
  obtain ⟨h1', h2', h3', h4', h5', h6', h7'⟩ := hbd_149_chk.out
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h1'
  · exact h2'
  · exact h3'
  · exact h4'
  · exact h5'
  · exact h6'
  · exact h7'

def cut_150 : ℕ → ℕ
  | 1 => 132
  | 2 => 174
  | 3 => 208
  | 4 => 185
  | 5 => 196
  | 6 => 193
  | 7 => 198
  | _ => 0
def bd_150 : ℕ → ℕ
  | 1 => 4
  | 2 => 34
  | 3 => 56
  | 4 => 87
  | 5 => 110
  | 6 => 126
  | 7 => 138
  | _ => 0
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def hbd_150_chk : Holds (4 ≤ bellGap 5 132 150 (lookup st_1_7) ∧ 34 ≤ bellGap 5 174 150 (lookup st_2_6) ∧ 56 ≤ bellGap 5 208 150 (lookup st_3_5) ∧ 87 ≤ bellGap 5 185 150 (lookup st_4_4) ∧ 110 ≤ bellGap 5 196 150 (lookup st_5_3) ∧ 126 ≤ bellGap 5 193 150 (lookup st_6_2) ∧ 138 ≤ bellGap 5 198 150 (lookup st_7_1)) := ⟨by decide +kernel⟩
theorem hcut_150 : ∀ r, 1 ≤ r → r ≤ 7 → cut_150 r ≤ 512 := by
  intro r h1 h7; have h : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
theorem hbd_150 : ∀ r, 1 ≤ r → r ≤ 7 → bd_150 r ≤ bellGap (155 - 150) (cut_150 r) 150 (lookup (stTable r (8 - r))) := by
  intro r h1 h7; have h : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 := by omega
  obtain ⟨h1', h2', h3', h4', h5', h6', h7'⟩ := hbd_150_chk.out
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h1'
  · exact h2'
  · exact h3'
  · exact h4'
  · exact h5'
  · exact h6'
  · exact h7'

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def hmin_b : Holds (143 ≤ bellExactMax8 178 155) := ⟨by decide +kernel⟩

-- ==================== V9 KERNEL SEARCH CHUNKS ====================

def F_143 : Nat := fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 143)
noncomputable def K4_143 := k4V9 (Nat.pow 2 21) (Nat.pow 2 66) (Nat.pow 2 100) (Nat.pow 2 125)
noncomputable def K5_143 := levelK K4_143 (Nat.pow 2 137)
noncomputable def K6_143 := levelK K5_143 (Nat.pow 2 140)

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_0 : Holds (levelK K6_143 (Nat.pow 2 142) (Nat.pow 2 143) F_143 false = false) := ⟨by decide +kernel⟩
theorem rej_143_L6_0 {A : Finset ℕ} (c : Ctx A 155 143 bd_143) :
    ∀ a, 142 ≤ a → a < 143 → F_143.testBit (1450 + a) = true → St A 155 143 6 a (fcommon F_143 (Nat.pow 2 a)) → False :=
  R_range_all (k6V9_complete c) (k6V9_mono _ _ _ _ _ _) ch_0.out

theorem refute_M_143 {A : Finset ℕ} (c : Ctx A 155 143 bd_143) :
    ¬ St A 155 143 7 143 F_143 :=
  start_range c (rej_143_L6_0 c)

def F_144 : Nat := fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 144)
noncomputable def K4_144 := k4V9 (Nat.pow 2 17) (Nat.pow 2 62) (Nat.pow 2 94) (Nat.pow 2 119)
noncomputable def K5_144 := levelK K4_144 (Nat.pow 2 134)
noncomputable def K6_144 := levelK K5_144 (Nat.pow 2 136)

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_1 : Holds (levelK K6_144 (Nat.pow 2 141) (Nat.pow 2 144) F_144 false = false) := ⟨by decide +kernel⟩
theorem rej_144_L6_1 {A : Finset ℕ} (c : Ctx A 155 144 bd_144) :
    ∀ a, 141 ≤ a → a < 144 → F_144.testBit (1450 + a) = true → St A 155 144 6 a (fcommon F_144 (Nat.pow 2 a)) → False :=
  R_range_all (k6V9_complete c) (k6V9_mono _ _ _ _ _ _) ch_1.out

theorem refute_M_144 {A : Finset ℕ} (c : Ctx A 155 144 bd_144) :
    ¬ St A 155 144 7 144 F_144 :=
  start_range c (rej_144_L6_1 c)

def F_145 : Nat := fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 145)
noncomputable def K4_145 := k4V9 (Nat.pow 2 14) (Nat.pow 2 53) (Nat.pow 2 80) (Nat.pow 2 108)
noncomputable def K5_145 := levelK K4_145 (Nat.pow 2 125)
noncomputable def K6_145 := levelK K5_145 (Nat.pow 2 131)

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_2 : Holds (levelK K6_145 (Nat.pow 2 141) (Nat.pow 2 143) F_145 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_3 : Holds (levelK K6_145 (Nat.pow 2 143) (Nat.pow 2 145) F_145 false = false) := ⟨by decide +kernel⟩
theorem rej_145_L6_2 {A : Finset ℕ} (c : Ctx A 155 145 bd_145) :
    ∀ a, 141 ≤ a → a < 145 → F_145.testBit (1450 + a) = true → St A 155 145 6 a (fcommon F_145 (Nat.pow 2 a)) → False :=
  (split_range (R_range_all (k6V9_complete c) (k6V9_mono _ _ _ _ _ _) ch_2.out) (R_range_all (k6V9_complete c) (k6V9_mono _ _ _ _ _ _) ch_3.out))

theorem refute_M_145 {A : Finset ℕ} (c : Ctx A 155 145 bd_145) :
    ¬ St A 155 145 7 145 F_145 :=
  start_range c (rej_145_L6_2 c)

def F_146 : Nat := fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 146)
noncomputable def K4_146 := k4V9 (Nat.pow 2 11) (Nat.pow 2 48) (Nat.pow 2 72) (Nat.pow 2 102)
noncomputable def K5_146 := levelK K4_146 (Nat.pow 2 119)
noncomputable def K6_146 := levelK K5_146 (Nat.pow 2 131)

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_4 : Holds (levelK K6_146 (Nat.pow 2 141) (Nat.pow 2 142) F_146 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_5 : Holds (levelK K6_146 (Nat.pow 2 142) (Nat.pow 2 143) F_146 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_6 : Holds (levelK K6_146 (Nat.pow 2 143) (Nat.pow 2 144) F_146 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_7 : Holds (levelK K6_146 (Nat.pow 2 144) (Nat.pow 2 145) F_146 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_8 : Holds (levelK K6_146 (Nat.pow 2 145) (Nat.pow 2 146) F_146 false = false) := ⟨by decide +kernel⟩
theorem rej_146_L6_3 {A : Finset ℕ} (c : Ctx A 155 146 bd_146) :
    ∀ a, 141 ≤ a → a < 146 → F_146.testBit (1450 + a) = true → St A 155 146 6 a (fcommon F_146 (Nat.pow 2 a)) → False :=
  (split_range (split_range (split_range (R_range_all (k6V9_complete c) (k6V9_mono _ _ _ _ _ _) ch_4.out) (R_range_all (k6V9_complete c) (k6V9_mono _ _ _ _ _ _) ch_5.out)) (R_range_all (k6V9_complete c) (k6V9_mono _ _ _ _ _ _) ch_6.out)) (split_range (R_range_all (k6V9_complete c) (k6V9_mono _ _ _ _ _ _) ch_7.out) (R_range_all (k6V9_complete c) (k6V9_mono _ _ _ _ _ _) ch_8.out)))

theorem refute_M_146 {A : Finset ℕ} (c : Ctx A 155 146 bd_146) :
    ¬ St A 155 146 7 146 F_146 :=
  start_range c (rej_146_L6_3 c)

def F_147 : Nat := fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 147)
noncomputable def K4_147 := k4V9 (Nat.pow 2 9) (Nat.pow 2 44) (Nat.pow 2 66) (Nat.pow 2 98)
noncomputable def K5_147 := levelK K4_147 (Nat.pow 2 117)
noncomputable def K6_147 := levelK K5_147 (Nat.pow 2 130)

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_9 : Holds (levelK K6_147 (Nat.pow 2 140) (Nat.pow 2 141) F_147 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_10 : Holds (levelK K6_147 (Nat.pow 2 141) (Nat.pow 2 142) F_147 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_11 : Holds (levelK K6_147 (Nat.pow 2 142) (Nat.pow 2 143) F_147 false = false) := ⟨by decide +kernel⟩
def F_147_L6_143_5 : Nat := fcommon F_147 (Nat.pow 2 143)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_12 : Holds (levelK K5_147 (Nat.pow 2 130) (Nat.pow 2 142) F_147_L6_143_5 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_13 : Holds (levelK K5_147 (Nat.pow 2 142) (Nat.pow 2 143) F_147_L6_143_5 false = false) := ⟨by decide +kernel⟩
theorem rej_147_L5_5 {A : Finset ℕ} (c : Ctx A 155 147 bd_147) :
    ∀ a, 130 ≤ a → a < 143 → F_147_L6_143_5.testBit (1450 + a) = true → St A 155 147 5 a (fcommon F_147_L6_143_5 (Nat.pow 2 a)) → False :=
  (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_12.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_13.out))

def F_147_L6_144_6 : Nat := fcommon F_147 (Nat.pow 2 144)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_14 : Holds (levelK K5_147 (Nat.pow 2 130) (Nat.pow 2 142) F_147_L6_144_6 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_15 : Holds (levelK K5_147 (Nat.pow 2 142) (Nat.pow 2 144) F_147_L6_144_6 false = false) := ⟨by decide +kernel⟩
theorem rej_147_L5_6 {A : Finset ℕ} (c : Ctx A 155 147 bd_147) :
    ∀ a, 130 ≤ a → a < 144 → F_147_L6_144_6.testBit (1450 + a) = true → St A 155 147 5 a (fcommon F_147_L6_144_6 (Nat.pow 2 a)) → False :=
  (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_14.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_15.out))

def F_147_L6_145_7 : Nat := fcommon F_147 (Nat.pow 2 145)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_16 : Holds (levelK K5_147 (Nat.pow 2 130) (Nat.pow 2 143) F_147_L6_145_7 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_17 : Holds (levelK K5_147 (Nat.pow 2 143) (Nat.pow 2 145) F_147_L6_145_7 false = false) := ⟨by decide +kernel⟩
theorem rej_147_L5_7 {A : Finset ℕ} (c : Ctx A 155 147 bd_147) :
    ∀ a, 130 ≤ a → a < 145 → F_147_L6_145_7.testBit (1450 + a) = true → St A 155 147 5 a (fcommon F_147_L6_145_7 (Nat.pow 2 a)) → False :=
  (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_16.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_17.out))

def F_147_L6_146_8 : Nat := fcommon F_147 (Nat.pow 2 146)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_18 : Holds (levelK K5_147 (Nat.pow 2 130) (Nat.pow 2 143) F_147_L6_146_8 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_19 : Holds (levelK K5_147 (Nat.pow 2 143) (Nat.pow 2 146) F_147_L6_146_8 false = false) := ⟨by decide +kernel⟩
theorem rej_147_L5_8 {A : Finset ℕ} (c : Ctx A 155 147 bd_147) :
    ∀ a, 130 ≤ a → a < 146 → F_147_L6_146_8.testBit (1450 + a) = true → St A 155 147 5 a (fcommon F_147_L6_146_8 (Nat.pow 2 a)) → False :=
  (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_18.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_19.out))

theorem rej_147_L6_4 {A : Finset ℕ} (c : Ctx A 155 147 bd_147) :
    ∀ a, 140 ≤ a → a < 147 → F_147.testBit (1450 + a) = true → St A 155 147 6 a (fcommon F_147 (Nat.pow 2 a)) → False :=
  (split_range (split_range (split_range (R_range_all (k6V9_complete c) (k6V9_mono _ _ _ _ _ _) ch_9.out) (R_range_all (k6V9_complete c) (k6V9_mono _ _ _ _ _ _) ch_10.out)) (split_range (R_range_all (k6V9_complete c) (k6V9_mono _ _ _ _ _ _) ch_11.out) (single_step c (by decide) (rej_147_L5_5 c)))) (split_range (split_range (single_step c (by decide) (rej_147_L5_6 c)) (single_step c (by decide) (rej_147_L5_7 c))) (single_step c (by decide) (rej_147_L5_8 c))))

theorem refute_M_147 {A : Finset ℕ} (c : Ctx A 155 147 bd_147) :
    ¬ St A 155 147 7 147 F_147 :=
  start_range c (rej_147_L6_4 c)

def F_148 : Nat := fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 148)
noncomputable def K4_148 := k4V9 (Nat.pow 2 8) (Nat.pow 2 40) (Nat.pow 2 60) (Nat.pow 2 94)
noncomputable def K5_148 := levelK K4_148 (Nat.pow 2 115)
noncomputable def K6_148 := levelK K5_148 (Nat.pow 2 129)

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_20 : Holds (levelK K6_148 (Nat.pow 2 138) (Nat.pow 2 139) F_148 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_21 : Holds (levelK K6_148 (Nat.pow 2 139) (Nat.pow 2 140) F_148 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_22 : Holds (levelK K6_148 (Nat.pow 2 140) (Nat.pow 2 141) F_148 false = false) := ⟨by decide +kernel⟩
def F_148_L6_141_10 : Nat := fcommon F_148 (Nat.pow 2 141)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_23 : Holds (levelK K5_148 (Nat.pow 2 129) (Nat.pow 2 137) F_148_L6_141_10 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_24 : Holds (levelK K5_148 (Nat.pow 2 137) (Nat.pow 2 141) F_148_L6_141_10 false = false) := ⟨by decide +kernel⟩
theorem rej_148_L5_10 {A : Finset ℕ} (c : Ctx A 155 148 bd_148) :
    ∀ a, 129 ≤ a → a < 141 → F_148_L6_141_10.testBit (1450 + a) = true → St A 155 148 5 a (fcommon F_148_L6_141_10 (Nat.pow 2 a)) → False :=
  (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_23.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_24.out))

def F_148_L6_142_11 : Nat := fcommon F_148 (Nat.pow 2 142)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_25 : Holds (levelK K5_148 (Nat.pow 2 129) (Nat.pow 2 141) F_148_L6_142_11 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_26 : Holds (levelK K5_148 (Nat.pow 2 141) (Nat.pow 2 142) F_148_L6_142_11 false = false) := ⟨by decide +kernel⟩
theorem rej_148_L5_11 {A : Finset ℕ} (c : Ctx A 155 148 bd_148) :
    ∀ a, 129 ≤ a → a < 142 → F_148_L6_142_11.testBit (1450 + a) = true → St A 155 148 5 a (fcommon F_148_L6_142_11 (Nat.pow 2 a)) → False :=
  (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_25.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_26.out))

def F_148_L6_143_12 : Nat := fcommon F_148 (Nat.pow 2 143)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_27 : Holds (levelK K5_148 (Nat.pow 2 129) (Nat.pow 2 141) F_148_L6_143_12 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_28 : Holds (levelK K5_148 (Nat.pow 2 141) (Nat.pow 2 143) F_148_L6_143_12 false = false) := ⟨by decide +kernel⟩
theorem rej_148_L5_12 {A : Finset ℕ} (c : Ctx A 155 148 bd_148) :
    ∀ a, 129 ≤ a → a < 143 → F_148_L6_143_12.testBit (1450 + a) = true → St A 155 148 5 a (fcommon F_148_L6_143_12 (Nat.pow 2 a)) → False :=
  (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_27.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_28.out))

def F_148_L6_144_13 : Nat := fcommon F_148 (Nat.pow 2 144)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_29 : Holds (levelK K5_148 (Nat.pow 2 129) (Nat.pow 2 140) F_148_L6_144_13 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_30 : Holds (levelK K5_148 (Nat.pow 2 140) (Nat.pow 2 144) F_148_L6_144_13 false = false) := ⟨by decide +kernel⟩
theorem rej_148_L5_13 {A : Finset ℕ} (c : Ctx A 155 148 bd_148) :
    ∀ a, 129 ≤ a → a < 144 → F_148_L6_144_13.testBit (1450 + a) = true → St A 155 148 5 a (fcommon F_148_L6_144_13 (Nat.pow 2 a)) → False :=
  (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_29.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_30.out))

def F_148_L6_145_14 : Nat := fcommon F_148 (Nat.pow 2 145)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_31 : Holds (levelK K5_148 (Nat.pow 2 129) (Nat.pow 2 141) F_148_L6_145_14 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_32 : Holds (levelK K5_148 (Nat.pow 2 141) (Nat.pow 2 145) F_148_L6_145_14 false = false) := ⟨by decide +kernel⟩
theorem rej_148_L5_14 {A : Finset ℕ} (c : Ctx A 155 148 bd_148) :
    ∀ a, 129 ≤ a → a < 145 → F_148_L6_145_14.testBit (1450 + a) = true → St A 155 148 5 a (fcommon F_148_L6_145_14 (Nat.pow 2 a)) → False :=
  (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_31.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_32.out))

def F_148_L6_146_15 : Nat := fcommon F_148 (Nat.pow 2 146)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_33 : Holds (levelK K5_148 (Nat.pow 2 129) (Nat.pow 2 141) F_148_L6_146_15 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_34 : Holds (levelK K5_148 (Nat.pow 2 141) (Nat.pow 2 145) F_148_L6_146_15 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_35 : Holds (levelK K5_148 (Nat.pow 2 145) (Nat.pow 2 146) F_148_L6_146_15 false = false) := ⟨by decide +kernel⟩
theorem rej_148_L5_15 {A : Finset ℕ} (c : Ctx A 155 148 bd_148) :
    ∀ a, 129 ≤ a → a < 146 → F_148_L6_146_15.testBit (1450 + a) = true → St A 155 148 5 a (fcommon F_148_L6_146_15 (Nat.pow 2 a)) → False :=
  (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_33.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_34.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_35.out))

def F_148_L6_147_16 : Nat := fcommon F_148 (Nat.pow 2 147)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_36 : Holds (levelK K5_148 (Nat.pow 2 129) (Nat.pow 2 141) F_148_L6_147_16 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_37 : Holds (levelK K5_148 (Nat.pow 2 141) (Nat.pow 2 146) F_148_L6_147_16 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_38 : Holds (levelK K5_148 (Nat.pow 2 146) (Nat.pow 2 147) F_148_L6_147_16 false = false) := ⟨by decide +kernel⟩
theorem rej_148_L5_16 {A : Finset ℕ} (c : Ctx A 155 148 bd_148) :
    ∀ a, 129 ≤ a → a < 147 → F_148_L6_147_16.testBit (1450 + a) = true → St A 155 148 5 a (fcommon F_148_L6_147_16 (Nat.pow 2 a)) → False :=
  (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_36.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_37.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_38.out))

theorem rej_148_L6_9 {A : Finset ℕ} (c : Ctx A 155 148 bd_148) :
    ∀ a, 138 ≤ a → a < 148 → F_148.testBit (1450 + a) = true → St A 155 148 6 a (fcommon F_148 (Nat.pow 2 a)) → False :=
  (split_range (split_range (split_range (split_range (R_range_all (k6V9_complete c) (k6V9_mono _ _ _ _ _ _) ch_20.out) (R_range_all (k6V9_complete c) (k6V9_mono _ _ _ _ _ _) ch_21.out)) (R_range_all (k6V9_complete c) (k6V9_mono _ _ _ _ _ _) ch_22.out)) (split_range (single_step c (by decide) (rej_148_L5_10 c)) (single_step c (by decide) (rej_148_L5_11 c)))) (split_range (split_range (split_range (single_step c (by decide) (rej_148_L5_12 c)) (single_step c (by decide) (rej_148_L5_13 c))) (single_step c (by decide) (rej_148_L5_14 c))) (split_range (single_step c (by decide) (rej_148_L5_15 c)) (single_step c (by decide) (rej_148_L5_16 c)))))

theorem refute_M_148 {A : Finset ℕ} (c : Ctx A 155 148 bd_148) :
    ¬ St A 155 148 7 148 F_148 :=
  start_range c (rej_148_L6_9 c)

def F_149 : Nat := fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 149)
noncomputable def K4_149 := k4V9 (Nat.pow 2 5) (Nat.pow 2 37) (Nat.pow 2 59) (Nat.pow 2 90)
noncomputable def K5_149 := levelK K4_149 (Nat.pow 2 112)
noncomputable def K6_149 := levelK K5_149 (Nat.pow 2 128)

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_39 : Holds (levelK K6_149 (Nat.pow 2 138) (Nat.pow 2 139) F_149 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_40 : Holds (levelK K6_149 (Nat.pow 2 139) (Nat.pow 2 140) F_149 false = false) := ⟨by decide +kernel⟩
def F_149_L6_140_18 : Nat := fcommon F_149 (Nat.pow 2 140)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_41 : Holds (levelK K5_149 (Nat.pow 2 128) (Nat.pow 2 139) F_149_L6_140_18 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_42 : Holds (levelK K5_149 (Nat.pow 2 139) (Nat.pow 2 140) F_149_L6_140_18 false = false) := ⟨by decide +kernel⟩
theorem rej_149_L5_18 {A : Finset ℕ} (c : Ctx A 155 149 bd_149) :
    ∀ a, 128 ≤ a → a < 140 → F_149_L6_140_18.testBit (1450 + a) = true → St A 155 149 5 a (fcommon F_149_L6_140_18 (Nat.pow 2 a)) → False :=
  (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_41.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_42.out))

def F_149_L6_141_19 : Nat := fcommon F_149 (Nat.pow 2 141)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_43 : Holds (levelK K5_149 (Nat.pow 2 128) (Nat.pow 2 140) F_149_L6_141_19 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_44 : Holds (levelK K5_149 (Nat.pow 2 140) (Nat.pow 2 141) F_149_L6_141_19 false = false) := ⟨by decide +kernel⟩
theorem rej_149_L5_19 {A : Finset ℕ} (c : Ctx A 155 149 bd_149) :
    ∀ a, 128 ≤ a → a < 141 → F_149_L6_141_19.testBit (1450 + a) = true → St A 155 149 5 a (fcommon F_149_L6_141_19 (Nat.pow 2 a)) → False :=
  (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_43.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_44.out))

def F_149_L6_142_20 : Nat := fcommon F_149 (Nat.pow 2 142)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_45 : Holds (levelK K5_149 (Nat.pow 2 128) (Nat.pow 2 139) F_149_L6_142_20 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_46 : Holds (levelK K5_149 (Nat.pow 2 139) (Nat.pow 2 142) F_149_L6_142_20 false = false) := ⟨by decide +kernel⟩
theorem rej_149_L5_20 {A : Finset ℕ} (c : Ctx A 155 149 bd_149) :
    ∀ a, 128 ≤ a → a < 142 → F_149_L6_142_20.testBit (1450 + a) = true → St A 155 149 5 a (fcommon F_149_L6_142_20 (Nat.pow 2 a)) → False :=
  (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_45.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_46.out))

def F_149_L6_143_21 : Nat := fcommon F_149 (Nat.pow 2 143)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_47 : Holds (levelK K5_149 (Nat.pow 2 128) (Nat.pow 2 134) F_149_L6_143_21 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_48 : Holds (levelK K5_149 (Nat.pow 2 134) (Nat.pow 2 139) F_149_L6_143_21 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_49 : Holds (levelK K5_149 (Nat.pow 2 139) (Nat.pow 2 142) F_149_L6_143_21 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_50 : Holds (levelK K5_149 (Nat.pow 2 142) (Nat.pow 2 143) F_149_L6_143_21 false = false) := ⟨by decide +kernel⟩
theorem rej_149_L5_21 {A : Finset ℕ} (c : Ctx A 155 149 bd_149) :
    ∀ a, 128 ≤ a → a < 143 → F_149_L6_143_21.testBit (1450 + a) = true → St A 155 149 5 a (fcommon F_149_L6_143_21 (Nat.pow 2 a)) → False :=
  (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_47.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_48.out)) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_49.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_50.out)))

def F_149_L6_144_22 : Nat := fcommon F_149 (Nat.pow 2 144)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_51 : Holds (levelK K5_149 (Nat.pow 2 128) (Nat.pow 2 139) F_149_L6_144_22 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_52 : Holds (levelK K5_149 (Nat.pow 2 139) (Nat.pow 2 143) F_149_L6_144_22 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_53 : Holds (levelK K5_149 (Nat.pow 2 143) (Nat.pow 2 144) F_149_L6_144_22 false = false) := ⟨by decide +kernel⟩
theorem rej_149_L5_22 {A : Finset ℕ} (c : Ctx A 155 149 bd_149) :
    ∀ a, 128 ≤ a → a < 144 → F_149_L6_144_22.testBit (1450 + a) = true → St A 155 149 5 a (fcommon F_149_L6_144_22 (Nat.pow 2 a)) → False :=
  (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_51.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_52.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_53.out))

def F_149_L6_145_23 : Nat := fcommon F_149 (Nat.pow 2 145)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_54 : Holds (levelK K5_149 (Nat.pow 2 128) (Nat.pow 2 140) F_149_L6_145_23 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_55 : Holds (levelK K5_149 (Nat.pow 2 140) (Nat.pow 2 144) F_149_L6_145_23 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_56 : Holds (levelK K5_149 (Nat.pow 2 144) (Nat.pow 2 145) F_149_L6_145_23 false = false) := ⟨by decide +kernel⟩
theorem rej_149_L5_23 {A : Finset ℕ} (c : Ctx A 155 149 bd_149) :
    ∀ a, 128 ≤ a → a < 145 → F_149_L6_145_23.testBit (1450 + a) = true → St A 155 149 5 a (fcommon F_149_L6_145_23 (Nat.pow 2 a)) → False :=
  (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_54.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_55.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_56.out))

def F_149_L6_146_24 : Nat := fcommon F_149 (Nat.pow 2 146)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_57 : Holds (levelK K5_149 (Nat.pow 2 128) (Nat.pow 2 141) F_149_L6_146_24 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_58 : Holds (levelK K5_149 (Nat.pow 2 141) (Nat.pow 2 143) F_149_L6_146_24 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_59 : Holds (levelK K5_149 (Nat.pow 2 143) (Nat.pow 2 145) F_149_L6_146_24 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_60 : Holds (levelK K5_149 (Nat.pow 2 145) (Nat.pow 2 146) F_149_L6_146_24 false = false) := ⟨by decide +kernel⟩
theorem rej_149_L5_24 {A : Finset ℕ} (c : Ctx A 155 149 bd_149) :
    ∀ a, 128 ≤ a → a < 146 → F_149_L6_146_24.testBit (1450 + a) = true → St A 155 149 5 a (fcommon F_149_L6_146_24 (Nat.pow 2 a)) → False :=
  (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_57.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_58.out)) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_59.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_60.out)))

def F_149_L6_147_25 : Nat := fcommon F_149 (Nat.pow 2 147)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_61 : Holds (levelK K5_149 (Nat.pow 2 128) (Nat.pow 2 139) F_149_L6_147_25 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_62 : Holds (levelK K5_149 (Nat.pow 2 139) (Nat.pow 2 145) F_149_L6_147_25 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_63 : Holds (levelK K5_149 (Nat.pow 2 145) (Nat.pow 2 147) F_149_L6_147_25 false = false) := ⟨by decide +kernel⟩
theorem rej_149_L5_25 {A : Finset ℕ} (c : Ctx A 155 149 bd_149) :
    ∀ a, 128 ≤ a → a < 147 → F_149_L6_147_25.testBit (1450 + a) = true → St A 155 149 5 a (fcommon F_149_L6_147_25 (Nat.pow 2 a)) → False :=
  (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_61.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_62.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_63.out))

def F_149_L6_148_26 : Nat := fcommon F_149 (Nat.pow 2 148)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_64 : Holds (levelK K5_149 (Nat.pow 2 128) (Nat.pow 2 139) F_149_L6_148_26 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_65 : Holds (levelK K5_149 (Nat.pow 2 139) (Nat.pow 2 144) F_149_L6_148_26 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_66 : Holds (levelK K5_149 (Nat.pow 2 144) (Nat.pow 2 148) F_149_L6_148_26 false = false) := ⟨by decide +kernel⟩
theorem rej_149_L5_26 {A : Finset ℕ} (c : Ctx A 155 149 bd_149) :
    ∀ a, 128 ≤ a → a < 148 → F_149_L6_148_26.testBit (1450 + a) = true → St A 155 149 5 a (fcommon F_149_L6_148_26 (Nat.pow 2 a)) → False :=
  (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_64.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_65.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_66.out))

theorem rej_149_L6_17 {A : Finset ℕ} (c : Ctx A 155 149 bd_149) :
    ∀ a, 138 ≤ a → a < 149 → F_149.testBit (1450 + a) = true → St A 155 149 6 a (fcommon F_149 (Nat.pow 2 a)) → False :=
  (split_range (split_range (split_range (split_range (R_range_all (k6V9_complete c) (k6V9_mono _ _ _ _ _ _) ch_39.out) (R_range_all (k6V9_complete c) (k6V9_mono _ _ _ _ _ _) ch_40.out)) (single_step c (by decide) (rej_149_L5_18 c))) (split_range (split_range (single_step c (by decide) (rej_149_L5_19 c)) (single_step c (by decide) (rej_149_L5_20 c))) (single_step c (by decide) (rej_149_L5_21 c)))) (split_range (split_range (split_range (single_step c (by decide) (rej_149_L5_22 c)) (single_step c (by decide) (rej_149_L5_23 c))) (single_step c (by decide) (rej_149_L5_24 c))) (split_range (single_step c (by decide) (rej_149_L5_25 c)) (single_step c (by decide) (rej_149_L5_26 c)))))

theorem refute_M_149 {A : Finset ℕ} (c : Ctx A 155 149 bd_149) :
    ¬ St A 155 149 7 149 F_149 :=
  start_range c (rej_149_L6_17 c)

def F_150 : Nat := fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 150)
noncomputable def K4_150 := k4V9 (Nat.pow 2 4) (Nat.pow 2 34) (Nat.pow 2 56) (Nat.pow 2 87)
noncomputable def K5_150 := levelK K4_150 (Nat.pow 2 110)
noncomputable def K6_150 := levelK K5_150 (Nat.pow 2 126)

def F_150_L6_138_28 : Nat := fcommon F_150 (Nat.pow 2 138)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_67 : Holds (levelK K5_150 (Nat.pow 2 126) (Nat.pow 2 137) F_150_L6_138_28 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_68 : Holds (levelK K5_150 (Nat.pow 2 137) (Nat.pow 2 138) F_150_L6_138_28 false = false) := ⟨by decide +kernel⟩
theorem rej_150_L5_28 {A : Finset ℕ} (c : Ctx A 155 150 bd_150) :
    ∀ a, 126 ≤ a → a < 138 → F_150_L6_138_28.testBit (1450 + a) = true → St A 155 150 5 a (fcommon F_150_L6_138_28 (Nat.pow 2 a)) → False :=
  (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_67.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_68.out))

def F_150_L6_139_29 : Nat := fcommon F_150 (Nat.pow 2 139)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_69 : Holds (levelK K5_150 (Nat.pow 2 126) (Nat.pow 2 137) F_150_L6_139_29 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_70 : Holds (levelK K5_150 (Nat.pow 2 137) (Nat.pow 2 139) F_150_L6_139_29 false = false) := ⟨by decide +kernel⟩
theorem rej_150_L5_29 {A : Finset ℕ} (c : Ctx A 155 150 bd_150) :
    ∀ a, 126 ≤ a → a < 139 → F_150_L6_139_29.testBit (1450 + a) = true → St A 155 150 5 a (fcommon F_150_L6_139_29 (Nat.pow 2 a)) → False :=
  (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_69.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_70.out))

def F_150_L6_140_30 : Nat := fcommon F_150 (Nat.pow 2 140)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_71 : Holds (levelK K5_150 (Nat.pow 2 126) (Nat.pow 2 138) F_150_L6_140_30 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_72 : Holds (levelK K5_150 (Nat.pow 2 138) (Nat.pow 2 140) F_150_L6_140_30 false = false) := ⟨by decide +kernel⟩
theorem rej_150_L5_30 {A : Finset ℕ} (c : Ctx A 155 150 bd_150) :
    ∀ a, 126 ≤ a → a < 140 → F_150_L6_140_30.testBit (1450 + a) = true → St A 155 150 5 a (fcommon F_150_L6_140_30 (Nat.pow 2 a)) → False :=
  (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_71.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_72.out))

def F_150_L6_141_31 : Nat := fcommon F_150 (Nat.pow 2 141)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_73 : Holds (levelK K5_150 (Nat.pow 2 126) (Nat.pow 2 137) F_150_L6_141_31 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_74 : Holds (levelK K5_150 (Nat.pow 2 137) (Nat.pow 2 141) F_150_L6_141_31 false = false) := ⟨by decide +kernel⟩
theorem rej_150_L5_31 {A : Finset ℕ} (c : Ctx A 155 150 bd_150) :
    ∀ a, 126 ≤ a → a < 141 → F_150_L6_141_31.testBit (1450 + a) = true → St A 155 150 5 a (fcommon F_150_L6_141_31 (Nat.pow 2 a)) → False :=
  (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_73.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_74.out))

def F_150_L6_142_32 : Nat := fcommon F_150 (Nat.pow 2 142)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_75 : Holds (levelK K5_150 (Nat.pow 2 126) (Nat.pow 2 136) F_150_L6_142_32 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_76 : Holds (levelK K5_150 (Nat.pow 2 136) (Nat.pow 2 142) F_150_L6_142_32 false = false) := ⟨by decide +kernel⟩
theorem rej_150_L5_32 {A : Finset ℕ} (c : Ctx A 155 150 bd_150) :
    ∀ a, 126 ≤ a → a < 142 → F_150_L6_142_32.testBit (1450 + a) = true → St A 155 150 5 a (fcommon F_150_L6_142_32 (Nat.pow 2 a)) → False :=
  (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_75.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_76.out))

def F_150_L6_143_33 : Nat := fcommon F_150 (Nat.pow 2 143)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_77 : Holds (levelK K5_150 (Nat.pow 2 126) (Nat.pow 2 136) F_150_L6_143_33 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_78 : Holds (levelK K5_150 (Nat.pow 2 136) (Nat.pow 2 142) F_150_L6_143_33 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_79 : Holds (levelK K5_150 (Nat.pow 2 142) (Nat.pow 2 143) F_150_L6_143_33 false = false) := ⟨by decide +kernel⟩
theorem rej_150_L5_33 {A : Finset ℕ} (c : Ctx A 155 150 bd_150) :
    ∀ a, 126 ≤ a → a < 143 → F_150_L6_143_33.testBit (1450 + a) = true → St A 155 150 5 a (fcommon F_150_L6_143_33 (Nat.pow 2 a)) → False :=
  (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_77.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_78.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_79.out))

def F_150_L6_144_34 : Nat := fcommon F_150 (Nat.pow 2 144)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_80 : Holds (levelK K5_150 (Nat.pow 2 126) (Nat.pow 2 136) F_150_L6_144_34 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_81 : Holds (levelK K5_150 (Nat.pow 2 136) (Nat.pow 2 142) F_150_L6_144_34 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_82 : Holds (levelK K5_150 (Nat.pow 2 142) (Nat.pow 2 144) F_150_L6_144_34 false = false) := ⟨by decide +kernel⟩
theorem rej_150_L5_34 {A : Finset ℕ} (c : Ctx A 155 150 bd_150) :
    ∀ a, 126 ≤ a → a < 144 → F_150_L6_144_34.testBit (1450 + a) = true → St A 155 150 5 a (fcommon F_150_L6_144_34 (Nat.pow 2 a)) → False :=
  (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_80.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_81.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_82.out))

def F_150_L6_145_35 : Nat := fcommon F_150 (Nat.pow 2 145)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_83 : Holds (levelK K5_150 (Nat.pow 2 126) (Nat.pow 2 133) F_150_L6_145_35 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_84 : Holds (levelK K5_150 (Nat.pow 2 133) (Nat.pow 2 135) F_150_L6_145_35 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_85 : Holds (levelK K5_150 (Nat.pow 2 135) (Nat.pow 2 137) F_150_L6_145_35 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_86 : Holds (levelK K5_150 (Nat.pow 2 137) (Nat.pow 2 141) F_150_L6_145_35 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_87 : Holds (levelK K5_150 (Nat.pow 2 141) (Nat.pow 2 143) F_150_L6_145_35 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_88 : Holds (levelK K5_150 (Nat.pow 2 143) (Nat.pow 2 145) F_150_L6_145_35 false = false) := ⟨by decide +kernel⟩
theorem rej_150_L5_35 {A : Finset ℕ} (c : Ctx A 155 150 bd_150) :
    ∀ a, 126 ≤ a → a < 145 → F_150_L6_145_35.testBit (1450 + a) = true → St A 155 150 5 a (fcommon F_150_L6_145_35 (Nat.pow 2 a)) → False :=
  (split_range (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_83.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_84.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_85.out)) (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_86.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_87.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_88.out)))

def F_150_L6_146_36 : Nat := fcommon F_150 (Nat.pow 2 146)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_89 : Holds (levelK K5_150 (Nat.pow 2 126) (Nat.pow 2 137) F_150_L6_146_36 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_90 : Holds (levelK K5_150 (Nat.pow 2 137) (Nat.pow 2 142) F_150_L6_146_36 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_91 : Holds (levelK K5_150 (Nat.pow 2 142) (Nat.pow 2 145) F_150_L6_146_36 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_92 : Holds (levelK K5_150 (Nat.pow 2 145) (Nat.pow 2 146) F_150_L6_146_36 false = false) := ⟨by decide +kernel⟩
theorem rej_150_L5_36 {A : Finset ℕ} (c : Ctx A 155 150 bd_150) :
    ∀ a, 126 ≤ a → a < 146 → F_150_L6_146_36.testBit (1450 + a) = true → St A 155 150 5 a (fcommon F_150_L6_146_36 (Nat.pow 2 a)) → False :=
  (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_89.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_90.out)) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_91.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_92.out)))

def F_150_L6_147_37 : Nat := fcommon F_150 (Nat.pow 2 147)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_93 : Holds (levelK K5_150 (Nat.pow 2 126) (Nat.pow 2 137) F_150_L6_147_37 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_94 : Holds (levelK K5_150 (Nat.pow 2 137) (Nat.pow 2 143) F_150_L6_147_37 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_95 : Holds (levelK K5_150 (Nat.pow 2 143) (Nat.pow 2 146) F_150_L6_147_37 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_96 : Holds (levelK K5_150 (Nat.pow 2 146) (Nat.pow 2 147) F_150_L6_147_37 false = false) := ⟨by decide +kernel⟩
theorem rej_150_L5_37 {A : Finset ℕ} (c : Ctx A 155 150 bd_150) :
    ∀ a, 126 ≤ a → a < 147 → F_150_L6_147_37.testBit (1450 + a) = true → St A 155 150 5 a (fcommon F_150_L6_147_37 (Nat.pow 2 a)) → False :=
  (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_93.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_94.out)) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_95.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_96.out)))

def F_150_L6_148_38 : Nat := fcommon F_150 (Nat.pow 2 148)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_97 : Holds (levelK K5_150 (Nat.pow 2 126) (Nat.pow 2 137) F_150_L6_148_38 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_98 : Holds (levelK K5_150 (Nat.pow 2 137) (Nat.pow 2 142) F_150_L6_148_38 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_99 : Holds (levelK K5_150 (Nat.pow 2 142) (Nat.pow 2 146) F_150_L6_148_38 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_100 : Holds (levelK K5_150 (Nat.pow 2 146) (Nat.pow 2 148) F_150_L6_148_38 false = false) := ⟨by decide +kernel⟩
theorem rej_150_L5_38 {A : Finset ℕ} (c : Ctx A 155 150 bd_150) :
    ∀ a, 126 ≤ a → a < 148 → F_150_L6_148_38.testBit (1450 + a) = true → St A 155 150 5 a (fcommon F_150_L6_148_38 (Nat.pow 2 a)) → False :=
  (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_97.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_98.out)) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_99.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_100.out)))

def F_150_L6_149_39 : Nat := fcommon F_150 (Nat.pow 2 149)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_101 : Holds (levelK K5_150 (Nat.pow 2 126) (Nat.pow 2 138) F_150_L6_149_39 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_102 : Holds (levelK K5_150 (Nat.pow 2 138) (Nat.pow 2 143) F_150_L6_149_39 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_103 : Holds (levelK K5_150 (Nat.pow 2 143) (Nat.pow 2 147) F_150_L6_149_39 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_104 : Holds (levelK K5_150 (Nat.pow 2 147) (Nat.pow 2 149) F_150_L6_149_39 false = false) := ⟨by decide +kernel⟩
theorem rej_150_L5_39 {A : Finset ℕ} (c : Ctx A 155 150 bd_150) :
    ∀ a, 126 ≤ a → a < 149 → F_150_L6_149_39.testBit (1450 + a) = true → St A 155 150 5 a (fcommon F_150_L6_149_39 (Nat.pow 2 a)) → False :=
  (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_101.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_102.out)) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_103.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_104.out)))

theorem rej_150_L6_27 {A : Finset ℕ} (c : Ctx A 155 150 bd_150) :
    ∀ a, 138 ≤ a → a < 150 → F_150.testBit (1450 + a) = true → St A 155 150 6 a (fcommon F_150 (Nat.pow 2 a)) → False :=
  (split_range (split_range (split_range (split_range (single_step c (by decide) (rej_150_L5_28 c)) (single_step c (by decide) (rej_150_L5_29 c))) (single_step c (by decide) (rej_150_L5_30 c))) (split_range (split_range (single_step c (by decide) (rej_150_L5_31 c)) (single_step c (by decide) (rej_150_L5_32 c))) (single_step c (by decide) (rej_150_L5_33 c)))) (split_range (split_range (split_range (single_step c (by decide) (rej_150_L5_34 c)) (single_step c (by decide) (rej_150_L5_35 c))) (single_step c (by decide) (rej_150_L5_36 c))) (split_range (split_range (single_step c (by decide) (rej_150_L5_37 c)) (single_step c (by decide) (rej_150_L5_38 c))) (single_step c (by decide) (rej_150_L5_39 c)))))

theorem refute_M_150 {A : Finset ℕ} (c : Ctx A 155 150 bd_150) :
    ¬ St A 155 150 7 150 F_150 :=
  start_range c (rej_150_L6_27 c)

theorem solve_M_143 {A : Finset ℕ} (hA : A ⊆ Icc 1 155) (hNA : 155 ∈ A)
    (hMA : 143 ∈ A.erase 155) (hMle : ∀ x ∈ A.erase 155, x ≤ 143) (hc : A.card = 9) :
    ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id :=
  slice_refute (st := stTable) (cut := cut_143) (bd := bd_143)
    hA hNA hMA hMle hc (by decide) (by decide) hcut_143 hex8_all hbd_143 refute_M_143

theorem solve_M_144 {A : Finset ℕ} (hA : A ⊆ Icc 1 155) (hNA : 155 ∈ A)
    (hMA : 144 ∈ A.erase 155) (hMle : ∀ x ∈ A.erase 155, x ≤ 144) (hc : A.card = 9) :
    ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id :=
  slice_refute (st := stTable) (cut := cut_144) (bd := bd_144)
    hA hNA hMA hMle hc (by decide) (by decide) hcut_144 hex8_all hbd_144 refute_M_144

theorem solve_M_145 {A : Finset ℕ} (hA : A ⊆ Icc 1 155) (hNA : 155 ∈ A)
    (hMA : 145 ∈ A.erase 155) (hMle : ∀ x ∈ A.erase 155, x ≤ 145) (hc : A.card = 9) :
    ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id :=
  slice_refute (st := stTable) (cut := cut_145) (bd := bd_145)
    hA hNA hMA hMle hc (by decide) (by decide) hcut_145 hex8_all hbd_145 refute_M_145

theorem solve_M_146 {A : Finset ℕ} (hA : A ⊆ Icc 1 155) (hNA : 155 ∈ A)
    (hMA : 146 ∈ A.erase 155) (hMle : ∀ x ∈ A.erase 155, x ≤ 146) (hc : A.card = 9) :
    ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id :=
  slice_refute (st := stTable) (cut := cut_146) (bd := bd_146)
    hA hNA hMA hMle hc (by decide) (by decide) hcut_146 hex8_all hbd_146 refute_M_146

theorem solve_M_147 {A : Finset ℕ} (hA : A ⊆ Icc 1 155) (hNA : 155 ∈ A)
    (hMA : 147 ∈ A.erase 155) (hMle : ∀ x ∈ A.erase 155, x ≤ 147) (hc : A.card = 9) :
    ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id :=
  slice_refute (st := stTable) (cut := cut_147) (bd := bd_147)
    hA hNA hMA hMle hc (by decide) (by decide) hcut_147 hex8_all hbd_147 refute_M_147

theorem solve_M_148 {A : Finset ℕ} (hA : A ⊆ Icc 1 155) (hNA : 155 ∈ A)
    (hMA : 148 ∈ A.erase 155) (hMle : ∀ x ∈ A.erase 155, x ≤ 148) (hc : A.card = 9) :
    ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id :=
  slice_refute (st := stTable) (cut := cut_148) (bd := bd_148)
    hA hNA hMA hMle hc (by decide) (by decide) hcut_148 hex8_all hbd_148 refute_M_148

theorem solve_M_149 {A : Finset ℕ} (hA : A ⊆ Icc 1 155) (hNA : 155 ∈ A)
    (hMA : 149 ∈ A.erase 155) (hMle : ∀ x ∈ A.erase 155, x ≤ 149) (hc : A.card = 9) :
    ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id :=
  slice_refute (st := stTable) (cut := cut_149) (bd := bd_149)
    hA hNA hMA hMle hc (by decide) (by decide) hcut_149 hex8_all hbd_149 refute_M_149

theorem solve_M_150 {A : Finset ℕ} (hA : A ⊆ Icc 1 155) (hNA : 155 ∈ A)
    (hMA : 150 ∈ A.erase 155) (hMle : ∀ x ∈ A.erase 155, x ≤ 150) (hc : A.card = 9) :
    ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id :=
  slice_refute (st := stTable) (cut := cut_150) (bd := bd_150)
    hA hNA hMA hMle hc (by decide) (by decide) hcut_150 hex8_all hbd_150 refute_M_150

end OMA.SumDistinct9Fast

theorem OMA.solution : OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H1_R1_H4_R1_H1_R1.H1 := by
  intro A hA hNA hhi hc _ _ _
  refine OMA.SumDistinct9Fast.by_max2 (lo := 143) (hi := 150) hA hNA hc (Or.inl OMA.SumDistinct9Fast.hmin_b.out) hhi ?_
  exact (OMA.SumDistinct9Fast.split_range (OMA.SumDistinct9Fast.split_range (OMA.SumDistinct9Fast.split_range (OMA.SumDistinct9Fast.single_M (fun _ hMA hMle => OMA.SumDistinct9Fast.solve_M_143 hA hNA hMA hMle hc)) (OMA.SumDistinct9Fast.single_M (fun _ hMA hMle => OMA.SumDistinct9Fast.solve_M_144 hA hNA hMA hMle hc))) (OMA.SumDistinct9Fast.split_range (OMA.SumDistinct9Fast.single_M (fun _ hMA hMle => OMA.SumDistinct9Fast.solve_M_145 hA hNA hMA hMle hc)) (OMA.SumDistinct9Fast.single_M (fun _ hMA hMle => OMA.SumDistinct9Fast.solve_M_146 hA hNA hMA hMle hc)))) (OMA.SumDistinct9Fast.split_range (OMA.SumDistinct9Fast.split_range (OMA.SumDistinct9Fast.single_M (fun _ hMA hMle => OMA.SumDistinct9Fast.solve_M_147 hA hNA hMA hMle hc)) (OMA.SumDistinct9Fast.single_M (fun _ hMA hMle => OMA.SumDistinct9Fast.solve_M_148 hA hNA hMA hMle hc))) (OMA.SumDistinct9Fast.split_range (OMA.SumDistinct9Fast.single_M (fun _ hMA hMle => OMA.SumDistinct9Fast.solve_M_149 hA hNA hMA hMle hc)) (OMA.SumDistinct9Fast.single_M (fun _ hMA hMle => OMA.SumDistinct9Fast.solve_M_150 hA hNA hMA hMle hc)))))
