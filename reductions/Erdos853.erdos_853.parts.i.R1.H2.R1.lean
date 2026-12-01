import OMAReductions.R_Erdos853_erdos_853_parts_i_R1

-- Reduction Erdos853.erdos_853.parts.i.R1.H2.R1 of step Erdos853.erdos_853.parts.i.R1.H2
-- Credit: @shunendo181-boop

/-!
# Erdős 853 (i), every even gap between consecutive primes: `2k ≤ 72` proved

`H2` of `Erdos853.erdos_853.parts.i.R1` asks that for every `k ≥ 1` some consecutive primes
`p < p + 2k` exist (no prime strictly between). This is open in general (it would say every even
number is a gap between consecutive primes).

* `k ≤ 36` is proved here (`small_gaps`): for each gap `2k ≤ 72` its first occurrence is the
  witness (`3, 5` for gap `2`, …, `173359` for gap `70`, `31397` for gap `72`), and `norm_num`
  checks the two primes and every number in between.
* `H1` (`37 ≤ k ≤ 53`): finite. Every gap `2k ≤ 106` occurs below `2·10⁶`, e.g. gap `74` at
  `404597`, gap `80` at `542603`, gap `100` at `396733`, so this is a computation of the same
  kind.
* `H2` (`k ≥ 54`): open.
-/

namespace OMA.R_Erdos853_erdos_853_parts_i_R1_H2_R1

/-- Gaps `74 ≤ 2k ≤ 106` (all occur below `2·10⁶`). -/
def H1 : Prop :=
  ∀ k : ℕ, 37 ≤ k → k ≤ 53 → ∃ p : ℕ, p.Prime ∧ (p + 2 * k).Prime ∧
    ∀ m : ℕ, p < m → m < p + 2 * k → ¬ m.Prime

/-- Gaps `2k ≥ 108`. -/
def H2 : Prop :=
  ∀ k : ℕ, 54 ≤ k → ∃ p : ℕ, p.Prime ∧ (p + 2 * k).Prime ∧
    ∀ m : ℕ, p < m → m < p + 2 * k → ¬ m.Prime

/-- A prime gap of exactly `2`: `3` and `5`. -/
lemma gap_1 : ∃ p : ℕ, p.Prime ∧ (p + 2 * 1).Prime ∧
    ∀ m : ℕ, p < m → m < p + 2 * 1 → ¬ m.Prime :=
  ⟨3, by norm_num, by norm_num, fun m h1 h2 => by interval_cases m <;> norm_num⟩

/-- A prime gap of exactly `4`: `7` and `11`. -/
lemma gap_2 : ∃ p : ℕ, p.Prime ∧ (p + 2 * 2).Prime ∧
    ∀ m : ℕ, p < m → m < p + 2 * 2 → ¬ m.Prime :=
  ⟨7, by norm_num, by norm_num, fun m h1 h2 => by interval_cases m <;> norm_num⟩

/-- A prime gap of exactly `6`: `23` and `29`. -/
lemma gap_3 : ∃ p : ℕ, p.Prime ∧ (p + 2 * 3).Prime ∧
    ∀ m : ℕ, p < m → m < p + 2 * 3 → ¬ m.Prime :=
  ⟨23, by norm_num, by norm_num, fun m h1 h2 => by interval_cases m <;> norm_num⟩

/-- A prime gap of exactly `8`: `89` and `97`. -/
lemma gap_4 : ∃ p : ℕ, p.Prime ∧ (p + 2 * 4).Prime ∧
    ∀ m : ℕ, p < m → m < p + 2 * 4 → ¬ m.Prime :=
  ⟨89, by norm_num, by norm_num, fun m h1 h2 => by interval_cases m <;> norm_num⟩

/-- A prime gap of exactly `10`: `139` and `149`. -/
lemma gap_5 : ∃ p : ℕ, p.Prime ∧ (p + 2 * 5).Prime ∧
    ∀ m : ℕ, p < m → m < p + 2 * 5 → ¬ m.Prime :=
  ⟨139, by norm_num, by norm_num, fun m h1 h2 => by interval_cases m <;> norm_num⟩

/-- A prime gap of exactly `12`: `199` and `211`. -/
lemma gap_6 : ∃ p : ℕ, p.Prime ∧ (p + 2 * 6).Prime ∧
    ∀ m : ℕ, p < m → m < p + 2 * 6 → ¬ m.Prime :=
  ⟨199, by norm_num, by norm_num, fun m h1 h2 => by interval_cases m <;> norm_num⟩

/-- A prime gap of exactly `14`: `113` and `127`. -/
lemma gap_7 : ∃ p : ℕ, p.Prime ∧ (p + 2 * 7).Prime ∧
    ∀ m : ℕ, p < m → m < p + 2 * 7 → ¬ m.Prime :=
  ⟨113, by norm_num, by norm_num, fun m h1 h2 => by interval_cases m <;> norm_num⟩

/-- A prime gap of exactly `16`: `1831` and `1847`. -/
lemma gap_8 : ∃ p : ℕ, p.Prime ∧ (p + 2 * 8).Prime ∧
    ∀ m : ℕ, p < m → m < p + 2 * 8 → ¬ m.Prime :=
  ⟨1831, by norm_num, by norm_num, fun m h1 h2 => by interval_cases m <;> norm_num⟩

/-- A prime gap of exactly `18`: `523` and `541`. -/
lemma gap_9 : ∃ p : ℕ, p.Prime ∧ (p + 2 * 9).Prime ∧
    ∀ m : ℕ, p < m → m < p + 2 * 9 → ¬ m.Prime :=
  ⟨523, by norm_num, by norm_num, fun m h1 h2 => by interval_cases m <;> norm_num⟩

/-- A prime gap of exactly `20`: `887` and `907`. -/
lemma gap_10 : ∃ p : ℕ, p.Prime ∧ (p + 2 * 10).Prime ∧
    ∀ m : ℕ, p < m → m < p + 2 * 10 → ¬ m.Prime :=
  ⟨887, by norm_num, by norm_num, fun m h1 h2 => by interval_cases m <;> norm_num⟩

/-- A prime gap of exactly `22`: `1129` and `1151`. -/
lemma gap_11 : ∃ p : ℕ, p.Prime ∧ (p + 2 * 11).Prime ∧
    ∀ m : ℕ, p < m → m < p + 2 * 11 → ¬ m.Prime :=
  ⟨1129, by norm_num, by norm_num, fun m h1 h2 => by interval_cases m <;> norm_num⟩

/-- A prime gap of exactly `24`: `1669` and `1693`. -/
lemma gap_12 : ∃ p : ℕ, p.Prime ∧ (p + 2 * 12).Prime ∧
    ∀ m : ℕ, p < m → m < p + 2 * 12 → ¬ m.Prime :=
  ⟨1669, by norm_num, by norm_num, fun m h1 h2 => by interval_cases m <;> norm_num⟩

/-- A prime gap of exactly `26`: `2477` and `2503`. -/
lemma gap_13 : ∃ p : ℕ, p.Prime ∧ (p + 2 * 13).Prime ∧
    ∀ m : ℕ, p < m → m < p + 2 * 13 → ¬ m.Prime :=
  ⟨2477, by norm_num, by norm_num, fun m h1 h2 => by interval_cases m <;> norm_num⟩

/-- A prime gap of exactly `28`: `2971` and `2999`. -/
lemma gap_14 : ∃ p : ℕ, p.Prime ∧ (p + 2 * 14).Prime ∧
    ∀ m : ℕ, p < m → m < p + 2 * 14 → ¬ m.Prime :=
  ⟨2971, by norm_num, by norm_num, fun m h1 h2 => by interval_cases m <;> norm_num⟩

/-- A prime gap of exactly `30`: `4297` and `4327`. -/
lemma gap_15 : ∃ p : ℕ, p.Prime ∧ (p + 2 * 15).Prime ∧
    ∀ m : ℕ, p < m → m < p + 2 * 15 → ¬ m.Prime :=
  ⟨4297, by norm_num, by norm_num, fun m h1 h2 => by interval_cases m <;> norm_num⟩

/-- A prime gap of exactly `32`: `5591` and `5623`. -/
lemma gap_16 : ∃ p : ℕ, p.Prime ∧ (p + 2 * 16).Prime ∧
    ∀ m : ℕ, p < m → m < p + 2 * 16 → ¬ m.Prime :=
  ⟨5591, by norm_num, by norm_num, fun m h1 h2 => by interval_cases m <;> norm_num⟩

/-- A prime gap of exactly `34`: `1327` and `1361`. -/
lemma gap_17 : ∃ p : ℕ, p.Prime ∧ (p + 2 * 17).Prime ∧
    ∀ m : ℕ, p < m → m < p + 2 * 17 → ¬ m.Prime :=
  ⟨1327, by norm_num, by norm_num, fun m h1 h2 => by interval_cases m <;> norm_num⟩

/-- A prime gap of exactly `36`: `9551` and `9587`. -/
lemma gap_18 : ∃ p : ℕ, p.Prime ∧ (p + 2 * 18).Prime ∧
    ∀ m : ℕ, p < m → m < p + 2 * 18 → ¬ m.Prime :=
  ⟨9551, by norm_num, by norm_num, fun m h1 h2 => by interval_cases m <;> norm_num⟩

/-- A prime gap of exactly `38`: `30593` and `30631`. -/
lemma gap_19 : ∃ p : ℕ, p.Prime ∧ (p + 2 * 19).Prime ∧
    ∀ m : ℕ, p < m → m < p + 2 * 19 → ¬ m.Prime :=
  ⟨30593, by norm_num, by norm_num, fun m h1 h2 => by interval_cases m <;> norm_num⟩

/-- A prime gap of exactly `40`: `19333` and `19373`. -/
lemma gap_20 : ∃ p : ℕ, p.Prime ∧ (p + 2 * 20).Prime ∧
    ∀ m : ℕ, p < m → m < p + 2 * 20 → ¬ m.Prime :=
  ⟨19333, by norm_num, by norm_num, fun m h1 h2 => by interval_cases m <;> norm_num⟩

/-- A prime gap of exactly `42`: `16141` and `16183`. -/
lemma gap_21 : ∃ p : ℕ, p.Prime ∧ (p + 2 * 21).Prime ∧
    ∀ m : ℕ, p < m → m < p + 2 * 21 → ¬ m.Prime :=
  ⟨16141, by norm_num, by norm_num, fun m h1 h2 => by interval_cases m <;> norm_num⟩

/-- A prime gap of exactly `44`: `15683` and `15727`. -/
lemma gap_22 : ∃ p : ℕ, p.Prime ∧ (p + 2 * 22).Prime ∧
    ∀ m : ℕ, p < m → m < p + 2 * 22 → ¬ m.Prime :=
  ⟨15683, by norm_num, by norm_num, fun m h1 h2 => by interval_cases m <;> norm_num⟩

/-- A prime gap of exactly `46`: `81463` and `81509`. -/
lemma gap_23 : ∃ p : ℕ, p.Prime ∧ (p + 2 * 23).Prime ∧
    ∀ m : ℕ, p < m → m < p + 2 * 23 → ¬ m.Prime :=
  ⟨81463, by norm_num, by norm_num, fun m h1 h2 => by interval_cases m <;> norm_num⟩

/-- A prime gap of exactly `48`: `28229` and `28277`. -/
lemma gap_24 : ∃ p : ℕ, p.Prime ∧ (p + 2 * 24).Prime ∧
    ∀ m : ℕ, p < m → m < p + 2 * 24 → ¬ m.Prime :=
  ⟨28229, by norm_num, by norm_num, fun m h1 h2 => by interval_cases m <;> norm_num⟩

/-- A prime gap of exactly `50`: `31907` and `31957`. -/
lemma gap_25 : ∃ p : ℕ, p.Prime ∧ (p + 2 * 25).Prime ∧
    ∀ m : ℕ, p < m → m < p + 2 * 25 → ¬ m.Prime :=
  ⟨31907, by norm_num, by norm_num, fun m h1 h2 => by interval_cases m <;> norm_num⟩

/-- A prime gap of exactly `52`: `19609` and `19661`. -/
lemma gap_26 : ∃ p : ℕ, p.Prime ∧ (p + 2 * 26).Prime ∧
    ∀ m : ℕ, p < m → m < p + 2 * 26 → ¬ m.Prime :=
  ⟨19609, by norm_num, by norm_num, fun m h1 h2 => by interval_cases m <;> norm_num⟩

/-- A prime gap of exactly `54`: `35617` and `35671`. -/
lemma gap_27 : ∃ p : ℕ, p.Prime ∧ (p + 2 * 27).Prime ∧
    ∀ m : ℕ, p < m → m < p + 2 * 27 → ¬ m.Prime :=
  ⟨35617, by norm_num, by norm_num, fun m h1 h2 => by interval_cases m <;> norm_num⟩

/-- A prime gap of exactly `56`: `82073` and `82129`. -/
lemma gap_28 : ∃ p : ℕ, p.Prime ∧ (p + 2 * 28).Prime ∧
    ∀ m : ℕ, p < m → m < p + 2 * 28 → ¬ m.Prime :=
  ⟨82073, by norm_num, by norm_num, fun m h1 h2 => by interval_cases m <;> norm_num⟩

/-- A prime gap of exactly `58`: `44293` and `44351`. -/
lemma gap_29 : ∃ p : ℕ, p.Prime ∧ (p + 2 * 29).Prime ∧
    ∀ m : ℕ, p < m → m < p + 2 * 29 → ¬ m.Prime :=
  ⟨44293, by norm_num, by norm_num, fun m h1 h2 => by interval_cases m <;> norm_num⟩

/-- A prime gap of exactly `60`: `43331` and `43391`. -/
lemma gap_30 : ∃ p : ℕ, p.Prime ∧ (p + 2 * 30).Prime ∧
    ∀ m : ℕ, p < m → m < p + 2 * 30 → ¬ m.Prime :=
  ⟨43331, by norm_num, by norm_num, fun m h1 h2 => by interval_cases m <;> norm_num⟩

/-- A prime gap of exactly `62`: `34061` and `34123`. -/
lemma gap_31 : ∃ p : ℕ, p.Prime ∧ (p + 2 * 31).Prime ∧
    ∀ m : ℕ, p < m → m < p + 2 * 31 → ¬ m.Prime :=
  ⟨34061, by norm_num, by norm_num, fun m h1 h2 => by interval_cases m <;> norm_num⟩

/-- A prime gap of exactly `64`: `89689` and `89753`. -/
lemma gap_32 : ∃ p : ℕ, p.Prime ∧ (p + 2 * 32).Prime ∧
    ∀ m : ℕ, p < m → m < p + 2 * 32 → ¬ m.Prime :=
  ⟨89689, by norm_num, by norm_num, fun m h1 h2 => by interval_cases m <;> norm_num⟩

/-- A prime gap of exactly `66`: `162143` and `162209`. -/
lemma gap_33 : ∃ p : ℕ, p.Prime ∧ (p + 2 * 33).Prime ∧
    ∀ m : ℕ, p < m → m < p + 2 * 33 → ¬ m.Prime :=
  ⟨162143, by norm_num, by norm_num, fun m h1 h2 => by interval_cases m <;> norm_num⟩

/-- A prime gap of exactly `68`: `134513` and `134581`. -/
lemma gap_34 : ∃ p : ℕ, p.Prime ∧ (p + 2 * 34).Prime ∧
    ∀ m : ℕ, p < m → m < p + 2 * 34 → ¬ m.Prime :=
  ⟨134513, by norm_num, by norm_num, fun m h1 h2 => by interval_cases m <;> norm_num⟩

/-- A prime gap of exactly `70`: `173359` and `173429`. -/
lemma gap_35 : ∃ p : ℕ, p.Prime ∧ (p + 2 * 35).Prime ∧
    ∀ m : ℕ, p < m → m < p + 2 * 35 → ¬ m.Prime :=
  ⟨173359, by norm_num, by norm_num, fun m h1 h2 => by interval_cases m <;> norm_num⟩

/-- A prime gap of exactly `72`: `31397` and `31469`. -/
lemma gap_36 : ∃ p : ℕ, p.Prime ∧ (p + 2 * 36).Prime ∧
    ∀ m : ℕ, p < m → m < p + 2 * 36 → ¬ m.Prime :=
  ⟨31397, by norm_num, by norm_num, fun m h1 h2 => by interval_cases m <;> norm_num⟩

/-- Every even gap `2k ≤ 72` occurs between consecutive primes. -/
theorem small_gaps : ∀ k : ℕ, 1 ≤ k → k ≤ 36 → ∃ p : ℕ, p.Prime ∧ (p + 2 * k).Prime ∧
    ∀ m : ℕ, p < m → m < p + 2 * k → ¬ m.Prime := by
  intro k hk1 hk2
  interval_cases k
  · exact gap_1
  · exact gap_2
  · exact gap_3
  · exact gap_4
  · exact gap_5
  · exact gap_6
  · exact gap_7
  · exact gap_8
  · exact gap_9
  · exact gap_10
  · exact gap_11
  · exact gap_12
  · exact gap_13
  · exact gap_14
  · exact gap_15
  · exact gap_16
  · exact gap_17
  · exact gap_18
  · exact gap_19
  · exact gap_20
  · exact gap_21
  · exact gap_22
  · exact gap_23
  · exact gap_24
  · exact gap_25
  · exact gap_26
  · exact gap_27
  · exact gap_28
  · exact gap_29
  · exact gap_30
  · exact gap_31
  · exact gap_32
  · exact gap_33
  · exact gap_34
  · exact gap_35
  · exact gap_36

/-- Main: `k ≤ 36` is proved, `37 ≤ k ≤ 53` is `H1`, `k ≥ 54` is `H2`. -/
theorem main : H1 → H2 → OMA.R_Erdos853_erdos_853_parts_i_R1.H2 := by
  intro h1 h2 k hk
  rcases (show k ≤ 36 ∨ (37 ≤ k ∧ k ≤ 53) ∨ 54 ≤ k by omega) with h | ⟨h3, h4⟩ | h5
  · exact small_gaps k hk h
  · exact h1 k h3 h4
  · exact h2 k h5

end OMA.R_Erdos853_erdos_853_parts_i_R1_H2_R1
