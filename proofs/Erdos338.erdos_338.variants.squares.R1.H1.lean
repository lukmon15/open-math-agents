import OMAReductions.R_Erdos338_erdos_338_variants_squares_R1

open Multiset
-- Step of the squares variant of Erdős Problem 338. Credit: @happycamper.
namespace OMA.Squares338

open Erdos338 Filter

lemma orderAtMostFour : HasOrder (Set.range fun k : ℕ => k ^ 2) 4 := by
  apply Filter.Eventually.of_forall
  intro n
  obtain ⟨a, b, c, d, h⟩ := Nat.sum_four_squares n
  refine ⟨{a ^ 2, b ^ 2, c ^ 2, d ^ 2}, ?_, ?_, ?_⟩
  · intro x hx
    simp only [insert_eq_cons, mem_cons, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> exact ⟨_, rfl⟩
  · simp [insert_eq_cons]
  · simpa [insert_eq_cons, Nat.add_assoc] using h

theorem squareResidue (x : Nat) :
    x ^ 2 % 8 = 0 ∨ x ^ 2 % 8 = 1 ∨ x ^ 2 % 8 = 4 := by
  have residues : ∀ r : Fin 8,
      r.val ^ 2 % 8 = 0 ∨ r.val ^ 2 % 8 = 1 ∨ r.val ^ 2 % 8 = 4 := by decide
  simpa only [← Nat.pow_mod] using residues ⟨x % 8, Nat.mod_lt _ (by decide)⟩

theorem threeSquaresMissSeven (a b c n : Nat) :
    a ^ 2 + (b ^ 2 + c ^ 2) ≠ 8 * n + 7 := by
  rcases squareResidue a with ha | ha | ha <;>
    rcases squareResidue b with hb | hb | hb <;>
    rcases squareResidue c with hc | hc | hc <;> omega

lemma fourLeOrder (k : ℕ) (hk : HasOrder (Set.range fun j : ℕ => j ^ 2) k) : 4 ≤ k := by
  by_contra! hlt
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hk
  obtain ⟨S, hS, hcard, hsum⟩ := hN (8 * N + 7) (by omega)
  -- Pad a representation of length at most three with zero squares.
  let T := S + replicate (3 - S.card) 0
  have hTcard : T.card = 3 := by
    simp only [T, card_add, card_replicate]
    omega
  have hTsq (x : ℕ) (hx : x ∈ T) : x ∈ Set.range fun j : ℕ => j ^ 2 := by
    rcases mem_add.mp hx with hs | hz
    · exact hS x hs
    · exact ⟨0, by simp [eq_of_mem_replicate hz]⟩
  have hTsum : T.sum = 8 * N + 7 := by simpa [T] using hsum
  obtain ⟨x, y, z, hT⟩ := card_eq_three.mp hTcard
  obtain ⟨a, ha⟩ := hTsq x (by simp [hT, insert_eq_cons])
  obtain ⟨b, hb⟩ := hTsq y (by simp [hT, insert_eq_cons])
  obtain ⟨c, hc⟩ := hTsq z (by simp [hT, insert_eq_cons])
  have h : a ^ 2 + (b ^ 2 + c ^ 2) = 8 * N + 7 := by
    simpa [hT, insert_eq_cons, ha, hb, hc] using hTsum
  exact threeSquaresMissSeven a b c N h

end OMA.Squares338

theorem OMA.solution : OMA.R_Erdos338_erdos_338_variants_squares_R1.H1 := by
  change Erdos338.basisOrder (Set.range fun k : ℕ => k ^ 2) = 4
  unfold Erdos338.basisOrder
  exact le_antisymm (iInf₂_le 4 OMA.Squares338.orderAtMostFour)
    (le_iInf₂ fun k hk => by exact_mod_cast OMA.Squares338.fourLeOrder k hk)
