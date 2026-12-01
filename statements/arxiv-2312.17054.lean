import Mathlib

/-!
# Some unimodal sequences of Kronecker coefficients

Source: https://arxiv.org/abs/2312.17054
Authors: Alimzhan Amanov and Damir Yeliussizov
Credit: @marcusbuffett

Conjecture 1.2. Adding (or removing) the same number of rows of length
`k` in every partition gives a unimodal sequence over the stated interval.
-/

namespace OMA.S_arxiv_2312_17054

/-- Vandermonde factor of a partition in beta-number notation. -/
def betaVandermonde : List ℕ → ℕ
  | [] => 1
  | b :: bs => (bs.map fun c => max b c - min b c).prod * betaVandermonde bs

/-- Hook-length formula in beta coordinates. -/
def degreeAtIdentity (beta : List ℕ) (m : ℕ) : ℕ :=
  m.factorial * betaVandermonde beta / (beta.map Nat.factorial).prod

/-- Multiplicity of a remaining partition in the signed rim-hook expansion. -/
def addMultiplicity (beta : List ℕ) (w : ℤ) :
    List (List ℕ × ℤ) → List (List ℕ × ℤ)
  | [] => [(beta, w)]
  | (other, v) :: rest =>
      if beta == other then (other, v + w) :: rest
      else (other, v) :: addMultiplicity beta w rest

/-- Inserting into a sorted beta list gives a canonical state key. -/
def insertBead (b : ℕ) : List ℕ → List ℕ
  | [] => [b]
  | a :: as => if b ≤ a then b :: a :: as else a :: insertBead b as

def sortBeads (beta : List ℕ) : List ℕ :=
  beta.foldr insertBead []

/-- A step of Murnaghan–Nakayama, combining paths to the same diagram.
Moving a bead by `r` with a vacant destination removes a rim hook of length
`r`. The number of intervening beads is the hook height minus one. -/
def removeHooks (r : ℕ) (states : List (List ℕ × ℤ)) : List (List ℕ × ℤ) :=
  states.foldl (fun next (beta, w) =>
    if w == 0 then next else
      beta.foldl (fun next b =>
        let hole := b - r
        if r ≤ b && !beta.contains hole then
          let sign := (-1 : ℤ) ^ (beta.countP fun j => hole < j && j < b)
          let remaining := insertBead hole (beta.erase b)
          addMultiplicity remaining (sign * w) next
        else next) next) []

/-- The Murnaghan–Nakayama character on a decreasing cycle type.
After removing the nontrivial cycles we use the hook-length formula. -/
def rimHookCharacter (beta cycle : List ℕ) : ℤ :=
  let nontrivial := cycle.takeWhile (1 < ·)
  let fixed := cycle.length - nontrivial.length
  let states := nontrivial.foldl (fun states r => removeHooks r states) [(sortBeads beta, 1)]
  (states.map fun (b, w) => w * (degreeAtIdentity b fixed : ℤ)).sum

/-- Beta numbers of the transpose of a partition with at most `k` columns. -/
def transposedBeta (k : ℕ) (part : List ℕ) : List ℕ :=
  (List.range k).map fun i => k - (i + 1) + part.countP (fun r => i < r)

/-- The centralizer order of the given cycle type. -/
def centralizerOrder (cycle : List ℕ) : ℕ :=
  (cycle.eraseDups.map fun r => r ^ cycle.count r * (cycle.count r).factorial).prod

/-- One conjugacy-class term in the inner product. Conjugating each Young
diagram tensors its character with sign, accounting for the parity factor. -/
def classContribution (groupOrder : ℕ) (betas : List (List ℕ)) (cycle : List ℕ) : ℤ :=
  let sign := (-1 : ℤ) ^ ((cycle.sum - cycle.length) * betas.length)
  (↑(groupOrder / centralizerOrder cycle) : ℤ) * sign *
    (betas.map fun beta => rimHookCharacter beta cycle).prod

/-- Sum over all decreasing cycle types extending a given initial.
Every cycle consumes at least one unit, so the initial fuel is the degree. -/
def classSum (groupOrder : ℕ) (betas : List (List ℕ)) :
    ℕ → ℕ → ℕ → List ℕ → ℤ
  | _, 0, _, initial => classContribution groupOrder betas initial
  | 0, _ + 1, _, _ => 0
  | fuel + 1, weight + 1, cap, initial =>
      ((List.range' 1 (min (weight + 1) cap)).map fun r =>
        classSum groupOrder betas fuel (weight + 1 - r) r (initial ++ [r])).sum

/-- The multiplicity of the trivial character in the tensor product,
computed as its character inner product over the conjugacy classes. -/
def kronecker (k m d : ℕ) (parts : Fin d → List ℕ) : ℚ :=
  let betas := List.ofFn fun i => transposedBeta k (parts i)
  ((classSum m.factorial betas m m m [] : ℤ) : ℚ) / (m.factorial : ℚ)

/-- A negative index removes full rows, a nonnegative one adds them. -/
def shiftRows (k : ℕ) (n : ℤ) (part : List ℕ) : List ℕ :=
  if n < 0 then part.drop (-n).toNat else List.replicate n.toNat k ++ part

def shiftedCoefficient (k d : ℕ) (parts : Fin d → List ℕ) (n : ℤ) : ℚ :=
  let shifted := fun i => shiftRows k n (parts i)
  let weight := if hd : 0 < d then (shifted ⟨0, hd⟩).sum else 0
  kronecker k weight d shifted

def UnimodalOn (f : ℤ → ℚ) (a b : ℤ) : Prop :=
  ∃ t : ℤ, a ≤ t ∧ t ≤ b ∧
    (∀ i : ℤ, a ≤ i → i < t → f i ≤ f (i + 1)) ∧
    (∀ i : ℤ, t ≤ i → i < b → f (i + 1) ≤ f i)

theorem main :
    ∀ (d k m : ℕ) (parts : Fin d → List ℕ),
      ∀ (hd : 3 ≤ d), Odd d → Even k → m ≤ k ^ d / 2 →
      (∀ i, (parts i).sum = m ∧ (parts i).Pairwise (· ≥ ·) ∧
        ∀ r ∈ parts i, 0 < r ∧ r ≤ k) →
      let a := Finset.univ.sup fun i => (parts i).length
      let b := Finset.univ.inf' (Finset.univ_nonempty_iff.mpr (show Nonempty (Fin d) from
        ⟨⟨0, by omega⟩⟩)) fun i => (parts i).count k
      UnimodalOn (shiftedCoefficient k d parts) (-(b : ℤ)) ((k ^ (d - 1) : ℕ) - (a : ℤ)) := by
  sorry

end OMA.S_arxiv_2312_17054
