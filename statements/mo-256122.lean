import Mathlib

/-!
# Euler Bricks in High Dimensions

Source: https://mathoverflow.net/questions/256122 (Pace Nielsen, 1 December 2016).
Credit: @lightsmite

The question: "It is a well-known and open problem to determine whether there exists a
rectangular cuboid where the distance from any corner to any other corner is an integer. Such a
beast, if it exists, is called an Euler brick. What happens if we work in larger dimensions? [...]
Do we know if there is no 4-dimensional Euler brick? How about 10-dimensional?"

`main` states the expected negative answer to both questions: there is no 4-dimensional and no
10-dimensional Euler brick in the sense of the question.

Formalization notes:
* The brick of dimension `n` is the box `[0, a 0] × ⋯ × [0, a (n-1)]` with positive side lengths.
  Its corners are the points whose coordinates are `0` or `a i`. Two corners differing exactly in
  the coordinates of a set `S` are at distance `√(∑ i ∈ S, a i ^ 2)`, and every set `S` arises.
  So the brick is an Euler brick in the sense of the question when every such sum is a perfect
  square. In particular (taking `S = {i}`) the side lengths are integers, so they are taken in `ℕ`.
  `S = ∅` (a corner and itself, distance `0`) is allowed, which adds nothing.
* This is the question's notion, where *all* corner distances (edges, all face diagonals of every
  dimension and the main diagonal) are integers; for `n = 3` it is what is usually called a
  perfect cuboid. It is stronger than the "Euler hyperbrick" of formal-conjectures
  (`Wikipedia/EulerBrick.lean`), which only asks for the two-dimensional face diagonals.
* A 10-dimensional brick restricts to a 4-dimensional one (keep four sides), so the second
  conjunct follows from the first; both are stated because the question asks both.
-/

namespace OMA.S_mo_256122

/-- The box with positive integer sides `a 0, …, a (n-1)` has all corner-to-corner distances
integers: for every set `S` of coordinates, `∑ i ∈ S, a i ^ 2` is a perfect square. -/
def IsEulerBrick (n : ℕ) (a : Fin n → ℕ) : Prop :=
  (∀ i, 0 < a i) ∧ ∀ S : Finset (Fin n), IsSquare (∑ i ∈ S, a i ^ 2)

theorem main :
    (¬ ∃ a : Fin 4 → ℕ, IsEulerBrick 4 a) ∧ (¬ ∃ a : Fin 10 → ℕ, IsEulerBrick 10 a) := by
  sorry

end OMA.S_mo_256122
