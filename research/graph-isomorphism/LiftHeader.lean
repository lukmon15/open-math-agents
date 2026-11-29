import Mathlib.Computability.Encoding
import Mathlib.Tactic

/-! A streaming bit-header transform for the size lift n ↦ 8n+14. -/
namespace GraphIsoResearch.LiftHeader
open Computability

def increment : List Bool → List Bool
  | [] => [true]
  | false :: xs => true :: xs
  | true :: xs => false :: increment xs

lemma increment_pos (p : PosNum) :
    increment (encodePosNum p) = encodePosNum p.succ := by
  induction p with
  | one => rfl
  | bit0 p ih => rfl
  | bit1 p ih => simp [encodePosNum, increment, PosNum.succ, ih]

theorem increment_encode (n : ℕ) : increment (encodeNat n) = encodeNat (n+1) := by
  unfold encodeNat
  rw [Nat.cast_add_one, Num.add_one]
  cases h : (n : Num) with
  | zero => rfl
  | pos p => exact increment_pos p

theorem lifted_header (n : ℕ) :
    encodeNat (8*n+14) = [false,true,true] ++ encodeNat (n+1) := by
  have hn : ((n+1 : ℕ) : Num) ≠ 0 := by
    intro h
    have := congrArg (fun x : Num => (x : ℕ)) h
    simp at this
  cases hp : ((n+1 : ℕ) : Num) with
  | zero => exact (hn hp).elim
  | pos p =>
    have hnval : (p : ℕ) = n+1 := by
      have h := congrArg (fun x : Num => (x : ℕ)) hp
      simpa using h.symm
    have he : ((8*n+14 : ℕ) : Num) = Num.pos (PosNum.bit0 (PosNum.bit1 (PosNum.bit1 p))) := by
      apply Num.to_nat_inj.mp
      simp only [Num.to_of_nat, Num.cast_pos, PosNum.cast_bit0, PosNum.cast_bit1]
      omega
    unfold encodeNat
    rw [he, hp]
    rfl

theorem stream_header (n : ℕ) :
    [false,true,true] ++ increment (encodeNat n) = encodeNat (8*n+14) := by
  rw [increment_encode, lifted_header]

end GraphIsoResearch.LiftHeader
