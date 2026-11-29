import TriangleMatrixScan

namespace GraphIsoResearch.TriangleCounterProgram

/-- These are the only unbounded objects the controller mutates. -/
inductive Counter
  | size | outer | middle | inner | rowI | rowJ | columnJ | columnK | index
  deriving DecidableEq

inductive Bit
  | first | second | third
  deriving DecidableEq

instance : Fintype Counter :=
  ⟨{.size, .outer, .middle, .inner, .rowI, .rowJ, .columnJ, .columnK, .index},
    fun r => by cases r <;> decide⟩

instance : Fintype Bit := ⟨{.first, .second, .third}, fun b => by cases b <;> decide⟩

structure State where
  reg : Counter → ℕ
  bit : Bit → Bool
  found : Bool

def write (s : State) (r : Counter) (k : ℕ) : State :=
  {s with reg := Function.update s.reg r k}

/-- A fixed, finite syntax of unary counter operations. A repeat has a
statically assigned countdown register, disjoint from its body's writes. -/
inductive Code
  | empty
  | seq (first second : Code)
  | inc (r : Counter)
  | clear (r : Counter)
  | addCopy (src dst : Counter)
  | read (b : Bit)
  | record
  | repeat (remaining : Counter) (body : Code)

infixr:60 " ;; " => Code.seq

/-- Execute a countdown loop. The leading transition tests and decrements the
counter; the exhaustion test takes one final transition. -/
def repeatRun (r : Counter) (body : State → State × ℕ) : ℕ → State → State × ℕ
  | 0, s => (s, 1)
  | k+1, s =>
    let a := body (write s r k)
    let b := repeatRun r body k a.1
    (b.1, 1+a.2+b.2)

/-- Costed interpretation. Clear and preserving add-copy are unary stack
macros; read consumes the unary offset and restores the matrix tape. -/
def run (bits : List Bool) : Code → State → State × ℕ
  | .empty, s => (s, 0)
  | .seq p q, s =>
    let a := run bits p s
    let b := run bits q a.1
    (b.1, a.2+b.2)
  | .inc r, s => (write s r (s.reg r+1), 1)
  | .clear r, s => (write s r 0, s.reg r+1)
  | .addCopy src dst, s => (write s dst (s.reg dst+s.reg src), 2*s.reg src+2)
  | .read b, s =>
    let k := s.reg .index
    ({write s .index 0 with bit := Function.update s.bit b (TriangleMatrixScan.atOffset bits k)},
      k + min k bits.length + 3)
  | .record, s => ({s with found := s.found || (s.bit .first && s.bit .second && s.bit .third)},1)
  | .repeat r body, s => repeatRun r (run bits body) (s.reg r) s

/-- Read the three edges at the current coordinates and advance the inner index. -/
def test : Code :=
  .addCopy .rowI .index ;; .addCopy .columnJ .index ;; .read .first ;;
  .addCopy .rowI .index ;; .addCopy .columnK .index ;; .read .second ;;
  .addCopy .rowJ .index ;; .addCopy .columnK .index ;; .read .third ;;
  .record ;; .inc .columnK

def middleStep : Code :=
  .addCopy .size .inner ;; .repeat .inner test ;;
  .clear .columnK ;; .inc .columnJ ;; .addCopy .size .rowJ

def outerStep : Code :=
  .addCopy .size .middle ;; .repeat .middle middleStep ;;
  .clear .columnJ ;; .clear .rowJ ;; .addCopy .size .rowI

def program : Code := .addCopy .size .outer ;; .repeat .outer outerStep

/-- A finite controller starts with only its size counter populated. -/
def initial (n : ℕ) : State := ⟨Function.update (fun _ => 0) .size n, fun _ => false, false⟩

private def rowTest (n : ℕ) (bits : List Bool) (i j k : ℕ) : Bool :=
  TriangleMatrixScan.atOffset bits (i*n+j) &&
    TriangleMatrixScan.atOffset bits (i*n+k) &&
    TriangleMatrixScan.atOffset bits (j*n+k)

private def acc (count start : ℕ) (test : ℕ → Bool) : Bool :=
  (List.range count).any (fun offset => test (start+offset))

private theorem acc_zero (start : ℕ) (test : ℕ → Bool) :
    acc 0 start test = false := rfl

private theorem acc_succ (count start : ℕ) (test : ℕ → Bool) :
    acc (count+1) start test = (test start || acc count (start+1) test) := by

  simp only [acc, List.range_succ_eq_map, List.any_cons, List.any_map, Nat.add_zero]
  congr 1
  apply List.any_congr rfl
  intro x
  change test (start + (x+1)) = test (start+1+x)
  congr 1
  omega

private def bank (n a b c r q j k x : ℕ) : Counter → ℕ
  | .size => n
  | .outer => a
  | .middle => b
  | .inner => c
  | .rowI => r
  | .rowJ => q
  | .columnJ => j
  | .columnK => k
  | .index => x

private def normal (n a b c r q j k x : ℕ) (f : Bit → Bool) (hit : Bool) : State :=
  ⟨bank n a b c r q j k x, f, hit⟩

private theorem state_ext {s t : State} (hreg : s.reg = t.reg) (hbit : s.bit = t.bit)
    (hhit : s.found = t.found) : s = t := by
  cases s; cases t; congr

private theorem test_value (n a b c i j k : ℕ) (bits : List Bool) (f : Bit → Bool) (hit : Bool) :
    ∃ flags, (run bits test (normal n a b c (i*n) (j*n) j k 0 f hit)).1 =
      normal n a b c (i*n) (j*n) j (k+1) 0 flags (hit || rowTest n bits i j k) := by
  refine ⟨_, state_ext ?_ rfl ?_⟩
  · funext r
    cases r <;> simp [test, run, write, normal, bank, Function.update]
  · simp [test, run, write, normal, bank, Function.update, rowTest]

private theorem repeat_spec (r : Counter) (body : State → State × ℕ)
    (shape : ℕ → ℕ → (Bit → Bool) → Bool → State) (p : ℕ → Bool)
    (n B : ℕ)
    (dec : ∀ a j f h, write (shape (a+1) j f h) r a = shape a j f h)
    (step : ∀ a j f h, j < n → ∃ flags,
      (body (shape a j f h)).1 = shape a (j+1) flags (h || p j) ∧
        (body (shape a j f h)).2 ≤ B)
    (count start : ℕ) (hbound : start+count ≤ n) (f : Bit → Bool) (hit : Bool) :
    ∃ flags,
      (repeatRun r body count (shape count start f hit)).1 =
        shape 0 (start+count) flags (hit || acc count start p) ∧
      (repeatRun r body count (shape count start f hit)).2 ≤ count*(B+1)+1 := by
  induction count generalizing start f hit with
  | zero => exact ⟨f, by simp [repeatRun, acc_zero]⟩
  | succ count ih =>
    obtain ⟨flags, hv, ht⟩ := step count start f hit (by omega)
    obtain ⟨flags', hv', ht'⟩ := ih (start+1) (by omega) flags (hit || p start)
    have he : start+1+count = start+(count+1) := by omega
    refine ⟨flags', ?_, ?_⟩
    · simp only [repeatRun, dec, hv, hv', he, acc_succ, Bool.or_assoc]
    · simp only [repeatRun, dec, hv, Nat.succ_mul]
      omega

/-- Weighted microstep bound for a single three-read operation. -/
def testBudget (n : ℕ) : ℕ := 32*(n+1)^2

private theorem test_cost (n a b c i j k : ℕ) (bits : List Bool) (f : Bit → Bool) (hit : Bool)
    (hi : i < n) (hj : j < n) (hk : k < n) :
    (run bits test (normal n a b c (i*n) (j*n) j k 0 f hit)).2 ≤ testBudget n := by
  have hi' := Nat.mul_le_mul_right n (show i ≤ n by omega)
  have hj' := Nat.mul_le_mul_right n (show j ≤ n by omega)
  have hb : testBudget n = 32*(n*n)+64*n+32 := by unfold testBudget; ring
  rw [hb]
  simp [test, run, write, normal, bank, Function.update]
  omega

private theorem innerLoop (n a b i j count start : ℕ) (bits : List Bool)
    (f : Bit → Bool) (hit : Bool) (hi : i < n) (hj : j < n) (h : start+count ≤ n) :
    ∃ flags,
      (repeatRun .inner (run bits test) count
        (normal n a b count (i*n) (j*n) j start 0 f hit)).1 =
        normal n a b 0 (i*n) (j*n) j (start+count) 0 flags
          (hit || acc count start (rowTest n bits i j)) ∧
      (repeatRun .inner (run bits test) count
        (normal n a b count (i*n) (j*n) j start 0 f hit)).2 ≤
        count*(testBudget n+1)+1 := by
  apply repeat_spec .inner _ (fun c k fs h => normal n a b c (i*n) (j*n) j k 0 fs h)
    (rowTest n bits i j) n (testBudget n) _ _ count start h f hit
  · intro t k fs h
    refine state_ext ?_ rfl rfl
    funext r
    cases r <;> rfl
  · intro c k fs h hk
    obtain ⟨flags, hf⟩ := test_value n a b c i j k bits fs h
    exact ⟨flags, hf, test_cost n a b c i j k bits fs h hi hj hk⟩

private def rowHit (n : ℕ) (bits : List Bool) (i j : ℕ) : Bool :=
  acc n 0 (rowTest n bits i j)

def middleBudget (n : ℕ) : ℕ := n*(testBudget n+1) + 5*n + 7

private def middleTail : Code := .clear .columnK ;; .inc .columnJ ;; .addCopy .size .rowJ

private theorem middle_value (n a b i j : ℕ) (bits : List Bool) (f : Bit → Bool) (hit : Bool)
    (hi : i < n) (hj : j < n) :
    ∃ flags,
      (run bits middleStep (normal n a b 0 (i*n) (j*n) j 0 0 f hit)).1 =
        normal n a b 0 (i*n) ((j+1)*n) (j+1) 0 0 flags (hit || rowHit n bits i j) ∧
      (run bits middleStep (normal n a b 0 (i*n) (j*n) j 0 0 f hit)).2 ≤ middleBudget n := by
  let x := normal n a b 0 (i*n) (j*n) j 0 0 f hit
  let y := normal n a b n (i*n) (j*n) j 0 0 f hit
  let iter := repeatRun .inner (run bits test) n y
  obtain ⟨flags, hloop, hclock⟩ := innerLoop n a b i j n 0 bits f hit hi hj (by omega)
  have hl : iter.1 = normal n a b 0 (i*n) (j*n) j n 0 flags (hit || rowHit n bits i j) := by
    simpa only [iter, y, Nat.zero_add, rowHit] using hloop
  have ht : iter.2 ≤ n*(testBudget n+1)+1 := hclock
  have load : run bits (.addCopy .size .inner) x = (y, 2*n+2) := by
    refine Prod.ext ?_ rfl
    refine state_ext ?_ rfl rfl
    funext r
    cases r <;> simp [run, write, normal, bank, Function.update, x, y]
  have loop : run bits (.repeat .inner test) y = iter := rfl
  have tail : run bits middleTail iter.1 =
      (normal n a b 0 (i*n) ((j+1)*n) (j+1) 0 0 flags (hit || rowHit n bits i j),
        (n+1) + (1 + (2*n+2))) := by
    rw [hl]
    refine Prod.ext ?_ rfl
    refine state_ext ?_ rfl rfl
    funext r
    cases r <;> simp [middleTail, run, write, normal, bank, Function.update, Nat.add_mul]
  have whole : run bits middleStep x =
      let l := run bits (.addCopy .size .inner) x
      let p := run bits (.repeat .inner test) l.1
      let q := run bits middleTail p.1
      (q.1, l.2+(p.2+q.2)) := rfl
  simp only [load, loop, tail] at whole
  rw [whole]
  exact ⟨flags, rfl, by unfold middleBudget; omega⟩

private def planeHit (n : ℕ) (bits : List Bool) (i : ℕ) : Bool :=
  acc n 0 (rowHit n bits i)

private theorem middleLoop (n a i count start : ℕ) (bits : List Bool)
    (f : Bit → Bool) (hit : Bool) (hi : i < n) (h : start+count ≤ n) :
    ∃ flags,
      (repeatRun .middle (run bits middleStep) count
        (normal n a count 0 (i*n) (start*n) start 0 0 f hit)).1 =
        normal n a 0 0 (i*n) ((start+count)*n) (start+count) 0 0 flags
          (hit || acc count start (rowHit n bits i)) ∧
      (repeatRun .middle (run bits middleStep) count
        (normal n a count 0 (i*n) (start*n) start 0 0 f hit)).2 ≤
        count*(middleBudget n+1)+1 := by
  apply repeat_spec .middle _
    (fun c j fs h => normal n a c 0 (i*n) (j*n) j 0 0 fs h)
    (rowHit n bits i) n (middleBudget n) _ _ count start h f hit
  · intro c j fs h
    refine state_ext ?_ rfl rfl
    funext r
    cases r <;> rfl
  · intro c j fs h hj
    exact middle_value n a c i j bits fs h hi hj

def outerBudget (n : ℕ) : ℕ := n*(middleBudget n+1) + n*n + 5*n + 8

private def outerTail : Code := .clear .columnJ ;; .clear .rowJ ;; .addCopy .size .rowI

private theorem outer_value (n a i : ℕ) (bits : List Bool) (f : Bit → Bool) (hit : Bool)
    (hi : i < n) : ∃ flags,
    (run bits outerStep (normal n a 0 0 (i*n) 0 0 0 0 f hit)).1 =
      normal n a 0 0 ((i+1)*n) 0 0 0 0 flags (hit || planeHit n bits i) ∧
    (run bits outerStep (normal n a 0 0 (i*n) 0 0 0 0 f hit)).2 ≤ outerBudget n := by
  let x := normal n a 0 0 (i*n) 0 0 0 0 f hit
  let y := normal n a n 0 (i*n) 0 0 0 0 f hit
  let iter := repeatRun .middle (run bits middleStep) n y
  obtain ⟨flags, hloop, hclock⟩ := middleLoop n a i n 0 bits f hit hi (by omega)
  have hl : iter.1 = normal n a 0 0 (i*n) (n*n) n 0 0 flags (hit || planeHit n bits i) := by
    simpa only [iter, y, Nat.zero_mul, Nat.zero_add, planeHit] using hloop
  have ht : iter.2 ≤ n*(middleBudget n+1)+1 := by
    simpa only [iter, y, Nat.zero_mul] using hclock
  have load : run bits (.addCopy .size .middle) x = (y, 2*n+2) := by
    refine Prod.ext ?_ rfl
    refine state_ext ?_ rfl rfl
    funext r
    cases r <;> simp [run, write, normal, bank, Function.update, x, y]
  have loop : run bits (.repeat .middle middleStep) y = iter := rfl
  have tail : run bits outerTail iter.1 =
      (normal n a 0 0 ((i+1)*n) 0 0 0 0 flags (hit || planeHit n bits i),
        (n+1) + ((n*n+1) + (2*n+2))) := by
    rw [hl]
    refine Prod.ext ?_ rfl
    refine state_ext ?_ rfl rfl
    funext r
    cases r <;> simp [outerTail, run, write, normal, bank, Function.update, Nat.add_mul]
  have whole : run bits outerStep x =
      let l := run bits (.addCopy .size .middle) x
      let p := run bits (.repeat .middle middleStep) l.1
      let q := run bits outerTail p.1
      (q.1, l.2+(p.2+q.2)) := rfl
  simp only [load, loop, tail] at whole
  rw [whole]
  exact ⟨flags, rfl, by unfold outerBudget; omega⟩

private theorem outerLoop (n count start : ℕ) (bits : List Bool)
    (f : Bit → Bool) (hit : Bool) (h : start+count ≤ n) :
    ∃ flags,
      (repeatRun .outer (run bits outerStep) count
        (normal n count 0 0 (start*n) 0 0 0 0 f hit)).1 =
        normal n 0 0 0 ((start+count)*n) 0 0 0 0 flags
          (hit || acc count start (planeHit n bits)) ∧
      (repeatRun .outer (run bits outerStep) count
        (normal n count 0 0 (start*n) 0 0 0 0 f hit)).2 ≤
        count*(outerBudget n+1)+1 := by
  apply repeat_spec .outer _
    (fun c i fs h => normal n c 0 0 (i*n) 0 0 0 0 fs h)
    (planeHit n bits) n (outerBudget n) _ _ count start h f hit
  · intro c i fs h
    refine state_ext ?_ rfl rfl
    funext r
    cases r <;> rfl
  · intro c i fs h hi
    exact outer_value n c i bits fs h hi

/-- The operational upper bound in units of unary transfers, bit reads and
finite control transitions. It includes countdown tests and all loop resets. -/
def budget (n : ℕ) : ℕ := n*(outerBudget n+1) + 2*n + 3

theorem budget_polynomial (n : ℕ) :
    budget n = 32*n^5+64*n^4+39*n^3+13*n^2+11*n+3 := by
  unfold budget outerBudget middleBudget testBudget
  ring

private theorem program_spec (n : ℕ) (bits : List Bool) :
    (run bits program (initial n)).1.found = acc n 0 (planeHit n bits) ∧
    (run bits program (initial n)).1.reg = bank n 0 0 0 (n*n) 0 0 0 0 ∧
    (run bits program (initial n)).2 ≤ budget n := by
  let y := normal n n 0 0 0 0 0 0 0 (fun _ => false) false
  let iter := repeatRun .outer (run bits outerStep) n y
  obtain ⟨flags, hv, ht⟩ := outerLoop n n 0 bits (fun _ => false) false (by omega)
  have hc : iter.2 ≤ n*(outerBudget n+1)+1 := by
    simpa only [iter, y, Nat.zero_mul] using ht
  have hf : iter.1.found = acc n 0 (planeHit n bits) := by
    simpa only [normal, Bool.false_or, iter, y, Nat.zero_mul] using congrArg State.found hv
  have hreg : iter.1.reg = bank n 0 0 0 (n*n) 0 0 0 0 := by
    simpa only [normal, iter, y, Nat.zero_mul, Nat.zero_add]
      using congrArg State.reg hv
  have load : run bits (.addCopy .size .outer) (initial n) = (y,2*n+2) := by
    refine Prod.ext ?_ rfl
    refine state_ext ?_ rfl rfl
    funext r
    cases r <;> simp [run, write, normal, bank, Function.update, initial, y]
  have loop : run bits (.repeat .outer outerStep) y = iter := rfl
  have whole : run bits program (initial n) =
      let a := run bits (.addCopy .size .outer) (initial n)
      let b := run bits (.repeat .outer outerStep) a.1
      (b.1,a.2+b.2) := rfl
  simp only [load, loop] at whole
  rw [whole]
  exact ⟨hf, hreg, by unfold budget; omega⟩

private theorem acc_eq_finRange (n : ℕ) (test : ℕ → Bool) :
    acc n 0 test = (List.finRange n).any (fun i => test i.val) := by
  apply Bool.eq_iff_iff.mpr
  simp only [acc, List.any_eq_true, List.mem_range, List.mem_finRange,
    Nat.zero_add, true_and]
  exact ⟨fun ⟨i, hi, h⟩ => ⟨⟨i,hi⟩,h⟩, fun ⟨i,h⟩ => ⟨i.val,i.isLt,h⟩⟩

/-- The abstract controller computes precisely the pinned adjacency scan. -/
theorem run_correct (n : ℕ) (bits : List Bool) :
    (!(run bits program (initial n)).1.found) = TriangleMatrixScan.free n bits := by
  rw [(program_spec n bits).1]
  simp only [planeHit, rowHit, acc_eq_finRange, rowTest, TriangleMatrixScan.free]

theorem run_cost (n : ℕ) (bits : List Bool) :
    (run bits program (initial n)).2 ≤ budget n :=
  (program_spec n bits).2.2

/-- At exit only the size and final row offset need clearing. -/
theorem run_exit_bank (n : ℕ) (bits : List Bool) :
    (run bits program (initial n)).1.reg = bank n 0 0 0 (n*n) 0 0 0 0 :=
  (program_spec n bits).2.1

/-- Extend the scan by clearing both remaining counters. The physical caller
still owns the preserved matrix tape and performs the final Boolean output. -/
def cleanProgram : Code := program ;; .clear .rowI ;; .clear .size

theorem run_clean (n : ℕ) (bits : List Bool) :
    (run bits cleanProgram (initial n)).1.reg = (fun _ => 0) ∧
    (!(run bits cleanProgram (initial n)).1.found) = TriangleMatrixScan.free n bits ∧
    (run bits cleanProgram (initial n)).2 ≤ budget n + n*n + n + 2 := by
  let st := run bits program (initial n)
  change (write (write st.1 .rowI 0) .size 0).reg = (fun _ => 0) ∧
    (!st.1.found) = TriangleMatrixScan.free n bits ∧
    st.2 + ((st.1.reg .rowI + 1) + ((write st.1 .rowI 0).reg .size + 1)) ≤ _
  have h := run_exit_bank n bits
  change st.1.reg = _ at h
  refine ⟨?_, run_correct n bits, ?_⟩
  · funext r
    cases r <;> simp [write, h, bank, Function.update]
  · have hc : st.2 ≤ budget n := run_cost n bits
    simp only [write, Function.update_of_ne (by decide : Counter.size ≠ Counter.rowI),
      h, bank]
    omega

open OMA.S_wpc_graph_isomorphism_in_p

/-- Correctness on the official adjacency payload, including order zero. -/
theorem graph_correct (g : FiniteGraph) :
    (!(run (adjBits g) program (initial g.n)).1.found) = true ↔ g.graph.CliqueFree 3 := by
  rw [run_correct, TriangleMatrixScan.correct]

end GraphIsoResearch.TriangleCounterProgram
