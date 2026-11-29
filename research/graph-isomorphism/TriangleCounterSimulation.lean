import TriangleCounterValidity
import Mathlib.Computability.StateTransition

namespace GraphIsoResearch.TriangleCounterSimulation

open TriangleCounterProgram StateTransition

/-- Every syntax occurrence gets disjoint labels. Two labels implement a
preserving copy, and three labels implement a read and its dispatch. -/
def Labels : Code → Type
  | .empty => Empty
  | .seq a b => Labels a ⊕ Labels b
  | .repeat _ body => Option (Labels body)
  | .addCopy .. => Bool
  | .read _ => Option Bool
  | _ => Unit

@[instance_reducible] private def finiteLabels : (c : Code) → Fintype (Labels c)
  | .empty => inferInstanceAs (Fintype Empty)
  | .inc _ | .clear _ | .record => inferInstanceAs (Fintype Unit)
  | .addCopy .. => inferInstanceAs (Fintype Bool)
  | .read _ => inferInstanceAs (Fintype (Option Bool))
  | .seq a b =>
    letI := finiteLabels a
    letI := finiteLabels b
    inferInstanceAs (Fintype (Labels a ⊕ Labels b))
  | .repeat _ body =>
    letI := finiteLabels body
    inferInstanceAs (Fintype (Option (Labels body)))

instance labelsFintype (c : Code) : Fintype (Labels c) := finiteLabels c

@[instance_reducible] private def decideLabels : (c : Code) → DecidableEq (Labels c)
  | .empty => inferInstanceAs (DecidableEq Empty)
  | .inc _ | .clear _ | .record => inferInstanceAs (DecidableEq Unit)
  | .addCopy .. => inferInstanceAs (DecidableEq Bool)
  | .read _ => inferInstanceAs (DecidableEq (Option Bool))
  | .seq a b =>
    letI := decideLabels a
    letI := decideLabels b
    inferInstanceAs (DecidableEq (Labels a ⊕ Labels b))
  | .repeat _ body =>
    letI := decideLabels body
    inferInstanceAs (DecidableEq (Option (Labels body)))

instance labelsDecidableEq (c : Code) : DecidableEq (Labels c) := decideLabels c

variable {L : Type}

/-- Entry label relative to a chosen continuation and an embedding of local
labels into the caller's label space. -/
def entry : (c : Code) → (Labels c ↪ L) → L → L
  | .empty, _, next => next
  | .seq a b, label, next =>
    entry a (Function.Embedding.inl.trans label)
      (entry b (Function.Embedding.inr.trans label) next)
  | .repeat _ _, labels, _ => labels none
  | .addCopy .., labels, _ => labels false
  | .read _, labels, _ => labels (some false)
  | .inc _, labels, _ | .clear _, labels, _ | .record, labels, _ => labels ()

/-- The structural compilation layer needs only a finite collection of
primitive implementations and their entry configuration constructor. -/
structure Backend (L σ I : Type) where
  config : L → State → σ
  step : (L → I) → σ → Option σ
  inc : Counter → L → I
  dec : Counter → L → L → I
  clear : Counter → L → L → I
  addCopy : Counter → Counter → (Bool ↪ L) → L → Bool → I
  read : Bit → (Option Bool ↪ L) → L → Option Bool → I
  record : L → I

variable {σ I : Type} (B : Backend L σ I)

/-- Generate code only on the labels reserved by this syntax occurrence. -/
def compile : (c : Code) → (Labels c ↪ L) → L → Labels c → I
  | .empty, _, _, l => Empty.elim l
  | .seq a b, labels, next, .inl l =>
    compile a (Function.Embedding.inl.trans labels)
      (entry b (Function.Embedding.inr.trans labels) next) l
  | .seq _ b, labels, next, .inr l =>
    compile b (Function.Embedding.inr.trans labels) next l
  | .repeat r body, labels, next, none =>
    B.dec r next (entry body (Function.Embedding.some.trans labels) (labels none))
  | .repeat _ body, labels, _, some l =>
    compile body (Function.Embedding.some.trans labels) (labels none) l
  | .inc r, _, next, _ => B.inc r next
  | .clear r, labels, next, _ => B.clear r (labels ()) next
  | .addCopy src dst, labels, next, l => B.addCopy src dst labels next l
  | .read b, labels, next, l => B.read b labels next l
  | .record, _, next, _ => B.record next


/-- A costed run reaches the specified configuration in exactly this many steps. -/
def Exact (f : σ → Option σ) (cost : ℕ) (a b : σ) : Prop :=
  (flip Option.bind f)^[cost] (some a) = some b

/-- Exact-cost contracts for the counter and matrix primitives on an arbitrary
surrounding program. -/
structure Sound (bits : List Bool) (p : L → I) : Prop where
  inc (r : Counter) (l next : L) (h : p l = B.inc r next) (s : State) :
    Exact (B.step p) 1 (B.config l s) (B.config next (run bits (.inc r) s).1)
  dec_zero (r : Counter) (l no yes : L) (h : p l = B.dec r no yes)
      (s : State) (hz : s.reg r = 0) :
    Exact (B.step p) 1 (B.config l s) (B.config no s)
  dec_succ (r : Counter) (l no yes : L) (h : p l = B.dec r no yes)
      (s : State) (k : ℕ) (hk : s.reg r = k+1) :
    Exact (B.step p) 1 (B.config l s) (B.config yes (write s r k))
  clear (r : Counter) (l next : L) (h : p l = B.clear r l next) (s : State) :
    Exact (B.step p) (run bits (.clear r) s).2
      (B.config l s) (B.config next (run bits (.clear r) s).1)
  addCopy (src dst : Counter) (ne : src ≠ dst) (ls : Bool ↪ L) (next : L)
      (h : ∀ l, p (ls l) = B.addCopy src dst ls next l) (s : State) :
    Exact (B.step p) (run bits (.addCopy src dst) s).2 (B.config (ls false) s)
      (B.config next (run bits (.addCopy src dst) s).1)
  read (b : Bit) (ls : Option Bool ↪ L) (next : L)
      (h : ∀ l, p (ls l) = B.read b ls next l) (s : State) :
    Exact (B.step p) (run bits (.read b) s).2 (B.config (ls (some false)) s)
      (B.config next (run bits (.read b) s).1)
  record (l next : L) (h : p l = B.record next) (s : State) :
    Exact (B.step p) 1 (B.config l s) (B.config next (run bits .record s).1)

private theorem sequence {f : σ → Option σ} {a z w : σ} {m n : ℕ}
    (h : Exact f m a z) (h' : Exact f n z w) : Exact f (m+n) a w := by
  unfold Exact at *
  rw [Nat.add_comm, Function.iterate_add_apply, h, h']

private theorem repeat_eval (bits : List Bool) (p : L → I) (S : Sound B bits p)
    (r : Counter) (loop bodyEntry next : L) (body : Code)
    (hdec : p loop = B.dec r next bodyEntry) (unt : r ∉ writes body)
    (runBody : ∀ s : State, Exact (B.step p) (run bits body s).2
      (B.config bodyEntry s) (B.config loop (run bits body s).1))
    (n : ℕ) (s : State) (hn : s.reg r = n) :
    Exact (B.step p) (repeatRun r (run bits body) n s).2 (B.config loop s)
      (B.config next (repeatRun r (run bits body) n s).1) := by
  induction n generalizing s with
  | zero => exact S.dec_zero r loop next bodyEntry hdec s hn
  | succ n ih =>
    let d := write s r n
    let a := run bits body d
    have hreg : a.1.reg r = n := by
      rw [show a.1.reg r = d.reg r from untouched bits body r unt d]
      simp [d, write]
    exact sequence (sequence (S.dec_succ r loop next bodyEntry hdec s n hn) (runBody d))
      (ih a.1 hreg)

/-- Compilation simulates every well-formed structured program within its
costed abstract budget, including the countdown loops. -/
theorem simulate (bits : List Bool) (p : L → I) (S : Sound B bits p)
    (c : Code) (validCode : valid c = true) (labels : Labels c ↪ L) (next : L)
    (agree : ∀ l, p (labels l) = compile B c labels next l) (s : State) :
    Exact (B.step p) (run bits c s).2 (B.config (entry c labels next) s)
      (B.config next (run bits c s).1) := by
  induction c generalizing next s with
  | empty => rfl
  | inc r => exact S.inc r _ next (agree ()) s
  | clear r => exact S.clear r _ next (agree ()) s
  | addCopy src dst =>
    exact S.addCopy src dst (by simpa [valid] using validCode) labels next agree s
  | read b => exact S.read b labels next agree s
  | record => exact S.record _ next (agree ()) s
  | seq a b ihA ihB =>
    have v : valid a = true ∧ valid b = true := by simpa [valid] using validCode
    let left := Function.Embedding.inl.trans labels
    let right := Function.Embedding.inr.trans labels
    let mid := entry b right next
    have ha : ∀ l, p (left l) = compile B a left mid l := fun l => agree (.inl l)
    have hb : ∀ l, p (right l) = compile B b right next l := fun l => agree (.inr l)
    exact sequence (ihA v.1 left mid ha s) (ihB v.2 right next hb (run bits a s).1)
  | «repeat» r body ih =>
    have v : r ∉ writes body ∧ valid body = true := by simpa [valid] using validCode
    let bodyLabels := Function.Embedding.some.trans labels
    let loop := labels none
    let start := entry body bodyLabels loop
    have hb : ∀ l, p (bodyLabels l) = compile B body bodyLabels loop l := fun l => agree (some l)
    exact repeat_eval B bits p S r loop start next body (agree none) v.1
      (fun s' => ih v.2 bodyLabels loop hb s') (s.reg r) s rfl

end GraphIsoResearch.TriangleCounterSimulation
