import MachinePairTransfer

namespace GraphIsoResearch.MachineDuplicate

open Turing.TM2 Function MachinePairTransfer

variable {K L S : Type} [DecidableEq K] {A : K → Type}

/-- Three distinguished stacks in a caller-owned bank. -/
def place3 (src left right : K) (base : ∀ k, List (A k))
    (xs : List (A src)) (ys : List (A left)) (zs : List (A right)) : ∀ k, List (A k) :=
  update (update (update base src xs) left ys) right zs

def code (src left right : K) (decode : A src → Bool)
    (encL : Bool → A left) (encR : Bool → A right) (loop next : L) : Stmt A L (S × Option Bool) :=
  .pop src (fun r x => (r.1, x.map decode))
    (.branch (fun r => r.2.isNone) (.goto (fun _ => next))
      (.push left (fun r => encL (r.2.getD false))
        (.push right (fun r => encR (r.2.getD false))
          (.load (fun r => (r.1,none)) (.goto (fun _ => loop))))))

variable {src left right : K}
variable (sl : src ≠ left) (sr : src ≠ right) (lr : left ≠ right)
variable (decode : A src → Bool) (encL : Bool → A left) (encR : Bool → A right)
variable (loop next : L) (program : L → Stmt A L (S × Option Bool))
variable (instruction : program loop = code src left right decode encL encR loop next)
include sl sr lr instruction

private theorem step_cons (caller : S) (base : ∀ k, List (A k)) (x : A src)
    (xs : List (A src)) (ys : List (A left)) (zs : List (A right)) :
    step program (atLabel loop caller (place3 src left right base (x::xs) ys zs)) =
      some (atLabel loop caller (place3 src left right base xs (encL (decode x)::ys)
        (encR (decode x)::zs))) := by
  change some (stepAux (program loop) _ _) = _
  rw [instruction]
  simp [code, stepAux, atLabel, place3, update_of_ne sl, update_of_ne sr, update_of_ne lr,
    update_of_ne sl.symm, update_of_ne lr.symm, ← update_comm sr,
    ← update_comm sl, ← update_comm lr, update_idem]

omit lr in
private theorem step_nil (caller : S) (base : ∀ k, List (A k))
    (ys : List (A left)) (zs : List (A right)) :
    step program (atLabel loop caller (place3 src left right base [] ys zs)) =
      some (atLabel next caller (place3 src left right base [] ys zs)) := by
  change some (stepAux (program loop) _ _) = _
  rw [instruction]
  simp [code, stepAux, atLabel, place3, update_of_ne sl, update_of_ne sr, ← update_comm sr,
    ← update_comm sl, update_idem]

theorem run (caller : S) (base : ∀ k, List (A k))
    (xs : List (A src)) (ys : List (A left)) (zs : List (A right)) :
    (flip Option.bind (step program))^[xs.length+1]
      (some (atLabel loop caller (place3 src left right base xs ys zs))) =
      some (atLabel next caller (place3 src left right base []
        (xs.reverse.map (encL ∘ decode) ++ ys) (xs.reverse.map (encR ∘ decode) ++ zs))) := by
  induction xs generalizing ys zs with
  | nil =>
    exact step_nil sl sr decode encL encR loop next program instruction caller base ys zs
  | cons x xs ih =>
    rw [List.length_cons, Nat.add_succ, Function.iterate_succ_apply]
    change (flip Option.bind (step program))^[xs.length+1] (step program (atLabel loop caller (place3 src left right base (x::xs) ys zs))) = _
    rw [step_cons sl sr lr decode encL encR loop next program instruction, ih]
    simp [List.reverse_cons]

omit sl sr lr instruction in
/-- Reverse the raw word once, then install two forward-order copies in disjoint
callee ports. All other stacks, including scratch, are empty upon return. -/
theorem install {raw tmp l r : K} (ht : raw ≠ tmp) (hl : tmp ≠ l) (hr : tmp ≠ r)
    (hd : l ≠ r) (readRaw : A raw ≃ Bool) (readTmp : A tmp ≃ Bool)
    (writeL : Bool → A l) (writeR : Bool → A r)
    (start copy doneLabel : L) (p : L → Stmt A L (S × Option Bool))
    (hstart : p start = MachinePairTransfer.code raw tmp readRaw readTmp.symm none start copy)
    (hcopy : p copy = code tmp l r readTmp writeL writeR copy doneLabel)
    (caller : S) (xs : List Bool) :
    (flip Option.bind (step p))^[(xs.length+1)+(xs.length+1)]
      (some (atLabel start caller (update (fun k => ([] : List (A k))) raw (xs.map readRaw.symm)))) =
      some (atLabel doneLabel caller
        (update (update (fun k => ([] : List (A k))) l (xs.map writeL)) r (xs.map writeR))) := by
  let empty : ∀ k, List (A k) := fun _ => []
  have first := MachinePairTransfer.run ht (⇑readRaw) (⇑readTmp.symm) none start copy p hstart
    caller empty (xs.map readRaw.symm) []
  have second := run hl hr hd (⇑readTmp) writeL writeR copy doneLabel p hcopy
    caller empty (xs.reverse.map readTmp.symm) [] []
  have hstartBank : place raw tmp empty (xs.map readRaw.symm) [] =
      update empty raw (xs.map readRaw.symm) := by
    unfold place
    rw [update_comm ht]
    change update (update empty tmp (empty tmp)) raw _ = _
    rw [update_eq_self]
  have mid : place raw tmp empty [] (xs.reverse.map readTmp.symm) =
      place3 tmp l r empty (xs.reverse.map readTmp.symm) [] [] := by
    unfold place place3
    change update (update empty raw (empty raw)) tmp _ = _
    rw [update_eq_self, update_comm hl, update_comm hr]
    change _ = update (update (update empty l (empty l)) r (empty r)) tmp _
    rw [update_eq_self, update_eq_self]
  have finish : ∀ ys zs, place3 tmp l r empty [] ys zs = update (update empty l ys) r zs := by
    intro ys zs
    unfold place3
    change update (update (update empty tmp (empty tmp)) l _) r _ = _
    rw [update_eq_self]
  have rev : (xs.map readRaw.symm).reverse.flatMap
      (fun a => word (⇑readTmp.symm) none (readRaw a)) = xs.reverse.map readTmp.symm := by
    calc
      _ = (xs.map readRaw.symm).reverse.map (fun v => readTmp.symm (readRaw v)) :=
        List.flatMap_pure_eq_map _ _
      _ = _ := by rw [← List.map_reverse, List.map_map]; simp [Function.comp_def]
  rw [List.length_map, hstartBank, rev, List.append_nil, mid] at first
  simp only [List.length_map,List.length_reverse,← List.map_reverse,List.reverse_reverse,List.map_map,
    List.append_nil] at second
  rw [finish] at second
  rw [Function.iterate_add_apply, first]
  simpa [Function.comp_def] using second

end GraphIsoResearch.MachineDuplicate
