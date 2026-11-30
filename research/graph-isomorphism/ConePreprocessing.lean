import MachineRetain
import MachinePairTransfer
import LiftCounterMachine
import ConeHeaderStart
import ConeMatrixMachine
import ConeQuery

namespace GraphIsoResearch.ConePreprocessing

open Turing TM2 MachineStacks Function GraphIsomorphismResearch.MachineSimulation
open OMA.S_wpc_graph_isomorphism_in_p Polynomial

private theorem cfg_ext {K L S : Type} {Γ : K → Type} {u v : Cfg Γ L S}
    (hl : u.l = v.l) (hr : u.var = v.var) (hs : u.stk = v.stk) : u = v := by
  cases u; cases v; congr

section Prefix

variable (J : FinTM2) (h : J.K)
variable (header : J.Γ h ≃ Bool) (out : J.Γ J.k₁ ≃ Bool)

private abbrev Label := J.Λ ⊕ Bool
private abbrev Reg := J.σ × Option Bool
private abbrev Code := Stmt J.Γ (Label J) (Reg J)

private def finishContext : Context J.Γ J.Γ J.Λ (Label J) J.σ (Reg J) where
  stack := Function.Embedding.refl _
  symbol := fun _ => Equiv.refl _
  label := Function.Embedding.inl
  reg := fun s => (s,none)
  read := Prod.fst
  write := fun _ s => (s,none)
  read_reg := fun _ => rfl
  write_reg := fun _ _ => rfl
  embedStacks := id
  lookup := fun stk k => (List.map_id (stk k)).symm
  update := fun stk k xs => by
    change Function.update stk k xs = Function.update stk k (xs.map id)
    rw [List.map_id]
  finish := some (.inr false)

private def finishCode : Label J → Code J
  | .inl j => (finishContext J).compile (J.m j)
  | .inr false => MachinePairTransfer.code h J.k₁ header out.symm none (.inr false) (.inr true)
  | .inr true => .load (fun _ => (J.initialState, none)) .halt

private noncomputable def finishMachine : FinTM2 where
  K := J.K
  kFin := J.kFin

  Γ := J.Γ
  k₀ := J.k₀
  k₁ := J.k₁
  Λ := Label J
  ΛFin := by
    letI := J.ΛFin
    infer_instance
  main := .inl J.main
  σ := Reg J
  σFin := by
    letI := J.σFin
    infer_instance
  initialState := (J.initialState, none)
  Γk₀Fin := J.Γk₀Fin
  m := finishCode J h header out

private def prefixBank (hdr bits : List Bool) : Stacks J.Γ :=
  Function.update (only J.k₁ (bits.map out.symm)) h (hdr.reverse.map header.symm)

private theorem prefix_as_place (hd : h ≠ J.k₁) (hdr bits : List Bool) :
    prefixBank J h header out hdr bits =
      MachinePairTransfer.place h J.k₁ (fun _ => [])
        (hdr.reverse.map header.symm) (bits.map out.symm) := by
  unfold prefixBank MachinePairTransfer.place
  rw [only_eq_update, Function.update_comm hd]

private theorem prefix_run (hd : h ≠ J.k₁) (hdr bits : List Bool) (xs : List (J.Γ J.k₀))
    (clock : ℕ)
    (first : (flip Option.bind J.step)^[clock] (some (initList J xs)) =
      some (MachineRetain.endState J (prefixBank J h header out hdr bits))) :
    (flip Option.bind (finishMachine J h header out).step)^[1 + ((hdr.length+1)+clock)]
        (some (initList (finishMachine J h header out) xs)) =
      some (haltList (finishMachine J h header out) ((hdr ++ bits).map out.symm)) := by
  let T := finishMachine J h header out
  let c := finishContext J
  let p := finishCode J h header out
  have sim := iterate_some c.cfg (g := T.step)
    (fun {_ _} hs => c.simulate_step (M' := T.m) (fun _ => rfl) hs) _ first
  have hi : c.cfg (initList J xs) = initList T xs := by
    apply cfg_ext <;> rfl
  have hm : c.cfg (MachineRetain.endState J (prefixBank J h header out hdr bits)) =
      MachinePairTransfer.atLabel (.inr false) J.initialState
        (MachinePairTransfer.place h J.k₁ (fun _ => [])
          (hdr.reverse.map header.symm) (bits.map out.symm)) := by
    apply cfg_ext
    · rfl
    · rfl
    · exact prefix_as_place J h header out hd hdr bits
  rw [hi, hm] at sim
  have ht := MachinePairTransfer.run hd (⇑header) (⇑out.symm) none (.inr false) (.inr true)
    p rfl J.initialState (fun _ => []) (hdr.reverse.map header.symm) (bits.map out.symm)
  have flat : (hdr.reverse.map header.symm).reverse.flatMap
      (fun a => MachinePairTransfer.word (⇑out.symm) none (header a)) = hdr.map out.symm := by
    change List.flatMap (pure ∘ fun a => out.symm (header a)) (hdr.reverse.map header.symm).reverse = _
    rw [List.flatMap_pure_eq_map, ← List.map_reverse, List.reverse_reverse, List.map_map]
    simp [Function.comp_def]
  rw [List.length_map, List.length_reverse, flat, ← List.map_append] at ht
  have stop : TM2.step p (MachinePairTransfer.atLabel (.inr true) J.initialState
        (MachinePairTransfer.place h J.k₁ (fun _ => []) [] ((hdr ++ bits).map out.symm))) =
      some (haltList T ((hdr ++ bits).map out.symm)) := by
    apply congrArg some
    apply cfg_ext
    · rfl
    · rfl
    · change MachinePairTransfer.place h J.k₁ (fun _ => []) [] ((hdr ++ bits).map out.symm) = _
      rw [haltList_stacks, only_eq_update, MachinePairTransfer.place]
      change Function.update (Function.update (fun _ => []) h ((fun _ => []) h)) J.k₁ _ = _
      rw [Function.update_eq_self]
      rfl
  change (flip Option.bind T.step)^[1 + ((hdr.length+1)+clock)]
      (some (initList T xs)) = _
  rw (config := {transparency := .default}) [Function.iterate_add_apply, Function.iterate_add_apply, sim]
  change (flip Option.bind (TM2.step p))^[1] ((flip Option.bind (TM2.step p))^[hdr.length+1] _) = _
  exact (congrArg (fun v => (flip Option.bind (TM2.step p))^[1] v) ht).trans stop

end Prefix

section Join

open GraphIsoResearch.MachinePorts

variable (H M : FinTM2) (bridge : H.Γ H.k₁ ≃ M.Γ M.k₀)
variable (hk : H.K) (privateHdr : hk ≠ H.k₁)

private noncomputable abbrev J := MachineComposition.machine H M bridge
private abbrev hport := leftIndex H M hk

include privateHdr in

private theorem header_off_right (k : M.K) :
    leftIndex H M hk ≠ rightIndex H M k := by
  rw [leftIndex_private H M privateHdr]
  by_cases hin : k = M.k₀
  · subst k
    rw [rightIndex_shared]
    simp
  · rw [rightIndex_private H M hin]
    simp

private def retainedBank (unaryWord : List (H.Γ H.k₁)) (hdr : List (H.Γ hk)) : Stacks H.Γ :=
  update (haltList H unaryWord).stk hk hdr

private def rightPorts : Ports M.Γ (Alphabet H M) where
  index := rightIndex H M
  symbol := rightAlphabet H M bridge

include privateHdr in

private theorem finalJoinedBank (unaryWord : List (H.Γ H.k₁)) (hdr : List (H.Γ hk))
    (ys : List (M.Γ M.k₁)) :
    ((MachineRetain.after H M bridge (retainedBank H hk unaryWord hdr)).cfg (haltList M ys)).stk =
      update (only (rightIndex H M M.k₁) (ys.map (rightAlphabet H M bridge M.k₁)))
        (leftIndex H M hk) (hdr.map (leftAlphabet H M hk)) := by
  let p := rightPorts H M bridge
  change p.install (haltList M ys).stk (leftStacks H M (retainedBank H hk unaryWord hdr)) = _
  apply p.install_eq
  · intro k
    change ((haltList M ys).stk k).map (rightAlphabet H M bridge k) =
      update (only (rightIndex H M M.k₁) (ys.map (rightAlphabet H M bridge M.k₁)))
        (leftIndex H M hk) (hdr.map (leftAlphabet H M hk)) (rightIndex H M k)
    rw [Function.update_of_ne (header_off_right H M hk privateHdr k).symm]
    have he := congrFun (rightStacks_halt H M bridge ys) (rightIndex H M k)
    rwa [rightStacks_get] at he
  · intro k off
    have h₁ : k ≠ rightIndex H M M.k₁ := fun h => off ⟨M.k₁,h.symm⟩
    have h₀ : k ≠ leftIndex H M H.k₁ := by
      intro h
      apply off
      exact ⟨M.k₀, (rightIndex_shared H M).trans ((leftIndex_shared H M).symm.trans h.symm)⟩
    unfold retainedBank
    rw [leftStacks_update, haltList_stacks, leftStacks_only]
    by_cases h : k = leftIndex H M hk
    · subst k
      rw [Function.update_self, Function.update_self]
    · rw [Function.update_of_ne h, Function.update_of_ne h, only_other h₀, only_other h₁]

include privateHdr in

private theorem joinedRun {xs : List (H.Γ H.k₀)} {unaryWord : List (H.Γ H.k₁)}
    {hdr : List (H.Γ hk)} {ys : List (M.Γ M.k₁)} {a b : ℕ}
    (first : (flip Option.bind H.step)^[a] (some (initList H xs)) =
      some (MachineRetain.endState H (retainedBank H hk unaryWord hdr)))
    (second : (flip Option.bind M.step)^[b] (some (initList M (unaryWord.map bridge))) =
      some (haltList M ys)) :
    (flip Option.bind (J H M bridge).step)^[b+a]
      (some (initList (J H M bridge) (xs.map (leftAlphabet H M H.k₀)))) =
      some (MachineRetain.endState (J H M bridge)
        (update (only (rightIndex H M M.k₁) (ys.map (rightAlphabet H M bridge M.k₁)))
          (leftIndex H M hk) (hdr.map (leftAlphabet H M hk)))) := by
  have pre : (retainedBank H hk unaryWord hdr) H.k₁ = unaryWord := by
    unfold retainedBank
    rw [Function.update_of_ne privateHdr.symm, haltList_stacks, only_self]
  have second' : (flip Option.bind M.step)^[b]
      (some (initList M (((retainedBank H hk unaryWord hdr) H.k₁).map bridge))) =
      some (haltList M ys) := by rw [pre]; exact second
  have h := MachineRetain.run H M bridge first second'
  have hi : (MachineComposition.leftContext H M).cfg (initList H xs) =
      initList (J H M bridge) (xs.map (leftAlphabet H M H.k₀)) := by
    apply cfg_ext
    · rfl
    · rfl
    · rw [initList_stacks]
      exact leftStacks_init H M xs
  have hf : (MachineRetain.after H M bridge (retainedBank H hk unaryWord hdr)).cfg (haltList M ys) =
      MachineRetain.endState (J H M bridge)
        (update (only (rightIndex H M M.k₁) (ys.map (rightAlphabet H M bridge M.k₁)))
          (leftIndex H M hk) (hdr.map (leftAlphabet H M hk))) :=
    cfg_ext rfl rfl (finalJoinedBank H M bridge hk privateHdr unaryWord hdr ys)
  rw [hi, hf] at h
  exact h

end Join

section Official

private noncomputable abbrev H := ConeHeaderStart.machine
private noncomputable abbrev M := ConeMatrixMachine.forwardMachine
private abbrev hk := ConeHeaderStart.headerPort
private noncomputable def bridge : H.Γ H.k₁ ≃ M.Γ M.k₀ :=
  ConeHeaderStart.outputAlphabet.trans ConeMatrixMachine.inputAlphabet.symm

private noncomputable abbrev combined := J H M bridge
private noncomputable def headerDecode : combined.Γ (hport H M hk) ≃ Bool :=
  (leftAlphabet H M hk).symm.trans ConeHeaderStart.headerAlphabet
private noncomputable def inputDecode : combined.Γ combined.k₀ ≃ Bool :=
  (leftAlphabet H M H.k₀).symm.trans ConeHeaderStart.inputAlphabet
private noncomputable def outputDecode : combined.Γ combined.k₁ ≃ Bool :=
  (rightAlphabet H M bridge M.k₁).symm.trans ConeMatrixMachine.outputAlphabet

/-- A standalone polynomial-time machine that makes the official encoded cone. -/
noncomputable def compute : TM2ComputableInPolyTime encodeGraph encodeGraph ConeQuery.query where
  tm := finishMachine combined (hport H M hk) headerDecode outputDecode
  inputAlphabet := inputDecode
  outputAlphabet := outputDecode
  time := C 30 * X + C 19
  outputsFun g := by
    let unary := TriangleInput.encoding g
    let hdr := delimit (Computability.encodeNat (g.n+1))
    let bits := adjBits (ConeQuery.query g)
    let xs := (encodeGraph g).map ConeHeaderStart.inputAlphabet.symm
    let first := ConeHeaderStart.run_retained g
    let second := ConeMatrixMachine.forwardRun g
    have h₁ : (flip Option.bind H.step)^[ConeHeaderStart.clock g] (some (initList H xs)) =
        some (MachineRetain.endState H
          (retainedBank H hk (unary.map ConeHeaderStart.outputAlphabet.symm)
            (hdr.reverse.map ConeHeaderStart.headerAlphabet.symm))) := by
      have hx : xs = encodeGraph g := List.map_id _
      exact (congrArg (fun w => (flip Option.bind H.step)^[ConeHeaderStart.clock g]
        (some (initList H w))) hx).trans first
    have recode : (unary.map ConeHeaderStart.outputAlphabet.symm).map bridge =
        unary.map ConeMatrixMachine.inputAlphabet.symm := by
      simp [bridge, List.map_map, Function.comp_def]
    have h₂ : (flip Option.bind M.step)^[second.steps]
        (some (initList M ((unary.map ConeHeaderStart.outputAlphabet.symm).map bridge))) =
        some (haltList M (bits.map ConeMatrixMachine.outputAlphabet.symm)) := by
      rw [recode]
      exact second.evals_in_steps
    have join := joinedRun H M bridge hk ConeHeaderStart.distinct h₁ h₂
    have hd : hport H M hk ≠ combined.k₁ :=
      header_off_right H M hk ConeHeaderStart.distinct M.k₁
    have headerRecode : hdr.reverse.map headerDecode.symm =
        (hdr.reverse.map ConeHeaderStart.headerAlphabet.symm).map (leftAlphabet H M hk) := by
      rw [List.map_map]
      rfl
    have outputRecode : bits.map outputDecode.symm =
        (bits.map ConeMatrixMachine.outputAlphabet.symm).map (rightAlphabet H M bridge M.k₁) := by
      rw [List.map_map]
      rfl
    have prepared : prefixBank combined (hport H M hk) headerDecode outputDecode hdr bits =
        update (only (rightIndex H M M.k₁)
          ((bits.map ConeMatrixMachine.outputAlphabet.symm).map (rightAlphabet H M bridge M.k₁)))
          (leftIndex H M hk)
          ((hdr.reverse.map ConeHeaderStart.headerAlphabet.symm).map (leftAlphabet H M hk)) := by
      exact congrArg₂ (fun body hd => update (only (rightIndex H M M.k₁) body)
        (leftIndex H M hk) hd) outputRecode headerRecode
    have joinPrepared := join.trans (congrArg (fun bank =>
      some (MachineRetain.endState combined bank)) prepared.symm)
    have trace := prefix_run combined (hport H M hk) headerDecode outputDecode hd hdr bits
      (xs.map (leftAlphabet H M H.k₀)) _ joinPrepared
    have hword : hdr ++ bits = encodeGraph (ConeQuery.query g) := by
      rfl
    have hinput : (encodeGraph g).map inputDecode.symm =
        xs.map (leftAlphabet H M H.k₀) := by rw [List.map_map]; rfl
    change TM2OutputsInTime (finishMachine combined (hport H M hk) headerDecode outputDecode)
      ((encodeGraph g).map inputDecode.symm)
      (some ((encodeGraph (ConeQuery.query g)).map outputDecode.symm)) _
    let T := finishMachine combined (hport H M hk) headerDecode outputDecode
    let clock := 1 + ((hdr.length+1)+(second.steps+ConeHeaderStart.clock g))
    refine { steps := clock, evals_in_steps := ?_, steps_le_m := ?_ }
    · exact ((congrArg (fun w => (flip Option.bind T.step)^[clock] (some (initList T w)))
          hinput).trans trace).trans
        (congrArg (fun w => some (haltList T (w.map outputDecode.symm))) hword)
    unfold clock
    have hn : g.n ≤ g.n ^ 2 := by rw [pow_two]; exact Nat.le_mul_self _
    have hinputSize : g.n ^ 2 ≤ (encodeGraph g).length := by
      simp [encodeGraph, adjBits_length]
    have hUnary : unary.length ≤ 2 * (encodeGraph g).length + 1 := by
      simp only [unary, TriangleInput.encoding, List.length_append, List.length_replicate,
        List.length_cons, adjBits_length]
      omega
    have hHdr : hdr.length ≤ 2 * (g.n+1) + 1 := by
      have h := LiftCounterMachine.length_encodeNat_le (g.n+1)
      simp only [hdr, delimit_length]
      omega
    have hH := ConeHeaderStart.clock_bound g
    have hM := second.steps_le_m.trans (ConeMatrixMachine.forwardClock_bound g)
    change second.steps ≤ 10 * unary.length at hM
    simp only [eval_add, eval_mul, eval_C, eval_X]
    omega

end Official

end GraphIsoResearch.ConePreprocessing
