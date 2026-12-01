import OMAStatements.S_mo_371684

open OMA.S_mo_371684 Submodule

-- Counterexample: a = projection onto e0, K1 = bot, K2 = span (0,-1), L1 = L2 = span (1,1).
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_371684.main) := fun h => by
  have k := (h _ (ℂ ∙ !₂[(1 : ℂ), 0]).starProjection ⊥ (ℂ ∙ !₂[0, -1]) (ℂ ∙ !₂[1, 1]) _
    (fun x => by simp [starProjection_singleton, PiLp.inner_apply]) fun _ => rfl).1 !₂[1, 0]
  rw [starProjection_eq_self_iff.2 (mem_span_singleton_self _), starProjection_eq_self_iff.2
    (mem_sup.2 ⟨_, mem_span_singleton_self _, _, mem_span_singleton_self _, by simp [PiLp.ext_iff]⟩)] at k
  simp [starProjection_eq_self_iff, mem_span_singleton, PiLp.ext_iff] at k
