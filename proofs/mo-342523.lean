import OMAStatements.S_mo_342523

theorem OMA.solution : type_of% @OMA.S_mo_342523.main := by
  intro h
  obtain ⟨_, hj⟩ := h ℤˣ ℤˣ PUnit (MonoidHom.id ℤˣ) 1 1 1
    (fun g x => by
      simp only [MonoidHom.one_apply, MulAut.one_apply, MonoidHom.id_apply]
      rw [mul_comm g x, mul_inv_cancel_right])
    (fun x y => by
      simp only [MonoidHom.one_apply, MulAut.one_apply]
      rw [mul_comm x y, mul_inv_cancel_right])
    (fun _ _ => by simp)
    (fun _ _ => Subsingleton.elim _ _)
    (fun _ hx _ => hx)
    (-1)
  simp at hj
