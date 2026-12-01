import OMAStatements.S_mo_51182

theorem OMA.solution : type_of% @OMA.S_mo_51182.main := by
  intro h
  let R : Subring (ZMod 2 × ZMod 2) :=
    { carrier := {q | q.1 = q.2}
      mul_mem' := fun {x y} (hx : x.1 = x.2) (hy : y.1 = y.2) => congrArg₂ (· * ·) hx hy
      one_mem' := rfl
      add_mem' := fun {x y} (hx : x.1 = x.2) (hy : y.1 = y.2) => congrArg₂ (· + ·) hx hy
      zero_mem' := rfl
      neg_mem' := fun {x} (hx : x.1 = x.2) => congrArg (-·) hx }
  let I : Ideal (ZMod 2 × ZMod 2) :=
    { carrier := {q | q.2 = 0}
      add_mem' := fun {x y} (hx : x.2 = 0) (hy : y.2 = 0) =>
        (congrArg₂ (· + ·) hx hy).trans (add_zero 0)
      zero_mem' := rfl
      smul_mem' := fun c {x} (hx : x.2 = 0) => (congrArg (c.2 * ·) hx).trans (mul_zero c.2) }
  let J : Ideal (ZMod 2 × ZMod 2) :=
    { carrier := {q | q.1 = 0}
      add_mem' := fun {x y} (hx : x.1 = 0) (hy : y.1 = 0) =>
        (congrArg₂ (· + ·) hx hy).trans (add_zero 0)
      zero_mem' := rfl
      smul_mem' := fun c {x} (hx : x.1 = 0) => (congrArg (c.1 * ·) hx).trans (mul_zero c.1) }
  obtain ⟨a, haR, haI, b, hbR, hbJ, h1⟩ := h (ZMod 2 × ZMod 2) R I J
    (fun q => ⟨1, rfl, q, fun y => mul_comm q y, (one_mul q).symm⟩)
    (fun x (hx : x.2 = 0) y => (congrArg (· * y.2) hx).trans (zero_mul y.2))
    (fun x (hx : x.1 = 0) y => (congrArg (· * y.1) hx).trans (zero_mul y.1))
    (by change ¬ ((1 : ZMod 2) = 0); decide)
    (fun a b hab => mul_eq_zero.mp (show a.2 * b.2 = 0 by
      have h0 : (a * 1 * b).2 = 0 := hab 1; simpa using h0))
    ⟨(1, 0), fun y => mul_comm _ y, fun x =>
      ⟨fun (hx : x.2 = 0) => ⟨x, Prod.ext (mul_one x.1).symm (hx.trans (mul_zero x.2).symm)⟩,
       fun ⟨q, hq⟩ => show x.2 = 0 by rw [hq, Prod.snd_mul, mul_zero]⟩⟩
    (fun q => ⟨(q.1, 0), rfl, (0, q.2), rfl, Prod.ext (add_zero _).symm (zero_add _).symm⟩)
    (fun _ (hxI : _ = 0) (hxJ : _ = 0) => Prod.ext hxJ hxI)
    1 rfl
  have ha0 : a = 0 := Prod.ext ((show a.1 = a.2 from haR).trans haI) haI
  have hb0 : b = 0 := Prod.ext hbJ ((show b.1 = b.2 from hbR).symm.trans hbJ)
  rw [ha0, hb0, add_zero] at h1
  exact absurd (congrArg Prod.fst h1) (by decide)
