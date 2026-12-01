import OMAStatements.S_oeis_a261671

/-!
A261671 is conjugate by d = 2*x-1 to the negative Collatz map. We separate
boundedness from the integer fixed-point equation for a parity word. The word
is read from left to right; its right fold gives coefficients A,B satisfying
2^length * final + B = A * initial. Unlike a split into residue classes,
the arithmetic hypothesis contains no iterates. The uniform bound 272 covers
all points on the three cycles listed in OEIS A261671. The finite small-orbit
step is checked here, not left as a third hypothesis.
-/
namespace OMA.R_oeis_a261671_R2
open OMA.S_oeis_a261671

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
private theorem small {x : ℕ} (hp : 0 < x) (hx : x ≤ 272) :
    ∃ j : ℕ, f^[j] (2*x-1) ∈ ({1,9,33} : Finset ℕ) := by
  let steps : Array ℕ := #[0,0,1,4,2,0,5,3,3,11,1,6,6,9,4,9,4,0,12,7,2,8,7,3,7,16,10,5,5,10,10,6,5,19,1,13,13,14,8,13,3,9,9,8,8,22,4,16,8,17,17,11,11,16,6,12,6,29,11,11,11,7,7,19,6,37,20,20,2,19,14,19,14,15,15,9,9,14,14,14,4,22,10,10,10,27,9,40,9,35,23,5,5,17,17,22,9,35,18,18,18,35,12,17,12,17,17,7,7,13,13,13,7,30,30,12,12,26,12,38,12,20,8,8,8,20,20,25,7,38,38,21,21,33,21,38,3,20,20,15,15,20,20,10,15,33,16,16,16,28,10,33,10,91,15,15,15,15,15,41,5,23,23,11,11,42,11,23,11,28,28,10,10,41,41,24,10,36,36,24,24,18,6,23,6,37,18,18,18,23,23,13,10,36,36,19,19,19,19,31,19,36,36,13,13,18,18,18,13,32,18,18,18,32,8,26,8,31,14,14,14,14,14,26,8,45,31,31,31,89,13,44,13,27,27,13,13,39,39,27,13,21,21,9,9,26,9,40,9,26,21,21,21,26,26,16,8,84,39,39,39,53,22,22,22,34,34,22,22,39,39,16,4]
  have cert : ∀ i : Fin 273, 0 < i.val →
      f^[(steps[i.val]?).getD 0] (2*i.val-1) ∈ ({1,9,33} : Finset ℕ) := by
    decide +revert
  exact ⟨_,cert ⟨x,by omega⟩ hp⟩

/-- Positive shortcut orbits are bounded. This excludes escape without asserting
anything about which finite cycles exist. -/
def H1 : Prop :=
  let T := fun x : ℕ => if x % 2 = 0 then x / 2 else (3*x-1)/2
  ∀ x : ℕ, 0 < x → ∃ B : ℕ, ∀ j : ℕ, T^[j] x ≤ B

/-- Integer cycle equation: a nonempty binary word has no positive integral
fixed point greater than 272. This is independent of boundedness of orbits. -/
def H2 : Prop := ∀ w : List Bool, w ≠ [] → ∀ x : ℕ, 0 < x →
  let c := w.foldr (fun b (s : ℕ × ℕ) => if b then (3*s.1,s.1+2*s.2) else (s.1,2*s.2)) (1,0)
  2^w.length*x+c.2 = c.1*x → x ≤ 272

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a261671.main := by
  intro bounded cycles d hd
  let T := fun x : ℕ => if x % 2 = 0 then x/2 else (3*x-1)/2
  let step := fun b : Bool => fun s : ℕ × ℕ => if b then (3*s.1,s.1+2*s.2) else (s.1,2*s.2)
  have pos {x : ℕ} (hx : 0 < x) : 0 < T x := by dsimp [T]; split <;> omega
  have itrpos (j x : ℕ) (hx : 0 < x) : 0 < T^[j] x := by
    induction j with
    | zero => exact hx
    | succ j ih => rw [Function.iterate_succ_apply']; exact pos ih
  have word (j x : ℕ) (hx : 0 < x) : ∃ w : List Bool, w.length = j ∧
      2^j * T^[j] x + (w.foldr step (1,0)).2 = (w.foldr step (1,0)).1*x := by
    induction j generalizing x with
    | zero => exact ⟨[],rfl,by simp⟩
    | succ j ih =>
      obtain ⟨w,hw,he⟩ := ih (T x) (pos hx)
      rcases h : w.foldr step (1,0) with ⟨a,b⟩
      rw [h] at he
      change 2^j * T^[j] (T x) + b = a*T x at he
      by_cases e : x%2=0
      · refine ⟨false::w,by simp [hw],?_⟩
        have hp : 2*T x=x := by simp [T,e]; omega
        simp only [List.foldr_cons,h,step,Bool.false_eq_true,if_false,Function.iterate_succ_apply,pow_succ]
        nlinarith [congrArg (fun z : ℕ => a*z) hp]
      · refine ⟨true::w,by simp [hw],?_⟩
        have hp : 2*T x+1=3*x := by simp [T,e]; omega
        simp only [List.foldr_cons,h,step,if_true,Function.iterate_succ_apply,pow_succ]
        nlinarith [congrArg (fun z : ℕ => a*z) hp]
  have liftStep (x : ℕ) (hx : 0 < x) : ∃ k : ℕ, f^[k] (2*x-1) = 2*T x-1 := by
    by_cases e : x%2=0
    · refine ⟨1,?_⟩
      change f (2*x-1) = _
      simp only [f,T]; split_ifs <;> omega
    · refine ⟨2,?_⟩
      change f (f (2*x-1)) = _
      simp only [f,T]; split_ifs <;> omega
  have liftMany (j x : ℕ) (hx : 0 < x) : ∃ k : ℕ, f^[k] (2*x-1) = 2*(T^[j] x)-1 := by
    induction j with
    | zero => exact ⟨0,rfl⟩
    | succ j ih =>
      obtain ⟨k,hk⟩ := ih
      obtain ⟨l,hl⟩ := liftStep _ (itrpos j x hx)
      exact ⟨l+k, by rw [Function.iterate_add_apply,hk,Function.iterate_succ_apply']; exact hl⟩
  obtain ⟨t,ht⟩ := hd
  let x := t+1
  have hx : 0 < x := by dsimp [x]; omega
  have hdx : 2*x-1=d := by dsimp [x]; omega
  obtain ⟨B,hB⟩ := bounded x hx
  let orb (j : ℕ) : Fin (B+1) := ⟨T^[j] x, Nat.lt_succ_of_le (hB j)⟩
  obtain ⟨i,j,ne,eq⟩ := Finite.exists_ne_map_eq_of_infinite orb
  have hit : ∃ i p : ℕ, 0 < p ∧ T^[p] (T^[i] x) = T^[i] x := by
    have ee : T^[i] x = T^[j] x := congrArg Fin.val eq
    rcases lt_or_gt_of_ne ne with hh|hh
    · exact ⟨i,j-i,by omega,by rw [← Function.iterate_add_apply, Nat.sub_add_cancel hh.le]; exact ee.symm⟩
    · exact ⟨j,i-j,by omega,by rw [← Function.iterate_add_apply, Nat.sub_add_cancel hh.le]; exact ee⟩
  obtain ⟨i,p,hp,hper⟩ := hit
  have hi := itrpos i x hx
  obtain ⟨w,hw,coef⟩ := word p _ hi
  have hn : w ≠ [] := by rintro rfl; simp at hw; omega
  rw [hper,←hw] at coef
  have bound := cycles w hn _ hi coef
  obtain ⟨k,hk⟩ := liftMany i x hx
  obtain ⟨j,hj⟩ := small hi bound
  exact ⟨j+k, by rw [Function.iterate_add_apply,←hdx,hk]; exact hj⟩

end OMA.R_oeis_a261671_R2
