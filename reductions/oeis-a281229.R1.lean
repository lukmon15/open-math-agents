import OMAStatements.S_oeis_a281229

/-! Reduce the OEIS prime and double-prime descriptions to two bounded
quadratic prime-value problems. Uniqueness uses the two dot products of
two vectors of equal squared length, with one vector in both orders. -/

namespace OMA.R_oeis_a281229_R1

def H1 : Prop := ∀ m : ℕ, 1 ≤ m → ∃ t ≤ m,
  ((m-t)^2 + (m+1+t)^2).Prime

def H2 : Prop := ∀ m : ℕ, 2 ≤ m → ∃ t ≤ m, (m^2 + t^2).Prime

lemma coprime_of_norm {x y N : ℕ} (he : x^2+y^2=N) (h : Squarefree N) :
    Nat.gcd x y = 1 := by
  apply Nat.isUnit_iff.mp
  apply h
  rw [← he, sq, sq]
  exact dvd_add (mul_dvd_mul (Nat.gcd_dvd_left ..) (Nat.gcd_dvd_left ..))
    (mul_dvd_mul (Nat.gcd_dvd_right ..) (Nat.gcd_dvd_right ..))

lemma dot_rigidity {x y u v N : ℕ} (hn : 1 < N) (sf : Squarefree N)
    (hx : x^2+y^2=N) (hu : u^2+v^2=N) (hd : N ∣ x*u+y*v) :
    x=u ∧ y=v := by
  have pos {a b : ℕ} (h : a^2+b^2=N) : 0 < a := by
    by_contra! hz
    have ha : a=0 := by omega
    have hb : b*b=N := by simpa [ha,sq] using h
    have hb1 := Nat.isUnit_iff.mp (sf b (hb ▸ dvd_refl _))
    simp [hb1] at hb
    omega
  have hpos : 0 < x*u+y*v := by have := pos hx; have := pos hu; positivity
  have hlow := Nat.le_of_dvd hpos hd
  zify at hx hu hlow
  have heq : ((x:ℤ)-u)^2 + ((y:ℤ)-v)^2 = 0 := by
    nlinarith [sq_nonneg ((x:ℤ)-u),sq_nonneg ((y:ℤ)-v)]
  have ha : ((x:ℤ)-u)^2 = 0 := by linarith [sq_nonneg ((x:ℤ)-u), sq_nonneg ((y:ℤ)-v)]
  have hb : ((y:ℤ)-v)^2 = 0 := by omega
  simp at ha hb
  omega

lemma square_mod_four (x : ℕ) : x^2 % 4 = x%2 := by
  rw [Nat.pow_mod]
  have ht : ∀ i : Fin 4, i.val^2 % 4 = i.val%2 := by decide
  have h := ht ⟨x%4, Nat.mod_lt _ (by decide)⟩
  change (x%4)^2 %4 = x%4%2 at h
  omega

lemma unique_norm {x y u v N p : ℕ} (hp : p.Prime) (hk : N=p ∨ (N=2*p ∧ 2<p))
    (hxy : x ≤ y) (huv : u ≤ v) (hx : x^2+y^2=N) (hu : u^2+v^2=N) :
    Nat.gcd x y = 1 ∧ u=x ∧ v=y := by
  have hp2 := hp.two_le
  have hn : 1<N := by rcases hk with h|⟨h,_⟩ <;> omega
  have hs : Squarefree N := by
    rcases hk with rfl | ⟨rfl,hp'⟩
    · exact hp.prime.squarefree
    · exact Nat.squarefree_mul_iff.mpr ⟨(Nat.coprime_primes Nat.prime_two hp).mpr (by omega),
        Nat.squarefree_two,hp.prime.squarefree⟩
  refine ⟨coprime_of_norm hx hs, ?_⟩
  have prod_eq : (x*u+y*v)*(x*v+y*u) = N*(u*v+x*y) := by
    calc _ = (x^2+y^2)*(u*v)+(u^2+v^2)*(x*y) := by ring
         _ = _ := by rw [hx,hu]; ring
  have hpd : p ∣ N := by rcases hk with rfl | ⟨rfl,_⟩ <;> simp
  have hd := hp.dvd_mul.mp (show p ∣ (x*u+y*v)*(x*v+y*u) by
    rw [prod_eq]; exact dvd_mul_of_dvd_left hpd _)
  have liftDot {a b : ℕ} (he : a^2+b^2=N) (hdot : p ∣ x*a+y*b) : N ∣ x*a+y*b := by
    rcases hk with rfl | ⟨rfl,hp'⟩
    · exact hdot
    · have ho := hp.eq_two_or_odd
      have hcop := (Nat.coprime_primes Nat.prime_two hp).mpr (by omega)
      apply hcop.mul_dvd_of_dvd_of_dvd _ hdot
      have odd_pair {r s : ℕ} (h : r^2+s^2 = 2*p) : Odd r ∧ Odd s := by
        have := square_mod_four r
        have := square_mod_four s
        rcases ho with h2 | hmod
        · omega
        · constructor <;> rw [Nat.odd_iff] <;> omega
      obtain ⟨ox,oy⟩ := odd_pair hx
      obtain ⟨oa,ob⟩ := odd_pair he
      exact even_iff_two_dvd.mp ((ox.mul oa).add_odd (oy.mul ob))
  rcases hd with h | h
  · obtain ⟨rfl,rfl⟩ := dot_rigidity hn hs hx hu (liftDot hu h)
    exact ⟨rfl,rfl⟩
  · have hv : v^2+u^2=N := by omega
    obtain ⟨h1,h2⟩ := dot_rigidity hn hs hx hv (liftDot hv h)
    omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a281229.main := by
  intro oddPrime evenPrime n hn
  have small {x y u v : ℕ} (hxy : x ≤ y) (huv : u ≤ v)
      (h : u^2+v^2=x^2+y^2) (hN : x^2+y^2 ≤ 2) : u=x ∧ v=y := by
    have lim (a : ℕ) (ha : a^2 ≤ 2) : a ≤ 1 := by
      by_contra! hb
      nlinarith
    have limits : x ≤ 1 ∧ y ≤ 1 ∧ u ≤ 1 ∧ v ≤ 1 := by
      exact ⟨lim _ (by omega),lim _ (by omega),lim _ (by omega),lim _ (by omega)⟩
    obtain ⟨_,_,_,_⟩ := limits
    interval_cases x <;> interval_cases y <;> interval_cases u <;> interval_cases v <;> simp_all
  by_cases hsmall : n ≤ 2
  · interval_cases n
    · exact ⟨0,1,by decide,rfl,rfl,fun u v huv e => small (by decide) huv e (by decide)⟩
    · exact ⟨1,1,by decide,rfl,rfl,fun u v huv e => small (by decide) huv e (by decide)⟩
  rcases Nat.even_or_odd n with ⟨m,rfl⟩ | ⟨m,rfl⟩
  · obtain ⟨t,ht,hp⟩ := evenPrime m (by omega)
    have he : (m-t)^2+(m+t)^2 = 2*(m^2+t^2) := by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht
      simp only [Nat.add_sub_cancel_left]
      ring
    have hbig : 2 < m^2+t^2 := by
      have : 2 ≤ m := by omega
      nlinarith [Nat.zero_le (t^2)]
    have hxy : m-t ≤ m+t := by omega
    have U := unique_norm hp (Or.inr ⟨rfl,hbig⟩) hxy hxy he he
    exact ⟨m-t,m+t,hxy,U.1,by omega,fun u v huv e =>
      (unique_norm hp (Or.inr ⟨rfl,hbig⟩) hxy huv he (e.trans he)).2⟩
  · obtain ⟨t,ht,hp⟩ := oddPrime m (by omega)
    have hxy : m-t ≤ m+1+t := by omega
    have U := unique_norm hp (Or.inl rfl) hxy hxy rfl rfl
    exact ⟨m-t,m+1+t,hxy,U.1,by omega,fun u v huv e =>
      (unique_norm hp (Or.inl rfl) hxy huv rfl e).2⟩

end OMA.R_oeis_a281229_R1
