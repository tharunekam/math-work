import Mathlib

/-! Ordered unit-fraction denominators for the numerator-five equation. -/

namespace SierpinskiDistinct

def StrictSolution (p : ℕ) : Prop :=
  ∃ x y z : ℕ, 0 < x ∧ x < y ∧ y < z ∧ 5*x*y*z = p*(y*z+x*z+x*y)

private theorem divisor_residue {p c : ℕ} (hp : p.Prime) (h5 : p%5=1) (hd : c ∣ 2*p) :
    c%5 = 1 ∨ c%5 = 2 := by
  have hd' : c ∣ p*2 := by simpa only [Nat.mul_comm 2 p] using hd
  by_cases hc : p ∣ c
  · obtain ⟨k,rfl⟩ := hc
    have hk : k ∣ 2 := Nat.dvd_of_mul_dvd_mul_left hp.pos hd'
    rcases (Nat.dvd_prime Nat.prime_two).mp hk with hk | hk
    · subst k
      exact Or.inl (by simpa only [Nat.mul_one] using h5)
    · subst k
      exact Or.inr (by omega)
  · have hc2 : c ∣ 2 := (hp.coprime_iff_not_dvd.mpr hc).symm.dvd_of_dvd_mul_left hd'
    rcases (Nat.dvd_prime Nat.prime_two).mp hc2 with hc2 | hc2
    · subst c
      decide
    · subst c
      decide

private theorem eliminate_offset {c t p s a b : ℕ} (h : c+s=5*a) (hb : c*b=t*p*a) :
    c ∣ t*p*s := by
  apply (Nat.dvd_add_iff_right (Nat.dvd_mul_left c (t*p))).mpr
  refine ⟨5*b,?_⟩
  calc
    t*p*c+t*p*s = t*p*(c+s) := by ring
    _ = 5*(t*p*a) := by rw [h]; ring
    _ = c*(5*b) := by rw [← hb]; ring

/-- A repeated denominator at a prime p congruent to one modulo five forces
a divisor of 2p to be 3 or 4 modulo 5. -/
theorem no_double {p a b : ℕ} (hp : p.Prime) (h5 : p%5=1)
    (ha : 0<a) (hb : 0<b) (h : 5*a*b=p*(a+2*b)) : False := by
  have hp5 : 5<p := by have := hp.two_le; omega
  have hc5 : p.Coprime 5 := Nat.coprime_of_lt_prime (by decide) hp5 hp
  have hd : p ∣ 5*(a*b) := ⟨a+2*b, by simpa only [Nat.mul_assoc] using h⟩
  rcases hp.dvd_mul.mp (hc5.dvd_of_dvd_mul_left hd) with hpa | hpb
  · obtain ⟨u,rfl⟩ := hpa
    have hu : 0<u := by by_contra! hz; rw [show u=0 by omega,Nat.mul_zero] at ha; omega
    let c := 5*u-2
    have hoff : c+2=5*u := by dsimp [c]; omega
    have hx : 5*u*b=p*u+2*b := by
      apply Nat.eq_of_mul_eq_mul_left hp.pos
      nlinarith only [h]
    have he : c*b=1*p*u := by
      have hh := congrArg (fun n : ℕ => n*b) hoff
      dsimp only at hh
      nlinarith only [hh,hx]
    have hd' : c ∣ 2*p := by simpa only [Nat.one_mul,Nat.mul_comm p 2] using eliminate_offset hoff he
    rcases divisor_residue hp h5 hd' with hc | hc <;> omega
  · obtain ⟨u,rfl⟩ := hpb
    have hu : 0<u := by by_contra! hz; rw [show u=0 by omega,Nat.mul_zero] at hb; omega
    let c := 5*u-1
    have hoff : c+1=5*u := by dsimp [c]; omega
    have hx : 5*a*u=a+2*p*u := by
      apply Nat.eq_of_mul_eq_mul_left hp.pos
      nlinarith only [h]
    have he : c*a=2*p*u := by
      have hh := congrArg (fun n : ℕ => n*a) hoff
      dsimp only at hh
      nlinarith only [hh,hx]
    have hd' : c ∣ 2*p := by simpa only [Nat.mul_one] using eliminate_offset hoff he
    rcases divisor_residue hp h5 hd' with hc | hc <;> omega

/-- For an exceptional prime the denominators in every three-term solution are distinct. -/
theorem prime_one_distinct {p x y z : ℕ} (hp : p.Prime) (h5 : p%5=1)
    (hx : 0<x) (hy : 0<y) (hz : 0<z)
    (h : 5*x*y*z=p*(y*z+x*z+x*y)) : x≠y ∧ x≠z ∧ y≠z := by
  refine ⟨?_,?_,?_⟩
  · rintro rfl
    apply no_double hp h5 hx hz
    apply Nat.eq_of_mul_eq_mul_left hx
    nlinarith only [h]
  · rintro rfl
    apply no_double hp h5 hx hy
    apply Nat.eq_of_mul_eq_mul_left hx
    nlinarith only [h]
  · rintro rfl
    apply no_double hp h5 hy hx
    apply Nat.eq_of_mul_eq_mul_left hy
    nlinarith only [h]

private theorem sort {p x y z : ℕ} (hx : 0<x) (hy : 0<y) (hz : 0<z)
    (hxy : x≠y) (hxz : x≠z) (hyz : y≠z)
    (h : 5*x*y*z=p*(y*z+x*z+x*y)) : StrictSolution p := by
  by_cases xy : x<y
  · by_cases yz : y<z
    · exact ⟨x,y,z,hx,xy,yz,h⟩
    · by_cases xz : x<z
      · exact ⟨x,z,y,hx,xz,by omega,by nlinarith only [h]⟩
      · exact ⟨z,x,y,hz,by omega,xy,by nlinarith only [h]⟩
  · by_cases xz : x<z
    · exact ⟨y,x,z,hy,by omega,xz,by nlinarith only [h]⟩
    · by_cases yz : y<z
      · exact ⟨y,z,x,hy,yz,by omega,by nlinarith only [h]⟩
      · exact ⟨z,y,x,hz,by omega,by omega,by nlinarith only [h]⟩

theorem prime_one_strict {p x y z : ℕ} (hp : p.Prime) (h5 : p%5=1)
    (hx : 0<x) (hy : 0<y) (hz : 0<z) (h : 5*x*y*z=p*(y*z+x*z+x*y)) : StrictSolution p := by
  obtain ⟨hne1,hne2,hne3⟩ := prime_one_distinct hp h5 hx hy hz h
  exact sort hx hy hz hne1 hne2 hne3 h

private theorem joined {p x y z r : ℕ} (h5 : 5*x=p+r) (hrem : r*y*z=p*x*(y+z)) :
    5*x*y*z=p*(y*z+x*z+x*y) := by
  calc
    5*x*y*z = (p+r)*y*z := by rw [h5]
    _ = p*(y*z)+r*y*z := by ring
    _ = p*(y*z+x*z+x*y) := by rw [hrem]; ring

private theorem small_offset {p x r y : ℕ} (hp : 3≤p) (hx : 0<x) (hr : r≤2)
    (h5 : 5*x=p+r) (hy : r*y=p*x+1) : StrictSolution p := by
  let D:=p*x
  have hD : 3*x≤D := Nat.mul_le_mul_right x hp
  have hxy : x<y := by
    have hle:=Nat.mul_le_mul_right y hr
    change r*y=D+1 at hy
    omega
  have hyz : y<D*y := by
    have hh:=Nat.mul_lt_mul_of_pos_right (show 1<D by omega) (show 0<y by omega)
    simpa only [Nat.one_mul] using hh
  refine ⟨x,y,D*y,hx,hxy,hyz,joined h5 ?_⟩
  change r*y*(D*y)=D*(y+D*y)
  calc
    r*y*(D*y) = (D+1)*(D*y) := by rw [hy]
    _ = D*(y+D*y) := by ring

/-- The three other nonzero residue classes have explicit strictly increasing triples. -/
theorem prime_other_strict {p : ℕ} (hp : p.Prime) (hp3 : 3≤p) (h5 : p%5≠1) : StrictSolution p := by
  by_cases hpe : p=5
  · subst p
    exact ⟨2,3,6,by decide,by decide,by decide,by decide⟩
  have hpne : p%5≠0 := by
    intro h
    exact hpe ((hp.dvd_iff_eq (by decide : 5≠1)).mp (Nat.dvd_of_mod_eq_zero h))
  have hodd := hp.eq_two_or_odd
  rcases hodd with ht | hodd
  · omega
  · have hp2 : p%2=1 := by omega
    have cases : p%5=2 ∨ p%5=3 ∨ p%5=4 := by omega
    rcases cases with h2 | h3 | h4
    · let x := (p+3)/5
      let D := p*x
      let y := D/2
      have hx : 0<x := by dsimp [x]; omega
      have hoff : 5*x=p+3 := by dsimp [x]; omega
      have hxe : x%2=0 := by omega
      have he : D%2=0 := by dsimp [D]; rw [Nat.mul_mod,hxe] <;> simp
      have hD : 2*y=D := by dsimp [y]; omega
      have hbound : 3*x≤D := Nat.mul_le_mul_right x hp3
      refine ⟨x,y,D,hx,by omega,by omega,joined hoff ?_⟩
      change 3*y*D=D*(y+D)
      rw [← hD]
      ring
    · let x := (p+2)/5
      let D := p*x
      have hx : 0<x := by dsimp [x]; omega
      have hoff : 5*x=p+2 := by dsimp [x]; omega
      have hxo : x%2=1 := by omega
      have hD : D%2=1 := by dsimp [D]; rw [Nat.mul_mod,hp2,hxo] <;> decide
      apply small_offset hp3 hx (by decide : 2≤2) hoff (y:=(D+1)/2)
      change 2*((D+1)/2)=D+1
      omega
    · let x := (p+1)/5
      have hx : 0<x := by dsimp [x]; omega
      have hoff : 5*x=p+1 := by dsimp [x]; omega
      exact small_offset hp3 hx (by decide : 1≤2) hoff (y:=p*x+1) (Nat.one_mul _)

theorem scale {n : ℕ} (h : StrictSolution n) (k : ℕ) (hk : 0<k) : StrictSolution (n*k) := by
  obtain ⟨x,y,z,hx,hxy,hyz,hh⟩ := h
  refine ⟨x*k,y*k,z*k,Nat.mul_pos hx hk,Nat.mul_lt_mul_of_pos_right hxy hk,
    Nat.mul_lt_mul_of_pos_right hyz hk,?_⟩
  calc
    5*(x*k)*(y*k)*(z*k)=(5*x*y*z)*k^3 := by ring
    _=(n*(y*z+x*z+x*y))*k^3 := by rw [hh]
    _=(n*k)*((y*k)*(z*k)+(x*k)*(z*k)+(x*k)*(y*k)) := by ring

/-- Any certified range for the unrestricted equation gives a range for the classical
strictly increasing denominators starting at three. -/
theorem range_of_integral_solutions (B : ℕ)
    (known : ∀ p : ℕ, p.Prime → p%5=1 → p≤B →
      ∃ x y z : ℕ, 0<x ∧ 0<y ∧ 0<z ∧ 5*x*y*z=p*(y*z+x*z+x*y)) :
    ∀ n : ℕ, 3≤n → n≤B → StrictSolution n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn hB
    by_cases h4 : n=4
    · subst n
      exact ⟨1,5,20,by decide,by decide,by decide,by decide⟩
    obtain ⟨p,hp,hpn⟩ := Nat.exists_prime_and_dvd (show n≠1 by omega)
    have hpB := (Nat.le_of_dvd (show 0<n by omega) hpn).trans hB
    obtain ⟨k,hk⟩ := hpn
    have hkpos : 0<k := by by_contra! hz; rw [show k=0 by omega,Nat.mul_zero] at hk; omega
    by_cases hp2 : p=2
    · subst p
      have hk3 : 3≤k := by omega
      have hkn : k<n := by omega
      have hs := scale (ih k hkn hk3 (hkn.le.trans hB)) 2 (by decide)
      simpa only [hk,Nat.mul_comm k 2] using hs
    · have hsp : StrictSolution p := by
        by_cases h1 : p%5=1
        · obtain ⟨x,y,z,hx,hy,hz,hh⟩ := known p hp h1 hpB
          exact prime_one_strict hp h1 hx hy hz hh
        · exact prime_other_strict hp (by have := hp.two_le; omega) h1
      exact hk ▸ scale hsp k hkpos

/-- The range assumption can be given directly as the rational unit-fraction equation. -/
theorem range_of_rational_solutions (B : ℕ)
    (known : ∀ n : ℕ, 2≤n → n≤B →
      ∃ x y z : ℕ, 1≤x ∧ 1≤y ∧ 1≤z ∧
        (5:ℚ)/n=1/(x:ℚ)+1/(y:ℚ)+1/(z:ℚ)) :
    ∀ n : ℕ, 3≤n → n≤B →
      ∃ x y z : ℕ, 0<x ∧ x<y ∧ y<z ∧
        (5:ℚ)/n=1/(x:ℚ)+1/(y:ℚ)+1/(z:ℚ) := by
  have integral : ∀ p : ℕ, p.Prime → p%5=1 → p≤B →
      ∃ x y z : ℕ, 0<x ∧ 0<y ∧ 0<z ∧ 5*x*y*z=p*(y*z+x*z+x*y) := by
    intro p hp _ hpB
    obtain ⟨x,y,z,hx,hy,hz,h⟩ := known p hp.two_le hpB
    have hP : (p:ℚ)≠0 := by exact_mod_cast hp.ne_zero
    have hX : (x:ℚ)≠0 := by exact_mod_cast (show x≠0 by omega)
    have hY : (y:ℚ)≠0 := by exact_mod_cast (show y≠0 by omega)
    have hZ : (z:ℚ)≠0 := by exact_mod_cast (show z≠0 by omega)
    field_simp [hP,hX,hY,hZ] at h
    refine ⟨x,y,z,hx,hy,hz,?_⟩
    exact_mod_cast (show (5:ℚ)*x*y*z=p*((y:ℚ)*z+x*z+x*y) by nlinarith only [h])
  intro n hn hB
  obtain ⟨x,y,z,hx,hxy,hyz,h⟩ := range_of_integral_solutions B integral n hn hB
  have hP : (n:ℚ)≠0 := by exact_mod_cast (show n≠0 by omega)
  have hX : (x:ℚ)≠0 := by exact_mod_cast (show x≠0 by omega)
  have hY : (y:ℚ)≠0 := by exact_mod_cast (show y≠0 by omega)
  have hZ : (z:ℚ)≠0 := by exact_mod_cast (show z≠0 by omega)
  have hq : (5:ℚ)*x*y*z=n*((y:ℚ)*z+x*z+x*y) := by exact_mod_cast h
  refine ⟨x,y,z,hx,hxy,hyz,?_⟩
  field_simp [hP,hX,hY,hZ] <;> nlinarith only [hq]

end SierpinskiDistinct
