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

end SierpinskiDistinct
