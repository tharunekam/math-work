import Mathlib

/-! A single divisibility test for the prime-denominator case of Sierpiński's equation.
The admissible first denominator can be chosen as the minimum of the three denominators.
The complementary factor automatically satisfies its congruence. -/

namespace SierpinskiSingleDivisor

theorem complement {r D u v : ℕ} (hc : r.Coprime D)
    (hprod : u*v = D^2) (hd : r ∣ D+u) : r ∣ D+v := by
  apply hc.dvd_of_dvd_mul_left
  have he : D*(D+v) = v*(D+u) := by
    calc
      D*(D+v) = D^2+D*v := by ring
      _ = v*(D+u) := by rw [← hprod]; ring
  rw [he]
  exact dvd_mul_of_dvd_right hd v

theorem coprime_remainder {p x : ℕ} (hp : p.Prime) (hp5 : 5 < p)
    (lo : p < 5*x) (hi : 5*x ≤ 3*p) : (5*x-p).Coprime (p*x) := by
  have hx : 0 < x := by omega
  have hxlt : x < p := by omega
  have hpx : p.Coprime x := Nat.coprime_of_lt_prime hx.ne' hxlt hp
  have hp5' : p.Coprime 5 := Nat.coprime_of_lt_prime (by decide) hp5 hp
  apply Nat.Coprime.mul_right
  · exact (Nat.coprime_sub_self_left lo.le).mpr (hp5'.mul_right hpx).symm
  · apply Nat.coprime_of_dvd
    intro q hq hqr hqx
    have hsum : q ∣ (5*x-p)+p := by
      rw [Nat.sub_add_cancel lo.le]
      exact dvd_mul_of_dvd_right hqx 5
    have hqp : q ∣ p := (Nat.dvd_add_iff_right hqr).mpr hsum
    have hone := Nat.eq_one_of_dvd_coprimes hpx hqp hqx
    exact hq.ne_one hone

/-- A single admissible divisor certifies both factors appearing in the bounded search. -/
theorem both_congruences {p x : ℕ} (hp : p.Prime) (hp5 : 5 < p)
    (lo : p < 5*x) (hi : 5*x ≤ 3*p) (u : ℕ) (hu : u ∣ (p*x)^2)
    (hd : 5*x-p ∣ p*x+u) :
    ∃ v : ℕ, u*v = (p*x)^2 ∧ (5*x-p) ∣ p*x+v := by
  obtain ⟨v, hv⟩ := hu
  exact ⟨v, hv.symm, complement (coprime_remainder hp hp5 lo hi) hv.symm hd⟩

/-- An ordered solution produces a divisor of the exact square using its first denominator. -/
theorem divisor_of_least {p x y z : ℕ} (hp : 0 < p) (hx : 0 < x)
    (hy : 0 < y) (hz : 0 < z) (hxy : x ≤ y) (hxz : x ≤ z)
    (h : 5*x*y*z = p*(y*z+x*z+x*y)) :
    p < 5*x ∧ 5*x ≤ 3*p ∧
      ∃ u : ℕ, u ∣ (p*x)^2 ∧ (5*x-p) ∣ p*x+u := by
  let r := 5*x-p
  let D := p*x
  have hyz : 0 < y*z := Nat.mul_pos hy hz
  have hpos : 0 < x*z := Nat.mul_pos hx hz
  have hs : y*z < y*z+x*z+x*y := by omega
  have hlo : p < 5*x := by
    have hn := Nat.mul_lt_mul_of_pos_left hs hp
    rw [← h] at hn
    exact Nat.lt_of_mul_lt_mul_right (show p*(y*z) < 5*x*(y*z) by
      simpa only [Nat.mul_assoc] using hn)
  have hsum : y*z+x*z+x*y ≤ 3*(y*z) := by
    have hxz' := Nat.mul_le_mul_right z hxy
    have hxy' : x*y ≤ y*z := by
      rw [Nat.mul_comm x y]
      exact Nat.mul_le_mul_left y hxz
    omega
  have hhi : 5*x ≤ 3*p := by
    apply Nat.le_of_mul_le_mul_right (c := y*z) _ hyz
    calc
      5*x*(y*z) = p*(y*z+x*z+x*y) := by simpa only [Nat.mul_assoc] using h
      _ ≤ p*(3*(y*z)) := Nat.mul_le_mul_left p hsum
      _ = 3*p*(y*z) := by ring
  have hadd : p+r = 5*x := by dsimp [r]; omega
  have hrprod : r*y*z = D*(y+z) := by
    have hh : (p+r)*y*z = p*(y*z+x*z+x*y) := by rw [hadd]; exact h
    dsimp [D]
    nlinarith only [hh]
  have hDy : D ≤ r*y := by
    by_contra! hn
    have hlt := Nat.mul_lt_mul_of_pos_right hn hz
    have hle : D*z ≤ D*(y+z) := Nat.mul_le_mul_left D (by omega)
    omega
  have hDz : D ≤ r*z := by
    by_contra! hn
    have hlt := Nat.mul_lt_mul_of_pos_right hn hy
    have hle : D*y ≤ D*(y+z) := Nat.mul_le_mul_left D (by omega)
    have hs' : r*z*y = D*(y+z) := by rw [← hrprod]; ring
    omega
  let u := r*y-D
  let v := r*z-D
  have huy : D+u = r*y := by dsimp [u]; omega
  have hvz : D+v = r*z := by dsimp [v]; omega
  have he : (D+u)*(D+v) = D*((D+u)+(D+v)) := by
    rw [huy, hvz]
    calc
      (r*y)*(r*z) = r*(r*y*z) := by ring
      _ = D*(r*y+r*z) := by rw [hrprod]; ring
  have huv : D^2 = u*v := by nlinarith only [he]
  exact ⟨hlo, hhi, u, ⟨v, huv⟩, ⟨y, huy⟩⟩

/-- With the second denominator at most the third, the first complementary factor is at
most the unsquared denominator. Only the lower half of the divisor pairs needs testing. -/
theorem small_factor {r D y z : ℕ} (hz : 0 < z) (hyz : y ≤ z)
    (hp : r*y*z = D*(y+z)) :
    r*y-D ≤ D := by
  have h : r*y ≤ 2*D := by
    apply Nat.le_of_mul_le_mul_right (c := z) _ hz
    calc
      r*y*z = D*(y+z) := hp
      _ ≤ D*(2*z) := Nat.mul_le_mul_left D (by omega)
      _ = 2*D*z := by ring
  omega

def Solution (p : ℕ) : Prop :=
  ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧
    5*x*y*z = p*(y*z+x*z+x*y)

theorem least_first {p : ℕ} (hs : Solution p) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x ≤ y ∧ x ≤ z ∧
      5*x*y*z = p*(y*z+x*z+x*y) := by
  obtain ⟨x,y,z,hx,hy,hz,h⟩ := hs
  by_cases hxy : x ≤ y
  · by_cases hxz : x ≤ z
    · exact ⟨x,y,z,hx,hy,hz,hxy,hxz,h⟩
    · refine ⟨z,x,y,hz,hx,hy,by omega,by omega,?_⟩
      calc
        5*z*x*y = 5*x*y*z := by ring
        _ = p*(y*z+x*z+x*y) := h
        _ = p*(x*y+z*y+z*x) := by ring
  · by_cases hyz : y ≤ z
    · refine ⟨y,x,z,hy,hx,hz,by omega,hyz,?_⟩
      calc
        5*y*x*z = 5*x*y*z := by ring
        _ = p*(y*z+x*z+x*y) := h
        _ = p*(x*z+y*z+y*x) := by ring
    · refine ⟨z,x,y,hz,hx,hy,by omega,by omega,?_⟩
      calc
        5*z*x*y = 5*x*y*z := by ring
        _ = p*(y*z+x*z+x*y) := h
        _ = p*(x*y+z*y+z*x) := by ring

private theorem from_pair {p x u v : ℕ} (hp : 0 < p) (hx : p < 5*x)
    (hprod : u*v = (p*x)^2)
    (hu : 5*x-p ∣ p*x+u) (hv : 5*x-p ∣ p*x+v) : Solution p := by
  let r := 5*x-p
  let D := p*x
  have hr : 0 < r := Nat.sub_pos_of_lt hx
  have hadd : p+r = 5*x := by dsimp [r]; omega
  have hxp : 0 < x := by omega
  have hD : 0 < D := Nat.mul_pos hp hxp
  obtain ⟨y, hy : D+u = r*y⟩ := hu
  obtain ⟨z, hz : D+v = r*z⟩ := hv
  have hyp : 0 < y := by
    by_contra! hn
    rw [show y=0 by omega, Nat.mul_zero] at hy
    omega
  have hzp : 0 < z := by
    by_contra! hn
    rw [show z=0 by omega, Nat.mul_zero] at hz
    omega
  have hpairs : r*y*z = D*(y+z) := by
    apply Nat.eq_of_mul_eq_mul_left hr
    calc
      r*(r*y*z) = (r*y)*(r*z) := by ring
      _ = (D+u)*(D+v) := by rw [← hy, ← hz]
      _ = D^2 + D*u + D*v + u*v := by ring
      _ = D*((D+u)+(D+v)) := by
        change u*v=D^2 at hprod
        rw [hprod]
        ring
      _ = r*(D*(y+z)) := by rw [hy,hz]; ring
  refine ⟨x,y,z,hxp,hyp,hzp,?_⟩
  calc
    5*x*y*z = (p+r)*y*z := by rw [hadd]
    _ = p*(y*z)+r*y*z := by ring
    _ = p*(y*z+x*z+x*y) := by rw [hpairs]; dsimp [D]; ring

/-- An exact search for primes above five. Given x, only one positive divisor of (p*x)^2
and one modular condition are required. -/
theorem criterion {p : ℕ} (hp : p.Prime) (hp5 : 5 < p) :
    Solution p ↔ ∃ x u : ℕ, p < 5*x ∧ 5*x ≤ 3*p ∧
      u ∣ (p*x)^2 ∧ (5*x-p) ∣ p*x+u := by
  constructor
  · intro hs
    obtain ⟨x,y,z,hx,hy,hz,hxy,hxz,h⟩ := least_first hs
    obtain ⟨lo,hi,u,hu,hd⟩ := divisor_of_least hp.pos hx hy hz hxy hxz h
    exact ⟨x,u,lo,hi,hu,hd⟩
  · rintro ⟨x,u,lo,hi,hu,hd⟩
    obtain ⟨v,hprod,hv⟩ := both_congruences hp hp5 lo hi u hu hd
    exact from_pair hp.pos lo hprod hd hv

/-- Only divisors up to the square root are necessary: the complementary congruence
supplies the smaller member of each pair. Positivity follows from p*x > 0. -/
theorem small_criterion {p : ℕ} (hp : p.Prime) (hp5 : 5 < p) :
    Solution p ↔ ∃ x u : ℕ, p < 5*x ∧ 5*x ≤ 3*p ∧
      0 < u ∧ u ≤ p*x ∧ u ∣ (p*x)^2 ∧ (5*x-p) ∣ p*x+u := by
  rw [criterion hp hp5]
  constructor
  · rintro ⟨x,u,hlo,hhi,hdiv,hres⟩
    have hx : 0 < x := by omega
    have hpX : 0 < p*x := Nat.mul_pos hp.pos hx
    have hpow : 0 < (p*x)^2 := pow_pos hpX _
    by_cases hsmall : u ≤ p*x
    · exact ⟨x,u,hlo,hhi,Nat.pos_of_dvd_of_pos hdiv hpow,hsmall,hdiv,hres⟩
    · obtain ⟨v,hprod,hv⟩ := both_congruences hp hp5 hlo hhi u hdiv hres
      have hother : v ∣ (p*x)^2 := ⟨u,by rw [← hprod, Nat.mul_comm]⟩
      have hvsmall : v ≤ p*x := by
        by_contra! hn
        have hu' : p*x < u := by omega
        have hl := Nat.mul_lt_mul_of_pos_right hu' hpX
        have hr := Nat.mul_le_mul_left u hn.le
        have he : (p*x)*(p*x) = u*v := by simpa only [pow_two] using hprod.symm
        omega
      exact ⟨x,v,hlo,hhi,Nat.pos_of_dvd_of_pos hother hpow,hvsmall,hother,hv⟩
  · rintro ⟨x,u,hlo,hhi,_,_,hd,hr⟩
    exact ⟨x,u,hlo,hhi,hd,hr⟩

end SierpinskiSingleDivisor
