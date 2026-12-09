import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! In an ordered positive decomposition of 5/p with p prime and greater than
five, the largest denominator is always a multiple of p. This yields a two-
variable integral equation and a quantitative gap when p does not divide the
middle denominator. -/
namespace SierpinskiOrderedEgyptian

private theorem first_bound {p x y z : ℕ} (hp : p.Prime)
    (xy : x ≤ y) (yz : y ≤ z) (hy : 0 < y) (hz : 0 < z)
    (eqn : 5*x*y*z = p*(y*z+x*z+x*y)) : 5*x ≤ 3*p := by
  have cap : y*z+x*z+x*y ≤ 3*(y*z) := by
    nlinarith only [Nat.mul_le_mul_right z xy,Nat.mul_le_mul_right y (xy.trans yz)]
  by_contra! h
  have bad := Nat.mul_lt_mul_of_pos_right h (Nat.mul_pos hy hz)
  have bound := Nat.mul_le_mul_left p cap
  nlinarith only [bad,bound,eqn]

private theorem drop_shared {p x u v : ℕ} (hp : 0 < p)
    (eqn : 5*x*(p*u)*v = p*((p*u)*v+x*v+x*(p*u))) :
    v ∣ p*(u*x) := by
  have red : 5*x*u*v = p*u*v+x*v+p*(u*x) := by
    apply Nat.eq_of_mul_eq_mul_left hp
    calc
      p*(5*x*u*v) = 5*x*(p*u)*v := by ring
      _ = p*((p*u)*v+x*v+x*(p*u)) := eqn
      _ = p*(p*u*v+x*v+p*(u*x)) := by ring
  have h : v ∣ (p*u*v+x*v)+p*(u*x) := by
    rw [←red]
    exact dvd_mul_left v (5*x*u)
  have first : v ∣ p*u*v+x*v := Nat.dvd_add (dvd_mul_left v (p*u)) (dvd_mul_left v x)
  exact (Nat.dvd_add_right first).mp h

theorem largest_denominator {p x y z : ℕ} (hp : p.Prime) (p5 : 5 < p)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (xy : x ≤ y) (yz : y ≤ z)
    (eqn : 5*x*y*z = p*(y*z+x*z+x*y)) : p ∣ z := by
  have bound := first_bound hp xy yz hy hz eqn
  have xp : x < p := by omega
  by_contra miss
  have all : p ∣ 5*x*y*z := by rw [eqn]; exact dvd_mul_right p _
  have inside : p ∣ 5*x*y := (hp.dvd_mul.mp all).resolve_right miss
  have no5 : ¬p ∣ 5 := fun h => (Nat.not_le_of_lt p5) (Nat.le_of_dvd (by decide) h)
  have nox : ¬p ∣ x := fun h => (Nat.not_le_of_lt xp) (Nat.le_of_dvd hx h)
  have mid : p ∣ y := (hp.dvd_mul.mp inside).resolve_left (fun h =>
    (hp.dvd_mul.mp h).elim no5 nox)
  obtain ⟨m,em⟩ := mid
  have hm : 0 < m := by by_contra! bad; have : m=0 := by omega; simp [em,this] at hy
  have zm : z ∣ m*x := (hp.coprime_iff_not_dvd.mpr miss).symm.dvd_of_dvd_mul_left
    (drop_shared hp.pos (by simpa only [em] using eqn))
  have small := Nat.le_of_dvd (Nat.mul_pos hm hx) zm
  have strict := Nat.mul_lt_mul_of_pos_left xp hm
  rw [em,Nat.mul_comm p m] at yz
  omega

/-- Positive ordered solutions are parameterized by the middle denominator
and the quotient of the largest denominator by the prime. -/
theorem ordered_iff {p x : ℕ} (hp : p.Prime) (p5 : 5 < p) (hx : 0 < x) :
    (∃ y z : ℕ, x ≤ y ∧ y ≤ z ∧ 5*x*y*z = p*(y*z+x*z+x*y)) ↔
    ∃ y t : ℕ, x ≤ y ∧ y ≤ p*t ∧ 5*x*y*t = p*y*t+x*p*t+x*y := by
  constructor
  · rintro ⟨y,z,xy,yz,h⟩
    obtain ⟨t,et⟩ := largest_denominator hp p5 hx (by omega) (by omega) xy yz h
    refine ⟨y,t,xy,et ▸ yz,?_⟩
    apply Nat.eq_of_mul_eq_mul_left hp.pos
    calc
      p*(5*x*y*t) = 5*x*y*z := by rw [et]; ring
      _ = p*(y*z+x*z+x*y) := h
      _ = p*(p*y*t+x*p*t+x*y) := by rw [et]; ring
  · rintro ⟨y,t,xy,yz,h⟩
    refine ⟨y,p*t,xy,yz,?_⟩
    calc
      5*x*y*(p*t) = p*(5*x*y*t) := by ring
      _ = p*(p*y*t+x*p*t+x*y) := by rw [h]
      _ = p*(y*(p*t)+x*(p*t)+x*y) := by ring

/-- If only the largest of the last two denominators is divisible by p, their
ratio is at least p/x, hence at least 5/3. -/
theorem middle_gap {p x y z : ℕ} (hp : p.Prime) (p5 : 5 < p)
    (hx : 0 < x) (xy : x ≤ y) (yz : y ≤ z) (miss : ¬p ∣ y)
    (eqn : 5*x*y*z = p*(y*z+x*z+x*y)) : p*y ≤ x*z ∧ 5*y ≤ 3*z := by
  obtain ⟨t,et⟩ := largest_denominator hp p5 hx (by omega) (by omega) xy yz eqn
  have ht : 0 < t := by by_contra! bad; have : t=0 := by omega; simp [et,this] at yz; omega
  have swapped : 5*x*(p*t)*y = p*((p*t)*y+x*y+x*(p*t)) := by
    calc
      5*x*(p*t)*y = 5*x*y*z := by rw [et]; ring
      _ = p*(y*z+x*z+x*y) := eqn
      _ = p*((p*t)*y+x*y+x*(p*t)) := by rw [et]; ring
  have div : y ∣ t*x := (hp.coprime_iff_not_dvd.mpr miss).symm.dvd_of_dvd_mul_left
    (drop_shared hp.pos swapped)
  have size := Nat.le_of_dvd (Nat.mul_pos ht hx) div
  have first : p*y ≤ x*z := by
    calc p*y ≤ p*(t*x) := Nat.mul_le_mul_left p size
         _ = x*z := by rw [et]; ring
  refine ⟨first,?_⟩
  have cap := first_bound hp xy yz (by omega) (by omega) eqn
  have combined : p*(5*y) ≤ p*(3*z) := by
    nlinarith only [Nat.mul_le_mul_left 5 first,Nat.mul_le_mul_right z cap]
  by_contra! bad
  exact (Nat.not_lt_of_ge combined) (Nat.mul_lt_mul_of_pos_left bad hp.pos)


private theorem factor_balance {p x y t f a b : ℕ} (hf : 0 < f)
    (hy : f*y=p*x+a) (ht : f*t=x+b) :
    f*y*t=p*x*t+x*y ↔ a*b=p*x*x := by
  have eqn : a*b+f*(p*x*t+x*y) = p*x*x+f*(f*y*t) := by
    calc
      a*b+f*(p*x*t+x*y) = a*b+p*x*(f*t)+x*(f*y) := by ring
      _ = a*b+p*x*(x+b)+x*(p*x+a) := by rw [ht,hy]
      _ = p*x*x+(p*x+a)*(x+b) := by ring
      _ = p*x*x+(f*y)*(f*t) := by rw [ht,hy]
      _ = p*x*x+f*(f*y*t) := by ring
  constructor
  · intro h; rw [h] at eqn; omega
  · intro h; rw [h] at eqn
    exact Nat.eq_of_mul_eq_mul_left hf (show f*(f*y*t)=f*(p*x*t+x*y) by omega)

private theorem offset_equation {p x y t f : ℕ} (total : 5*x=p+f) :
    5*x*y*t=p*y*t+x*p*t+x*y ↔ f*y*t=p*x*t+x*y := by
  have sum : 5*x*y*t=p*y*t+f*y*t := by rw [total]; ring
  have ex : x*p*t=p*x*t := by ring
  rw [sum,ex]
  omega

/-- Fix the smallest denominator x and positive offset f=5x-p. The two
positive factors of p*x² determine the entire ordered triple, including
which of the two complementary factors is on the largest-denominator side. -/
theorem ordered_iff_divisor_pair {p x f : ℕ} (hp : p.Prime) (p5 : 5<p)
    (hx : 0<x) (hf : 0<f) (total : 5*x=p+f) :
    (∃ y z : ℕ, x≤y ∧ y≤z ∧ 5*x*y*z=p*(y*z+x*z+x*y)) ↔
    ∃ a b : ℕ, 0<a ∧ 0<b ∧ a*b=p*x*x ∧ f∣p*x+a ∧ f∣x+b ∧
      f*x≤p*x+a ∧ a≤p*b := by
  rw [ordered_iff hp p5 hx]
  constructor
  · rintro ⟨y,t,xy,yt,form⟩
    have hy : 0<y := by omega
    have ht : 0<t := by by_contra! bad; have : t=0 := by omega; simp [this] at yt; omega
    have reduced := (offset_equation total).mp form
    have left : p*x<f*y := by
      by_contra! neg
      have e := Nat.mul_le_mul_right t neg
      nlinarith only [reduced,e,Nat.mul_pos hx hy]
    have right : x<f*t := by
      by_contra! neg
      have e := Nat.mul_le_mul_right y neg
      nlinarith only [reduced,e,Nat.mul_pos (Nat.mul_pos hp.pos hx) ht]
    let a := f*y-p*x
    let b := f*t-x
    have ea : f*y=p*x+a := by dsimp [a]; omega
    have eb : f*t=x+b := by dsimp [b]; omega
    have limits : p*x+a ≤ p*x+p*b := by
      calc p*x+a = f*y := ea.symm
           _ ≤ f*(p*t) := Nat.mul_le_mul_left f yt
           _ = p*(f*t) := by ring
           _ = p*x+p*b := by rw [eb]; ring
    exact ⟨a,b,by dsimp [a]; omega,by dsimp [b]; omega,
      (factor_balance hf ea eb).mp reduced,⟨y,ea.symm⟩,⟨t,eb.symm⟩,
      ea ▸ Nat.mul_le_mul_left f xy,by omega⟩
  · rintro ⟨a,b,_,_,ab,⟨y,ey⟩,⟨t,et⟩,low,ordered⟩
    have xy : x≤y := by
      by_contra! bad
      have strict := Nat.mul_lt_mul_of_pos_left bad hf
      omega
    have yt : y≤p*t := by
      by_contra! bad
      have strict := Nat.mul_lt_mul_of_pos_left bad hf
      have eqn : f*(p*t)=p*x+p*b := by
        calc f*(p*t) = p*(f*t) := by ring
             _ = p*(x+b) := by rw [←et]
             _ = p*x+p*b := by ring
      omega
    exact ⟨y,t,xy,yt,(offset_equation total).mpr ((factor_balance hf ey.symm et.symm).mpr ab)⟩

end SierpinskiOrderedEgyptian
