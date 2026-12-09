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
  exact (Nat.mul_le_mul_left hp.pos).mp combined

end SierpinskiOrderedEgyptian
