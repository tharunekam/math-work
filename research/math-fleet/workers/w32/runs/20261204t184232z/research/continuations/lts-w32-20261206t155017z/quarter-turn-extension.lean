import Mathlib

namespace Fleet661

theorem quarter_opposite_radial_zero {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    {a b u : F} (hp : a + b + 2*u = 0) (hm : a + b - 2*u = 0) :
    a + b = 0 := by
  have h : (2 : F) * (a+b) = 0 := by
    linear_combination hp + hm
  exact (mul_eq_zero.mp h).resolve_left h2

theorem quarter_adjacent_radial_zero {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    {a b u v : F} (hprod : u^2 + v^2 = a*b)
    (hu : a+b+2*u = 0) (hv : a+b+2*v = 0) : a^2+b^2 = 0 := by
  have h : (2 : F) * (a^2+b^2) = 0 := by
    linear_combination (a+b-2*u)*hu + (a+b-2*v)*hv + 4*hprod
  exact (mul_eq_zero.mp h).resolve_left h2

theorem quarter_radial_both_zero {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    {a b : F} (hs : a+b = 0) (ht : a^2+b^2 = 0) : a = 0 ∧ b = 0 := by
  have h : (2 : F) * (a^2) = 0 := by
    linear_combination (a-b)*hs + ht
  have ha : a^2 = 0 := (mul_eq_zero.mp h).resolve_left h2
  have ha0 : a*a = 0 := by simpa [pow_two] using ha
  have ha' : a = 0 := (mul_eq_zero.mp ha0).elim id id
  exact ⟨ha', by simpa [ha'] using hs⟩

theorem quarter_two_palette_midpoint (s u lo hi : ℝ) (hu : u ≠ 0)
    (hp : s+u=lo ∨ s+u=hi) (hm : s-u=lo ∨ s-u=hi) : 2*s=lo+hi := by
  rcases hp with hp | hp <;> rcases hm with hm | hm
  · exfalso
    exact hu (by linarith)
  · linarith
  · linarith
  · exfalso
    exact hu (by linarith)

theorem quarter_two_palette_offset_sq (s u lo hi : ℝ)
    (hs : 2*s=lo+hi) (hp : s+u=lo ∨ s+u=hi) :
    4*u^2=(hi-lo)^2 := by
  rcases hp with hp | hp
  · have h : 2*u=lo-hi := by linarith
    calc
      4*u^2=(2*u)^2 := by ring
      _=(lo-hi)^2 := by rw [h]
      _=(hi-lo)^2 := by ring
  · have h : 2*u=hi-lo := by linarith
    calc
      4*u^2=(2*u)^2 := by ring
      _=(hi-lo)^2 := by rw [h]

def quarterTwoA : Finset (ℕ × ℕ) := {(11,16),(21,16),(16,11),(16,21)}
def quarterTwoB : Finset (ℕ × ℕ) := {(0,0),(0,32),(32,0),(32,32)}

def quarterTwoSq (p : (ℕ × ℕ) × (ℕ × ℕ)) : ℕ :=
  (Nat.dist p.1.1 p.2.1)^2 + (Nat.dist p.1.2 p.2.2)^2

theorem quarterTwo_certificate :
    quarterTwoA.card = 4 ∧ quarterTwoB.card = 4 ∧ Disjoint quarterTwoA quarterTwoB ∧
    (quarterTwoA.product quarterTwoB).image quarterTwoSq = ({377,697} : Finset ℕ) := by
  decide

theorem quarterTwo_divisors :
    13 ∣ (377 : ℕ) ∧ 29 ∣ (377 : ℕ) ∧
    17 ∣ (697 : ℕ) ∧ 41 ∣ (697 : ℕ) ∧ Nat.gcd 377 697 = 1 := by
  decide

end Fleet661
