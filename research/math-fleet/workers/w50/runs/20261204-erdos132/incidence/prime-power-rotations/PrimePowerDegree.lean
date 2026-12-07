import Mathlib

namespace Erdos132.PrimePowerDegree

open Finset

/-- A unique possible degree-three center cannot make an edge label abundant. -/
theorem one_center {ι : Type*} [DecidableEq ι] (A : Finset ι) (deg : ι → ℕ)
    (m : ℕ) (handshake : ∑ x ∈ A, deg x = 2*m) (c : ι)
    (cap : ∀ x ∈ A, deg x ≤ 2 + (if x = c then 1 else 0)) : m ≤ A.card := by
  classical
  have h := Finset.sum_le_sum cap
  simp only [Finset.sum_add_distrib] at h
  have exc : (∑ x ∈ A, (if x = c then 1 else 0 : ℕ)) ≤ 1 := by
    by_cases hc : c ∈ A <;> simp [hc]
  have base : (∑ _x ∈ A, (2 : ℕ)) = 2*A.card := by simp [Nat.mul_comm]
  rw [base,handshake] at h
  omega

/-- The two-center cubic case forces exact saturation, including at ordinary sites. -/
theorem saturated {ι : Type*} [DecidableEq ι] (A : Finset ι) (deg limit : ι → ℕ)
    (m : ℕ) (handshake : ∑ x ∈ A, deg x = 2*m)
    (abundant : A.card < m) (budget : ∑ x ∈ A, limit x = 2*A.card+2)
    (cap : ∀ x ∈ A, deg x ≤ limit x) :
    m = A.card+1 ∧ ∀ x ∈ A, deg x = limit x := by
  classical
  have upper := Finset.sum_le_sum cap
  rw [handshake,budget] at upper
  have exactCount : m = A.card+1 := by omega
  refine ⟨exactCount,?_⟩
  intro x hx
  have remaining := Finset.sum_le_sum (s := A.erase x) (f := deg) (g := limit)
    (fun y hy => cap y (Finset.mem_of_mem_erase hy))
  have hd := Finset.add_sum_erase A deg hx
  have hl := Finset.add_sum_erase A limit hx
  have localCap := cap x hx
  omega

/-- The squared length of an Eisenstein displacement cannot be 2. -/
theorem eisenstein_gap (x y : ℤ) (pos : 0 < x^2-x*y+y^2)
    (small : x^2-x*y+y^2 < 3) : x^2-x*y+y^2 = 1 := by
  have forbidden : ∀ a b : ZMod 3, a^2-a*b+b^2 ≠ 2 := by decide
  by_contra h
  have eq : x^2-x*y+y^2 = 2 := by omega
  have modEq := congrArg (fun z : ℤ => (z : ZMod 3)) eq
  push_cast at modEq
  exact forbidden _ _ modEq

/-- Reflected equidistant common centers double the perpendicular height. -/
theorem reflected_centers {z w : ℂ} (hz : z.re = 1/2) (hw : w.re = 1/2)
    (mirror : w.im = -z.im) : Complex.normSq (z-w) = 4*z.im^2 := by
  rw [Complex.normSq_apply,Complex.sub_re,Complex.sub_im,hz,hw,mirror]
  ring

#print axioms one_center
#print axioms saturated
#print axioms eisenstein_gap
#print axioms reflected_centers

end Erdos132.PrimePowerDegree
