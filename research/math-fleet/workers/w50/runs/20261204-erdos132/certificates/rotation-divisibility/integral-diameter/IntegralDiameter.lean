import Mathlib

namespace Erdos132.IntegralDiameter

open Finset

/-- If the conjugate absolute values of a nonzero algebraic integer are bounded by one,
the lower bound on the absolute integral norm forces equality at each embedding. -/
theorem factor_one {ι : Type*} [DecidableEq ι] (S : Finset ι) (v : ι → ℝ)
    (nonneg : ∀ j ∈ S, 0 ≤ v j) (upper : ∀ j ∈ S, v j ≤ 1)
    (whole : 1 ≤ ∏ j ∈ S, v j) {i : ι} (hi : i ∈ S) : v i = 1 := by
  have rem : ∏ j ∈ S.erase i, v j ≤ 1 := Finset.prod_le_one
    (fun j hj => nonneg j (Finset.mem_of_mem_erase hj))
    (fun j hj => upper j (Finset.mem_of_mem_erase hj))
  apply le_antisymm (upper i hi)
  calc
    1 ≤ ∏ j ∈ S, v j := whole
    _ = v i * ∏ j ∈ S.erase i, v j := (Finset.mul_prod_erase S v hi).symm
    _ ≤ v i * 1 := mul_le_mul_of_nonneg_left rem (nonneg i hi)
    _ = v i := mul_one _

theorem equilateral {z : ℂ} (left : ‖z‖ = 1) (right : ‖1-z‖ = 1) :
    z.re = 1/2 ∧ z.im^2 = 3/4 := by
  have a : ‖z‖^2 = 1 := by rw [left]; norm_num
  have b : ‖1-z‖^2 = 1 := by rw [right]; norm_num
  rw [Complex.sq_norm,Complex.normSq_apply] at a b
  simp only [Complex.sub_re,Complex.one_re,Complex.sub_im,Complex.one_im,zero_sub] at b
  constructor
  · nlinarith
  · have h : z.re=1/2 := by nlinarith
    rw [h] at a
    nlinarith

/-- Equivalence with equal or diametrical is immediate once integral differences
are characterized. In particular two incident diameter edges have a third diameter. -/
theorem close_triangle (L : AddSubgroup ℂ) (A : Finset ℂ)
    (characterize : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → (x-y ∈ L ↔ dist x y = 1))
    {x y z : ℂ} (hx : x ∈ A) (hy : y ∈ A) (hz : z ∈ A)
    (xy : dist x y = 1) (yz : dist y z = 1) (xz : x ≠ z) : dist x z = 1 := by
  have xn : x ≠ y := by intro h; rw [h,dist_self] at xy; exact zero_ne_one xy
  have yn : y ≠ z := by intro h; rw [h,dist_self] at yz; exact zero_ne_one yz
  have a := (characterize x hx y hy xn).mpr xy
  have b := (characterize y hy z hz yn).mpr yz
  apply (characterize x hx z hz xz).mp
  simpa only [sub_add_sub_cancel] using L.add_mem a b

theorem side_spoke {x : ℝ} (lower : 0<x) (upper : x<1) :
    x^2 < x^2-x+1 ∧ (1-x)^2 < x^2-x+1 := by constructor <;> nlinarith

#print axioms factor_one
#print axioms equilateral
#print axioms close_triangle
#print axioms side_spoke

end Erdos132.IntegralDiameter
