import Mathlib

namespace Erdos132.EllipticChords

/-- On the unit circle complex conjugation becomes inversion. The real-affine
coordinate map is an affine combination of the two Laurent monomials. -/
theorem chord_difference {K : Type*} [Field K] (a b z w : K)
    (hz : z ≠ 0) (hw : w ≠ 0) :
    (a*z+b/z)-(a*w+b/w) = (z-w)*(a-b/(z*w)) := by
  field_simp
  <;> ring

theorem circle_chord_factor {K : Type*} [Field K] (z w : K)
    (hz : z ≠ 0) (hw : w ≠ 0) :
    (z-w)*(1/z-1/w) = 2-z/w-w/z := by
  field_simp
  <;> ring

theorem ellipse_axis_factor {K : Type*} [Field K] (a b A B y : K)
    (hy : y ≠ 0) :
    (a-b/y)*(A-B*y) = (a*A+b*B) - (a*B)*y - (b*A)/y := by
  field_simp
  <;> ring

def level {K : Type*} [Field K] (C E G L X Y : K) : K :=
  (2-X-X⁻¹)*(C+E*Y+G*Y⁻¹)-L

theorem excludes_equal_argument {K : Type*} [Field K]
    (C E G L y : K) (hL : L ≠ 0) : level C E G L 1 y ≠ 0 := by
  simpa [level] using hL

theorem pencil_is_monic {K : Type*} [Field K] (C E G L X Y : K)
    (hE : E ≠ 0) (hx : 2-X-X⁻¹ ≠ 0) (hy : Y ≠ 0) :
    level C E G L X Y = 0 ↔
      Y^2 + ((C-L/(2-X-X⁻¹))/E)*Y + G/E = 0 := by
  let q := 2-X-X⁻¹
  change q*(C+E*Y+G*Y⁻¹)-L = 0 ↔ Y^2+((C-L/q)/E)*Y+G/E=0
  have hq : q ≠ 0 := hx
  have hunit : q*E ≠ 0 := mul_ne_zero hq hE
  have eq : (q*(C+E*Y+G*Y⁻¹)-L)*Y =
      (q*E)*(Y^2+((C-L/q)/E)*Y+G/E) := by
    field_simp [hE,hq,hy]
    <;> ring
  constructor
  · intro h
    rw [h,zero_mul] at eq
    exact (mul_eq_zero.mp eq.symm).resolve_left hunit
  · intro h
    rw [h,mul_zero] at eq
    exact (mul_eq_zero.mp eq).resolve_right hy

/-- Any equality of two different Euclidean displacement dyads has negative
determinant unless their vectors are parallel. -/
theorem dyad_difference_det (x y u v : ℝ) :
    (x^2-u^2)*(y^2-v^2)-(x*y-u*v)^2 = -(x*v-y*u)^2 := by ring

/-- Two translated copies of one nonzero chord cannot both be diameters. -/
theorem parallel_diameter_unique (x y u v : ℝ)
    (plus : (x+u)^2+(y+v)^2 ≤ x^2+y^2)
    (minus : (x-u)^2+(y-v)^2 ≤ x^2+y^2) : u=0 ∧ v=0 := by
  have h₁ : u*u=0 := by nlinarith only [plus,minus,sq_nonneg u,sq_nonneg v]
  have h₂ : v*v=0 := by nlinarith only [plus,minus,sq_nonneg u,sq_nonneg v]
  exact ⟨(mul_eq_zero.mp h₁).elim id id,(mul_eq_zero.mp h₂).elim id id⟩

/-- Convert any uniform hull multiplicity bound into the large-hull case. -/
theorem uniform_hull_cut {h a t B : ℕ} (tbound : t≤B) (abound : a≤2*B)
    (large : 3*B≤h) : ¬ h+1≤t+a := by omega

theorem torsion_total_cut {n h : ℕ} (packing : 9*(n+1)<59*h)
    (small : h≤263) : n≤1723 := by omega

theorem odd_total_cut {n h : ℕ} (packing : 9*(n+1)<59*h)
    (small : h≤23) : n≤149 := by omega

#print axioms chord_difference
#print axioms circle_chord_factor
#print axioms ellipse_axis_factor
#print axioms excludes_equal_argument
#print axioms pencil_is_monic
#print axioms dyad_difference_det
#print axioms parallel_diameter_unique
#print axioms uniform_hull_cut
#print axioms torsion_total_cut
#print axioms odd_total_cut

end Erdos132.EllipticChords
