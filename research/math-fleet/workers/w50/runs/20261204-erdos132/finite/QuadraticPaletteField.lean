import QuadraticPaletteAlgebra
import Mathlib.Algebra.Field.Subfield.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Erdos132.QuadraticPaletteField
open Erdos132.QuadraticPaletteAlgebra

/-- Evaluation at x detects every nonzero polynomial of degree at most two. -/
def Independent (K : Subfield ℝ) (x : ℝ) : Prop :=
  ∀ a b c : K, (a:ℝ)*x^2+(b:ℝ)*x+(c:ℝ)=0 →
    (a:ℝ)=0 ∧ (b:ℝ)=0 ∧ (c:ℝ)=0

variable {K : Subfield ℝ} {x : ℝ}

/-- Evaluation detects all nonzero affine polynomials. -/
def LinearAt (K : Subfield ℝ) (x : ℝ) : Prop :=
  ∀ b c : K, (b:ℝ)*x+(c:ℝ)=0 → (b:ℝ)=0 ∧ (c:ℝ)=0

theorem linear_of_not_mem (outside : x∉K) : LinearAt K x := by
  intro b c eq
  by_cases bz : (b:ℝ)=0
  · exact ⟨bz,by simpa [bz] using eq⟩
  · exfalso
    apply outside
    have expr : x= -(c:ℝ)/(b:ℝ) := (eq_div_iff bz).mpr (by linear_combination eq)
    rw [expr]
    exact K.div_mem (K.neg_mem c.property) b.property

theorem inv_not_mem (outside : x∉K) : x⁻¹∉K := by
  intro h
  exact outside (by simpa only [inv_inv] using K.inv_mem h)

theorem linear (free : Independent K x) (b c : K) (eq : (b:ℝ)*x+(c:ℝ)=0) :
    (b:ℝ)=0 ∧ (c:ℝ)=0 :=
  (free 0 b c (by simpa using eq)).2

theorem reciprocal (free : Independent K x) (nx : x≠0) : Independent K x⁻¹ := by
  intro a b c eq
  have reverse : (c:ℝ)*x^2+(b:ℝ)*x+(a:ℝ)=0 := by
    field_simp [nx] at eq
    nlinarith only [eq]
  obtain ⟨cz,bz,az⟩ := free c b a reverse
  exact ⟨az,bz,cz⟩

/-- A fixed nondegenerate frame forces every affine distance coordinate
of its fourth site to have zero slope. The input identity is the usual
two-anchor Gram identity, with h the positive Heron determinant. -/
theorem frame_slopes (free : Independent K x)
    (d h s₀ s₁ u₀ u₁ v₀ v₁ : K) (hd : 0<(d:ℝ)) (hh : 0<(h:ℝ))
    (row : 4*(d:ℝ)*(h:ℝ)*((s₀:ℝ)+x*(s₁:ℝ)) =
      (h:ℝ)*((u₀:ℝ)+x*(u₁:ℝ))^2+((v₀:ℝ)+x*(v₁:ℝ))^2) :
    (s₁:ℝ)=0 ∧ (u₁:ℝ)=0 ∧ (v₁:ℝ)=0 := by
  let a : K := h*u₁^2+v₁^2
  let b : K := 2*h*u₀*u₁+2*v₀*v₁-4*d*h*s₁
  let c : K := h*u₀^2+v₀^2-4*d*h*s₀
  have polynomial : (a:ℝ)*x^2+(b:ℝ)*x+(c:ℝ)=0 := by
    dsimp only [a,b,c]
    push_cast
    rw [frame]
    linarith only [row]
  obtain ⟨az,bz,_⟩ := free a b c polynomial
  have av : (h:ℝ)*(u₁:ℝ)^2+(v₁:ℝ)^2=0 := by simpa [a] using az
  have bv : 2*(h:ℝ)*(u₀:ℝ)*(u₁:ℝ)+2*(v₀:ℝ)*(v₁:ℝ)-4*(d:ℝ)*(h:ℝ)*(s₁:ℝ)=0 := by
    simpa [b] using bz
  have hu : (u₁:ℝ)=0 := by
    by_contra ne
    have pos := mul_pos hh (sq_pos_of_ne_zero ne)
    nlinarith only [av,pos,sq_nonneg (v₁:ℝ)]
  have hv : (v₁:ℝ)=0 := by
    rw [hu] at av
    nlinarith only [av]
  have hs : (s₁:ℝ)=0 := by
    rw [hu,hv] at bv
    have scale : 0<4*(d:ℝ)*(h:ℝ) := by positivity
    have product : (4*(d:ℝ)*(h:ℝ))*(s₁:ℝ)=0 := by linarith only [bv]
    exact (mul_eq_zero.mp product).resolve_left scale.ne'
  exact ⟨hs,hu,hv⟩

/-- The variance identity excludes three opposite-colour spokes. -/
theorem not_all_variable_linear (free : LinearAt K x) (t d a b c : K)
    (ht : 0<(t:ℝ)) (lt : (t:ℝ)<1) (hd : 0<(d:ℝ)) :
    (1-(t:ℝ))*(x*(a:ℝ))+(t:ℝ)*(x*(b:ℝ))-x*(c:ℝ) ≠
          (t:ℝ)*(1-(t:ℝ))*(d:ℝ) := by
  intro eq
  have row : (((1-t)*a+t*b-c:K):ℝ)*x+((-(t*(1-t)*d):K):ℝ)=0 := by
    push_cast
    linear_combination eq
  have hz := (free ((1-t)*a+t*b-c) (-(t*(1-t)*d)) row).2
  have positive := mul_pos (mul_pos ht (sub_pos.mpr lt)) hd
  have val : -((t:ℝ)*(1-(t:ℝ))*(d:ℝ))=0 := by simpa using hz
  linarith

theorem not_all_variable (free : Independent K x) (t d a b c : K)
    (ht : 0<(t:ℝ)) (lt : (t:ℝ)<1) (hd : 0<(d:ℝ)) :
    (1-(t:ℝ))*(x*(a:ℝ))+(t:ℝ)*(x*(b:ℝ))-x*(c:ℝ) ≠
          (t:ℝ)*(1-(t:ℝ))*(d:ℝ) :=
  not_all_variable_linear (linear free) t d a b c ht lt hd

/-- If both end spokes vary then their positive slopes cannot be offset
by a fixed spoke to the middle of the collinear triangle. -/
theorem not_middle_fixed_linear (free : LinearAt K x) (t d a b c : K)
    (ht : 0<(t:ℝ)) (lt : (t:ℝ)<1) (ha : 0<(a:ℝ)) (hb : 0<(b:ℝ)) :
    (1-(t:ℝ))*(x*(a:ℝ))+(t:ℝ)*(x*(b:ℝ))-(c:ℝ) ≠
       (t:ℝ)*(1-(t:ℝ))*(d:ℝ) := by
  intro eq
  have row : (((1-t)*a+t*b:K):ℝ)*x+((-c-t*(1-t)*d:K):ℝ)=0 := by
    push_cast
    linear_combination eq
  have zero := (free ((1-t)*a+t*b) (-c-t*(1-t)*d) row).1
  have val : (1-(t:ℝ))*(a:ℝ)+(t:ℝ)*(b:ℝ)=0 := by simpa using zero
  exact (add_pos (mul_pos (sub_pos.mpr lt) ha) (mul_pos ht hb)).ne' val

theorem not_middle_fixed (free : Independent K x) (t d a b c : K)
    (ht : 0<(t:ℝ)) (lt : (t:ℝ)<1) (ha : 0<(a:ℝ)) (hb : 0<(b:ℝ)) :
    (1-(t:ℝ))*(x*(a:ℝ))+(t:ℝ)*(x*(b:ℝ))-(c:ℝ) ≠
       (t:ℝ)*(1-(t:ℝ))*(d:ℝ) :=
  not_middle_fixed_linear (linear free) t d a b c ht lt ha hb

/-- A flat triangle cannot have exactly one varying squared length. -/
theorem not_flat_one (free : Independent K x) (a b c : K) (ha : 0<(a:ℝ)) :
    2*(x*(a:ℝ)*(b:ℝ)+x*(a:ℝ)*(c:ℝ)+(b:ℝ)*(c:ℝ))-
      (x*(a:ℝ))^2-(b:ℝ)^2-(c:ℝ)^2≠0 := by
  intro flat
  have row : ((-(a^2):K):ℝ)*x^2+((2*a*(b+c):K):ℝ)*x+
      ((2*b*c-b^2-c^2:K):ℝ)=0 := by
    push_cast
    rw [← one_side]
    exact flat
  have zero := (free (-(a^2)) (2*a*(b+c)) (2*b*c-b^2-c^2) row).1
  have az : -((a:ℝ)^2)=0 := by simpa using zero
  nlinarith only [az,sq_pos_of_pos ha]

/-- A flat triangle cannot have exactly two varying squared lengths. -/
theorem not_flat_two (free : Independent K x) (a b c : K) (hc : 0<(c:ℝ)) :
    2*(x*(a:ℝ)*(x*(b:ℝ))+x*(a:ℝ)*(c:ℝ)+x*(b:ℝ)*(c:ℝ))-
      (x*(a:ℝ))^2-(x*(b:ℝ))^2-(c:ℝ)^2≠0 := by
  intro flat
  have row : ((2*a*b-a^2-b^2:K):ℝ)*x^2+((2*c*(a+b):K):ℝ)*x+
      ((-(c^2):K):ℝ)=0 := by
    push_cast
    rw [← two_sides]
    exact flat
  have zero := (free (2*a*b-a^2-b^2) (2*c*(a+b)) (-(c^2)) row).2.2
  have cz : -((c:ℝ)^2)=0 := by simpa using zero
  nlinarith only [cz,sq_pos_of_pos hc]

end Erdos132.QuadraticPaletteField

#print axioms Erdos132.QuadraticPaletteField.linear
#print axioms Erdos132.QuadraticPaletteField.reciprocal
#print axioms Erdos132.QuadraticPaletteField.frame_slopes
#print axioms Erdos132.QuadraticPaletteField.not_all_variable
#print axioms Erdos132.QuadraticPaletteField.not_middle_fixed

#print axioms Erdos132.QuadraticPaletteField.not_flat_one
#print axioms Erdos132.QuadraticPaletteField.not_flat_two

#print axioms Erdos132.QuadraticPaletteField.linear_of_not_mem
#print axioms Erdos132.QuadraticPaletteField.inv_not_mem
#print axioms Erdos132.QuadraticPaletteField.not_all_variable_linear
#print axioms Erdos132.QuadraticPaletteField.not_middle_fixed_linear
