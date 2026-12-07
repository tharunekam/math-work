import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic

namespace Erdos132.ShearPolynomials

open Finset Polynomial
open scoped Classical Polynomial

abbrev Plane := EuclideanSpace ℝ (Fin 2)

noncomputable def shear (t : ℝ) (x : Plane) : Plane := !₂[x 0+t*x 1,x 1]

theorem injective (t : ℝ) : Function.Injective (shear t) := by
  intro x y equal
  have a := congrArg (fun p : Plane => p 0) equal
  have b := congrArg (fun p : Plane => p 1) equal
  change x 0+t*x 1 = y 0+t*y 1 at a
  change x 1 = y 1 at b
  rw [b] at a
  ext i
  fin_cases i
  · change x 0 = y 0
    exact add_right_cancel a
  · change x 1 = y 1
    exact b

theorem subtract (t : ℝ) (a b : Plane) : shear t a-shear t b=shear t (a-b) := by
  ext i
  fin_cases i
  · change a 0+t*a 1-(b 0+t*b 1)=a 0-b 0+t*(a 1-b 1)
    ring
  · rfl

theorem negate (t : ℝ) (a : Plane) : shear t (-a)= -shear t a := by
  ext i
  fin_cases i
  · change -a 0+t*(-a 1)= -(a 0+t*a 1)
    ring
  · rfl

noncomputable def law (v : Plane) : ℝ[X] :=
  monomial 2 (v 1^2) + monomial 1 (2*v 0*v 1) + monomial 0 (v 0^2+v 1^2)

theorem eval_law (v : Plane) (t : ℝ) :
    (law v).eval t = (v 0+t*v 1)^2+(v 1)^2 := by
  simp [law]
  ring

theorem measured (t : ℝ) (a b : Plane) :
    (dist (shear t a) (shear t b))^2=(law (a-b)).eval t := by
  rw [dist_eq_norm,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two,eval_law]
  change ((a 0+t*a 1)-(b 0+t*b 1))^2+(a 1-b 1)^2 =
    (a 0-b 0+t*(a 1-b 1))^2+(a 1-b 1)^2
  ring

private theorem coordinates {u v : Plane} (a : u 0=v 0) (b : u 1=v 1) : u=v := by
  ext i
  fin_cases i
  · exact a
  · exact b

theorem law_identifies {u v : Plane} (equal : law u=law v) : u=v ∨ u= -v := by
  have sample (t : ℝ) :
      (u 0+t*u 1)^2+(u 1)^2=(v 0+t*v 1)^2+(v 1)^2 :=
    (eval_law u t).symm.trans
      ((congrArg (fun p : ℝ[X] => p.eval t) equal).trans (eval_law v t))
  have atZero := sample 0
  have atOne := sample 1
  have atNeg := sample (-1)
  have y : (u 1)^2=(v 1)^2 := by nlinarith only [atZero,atOne,atNeg]
  have xSq : (u 0)^2=(v 0)^2 := by nlinarith only [atZero,y]
  have cross : u 0*u 1=v 0*v 1 := by nlinarith only [atOne,atNeg]
  by_cases zero : v 1=0
  · have uzero : u 1=0 := by rw [zero] at y; nlinarith only [y]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp xSq with same | opposite
    · exact Or.inl (coordinates same (uzero.trans zero.symm))
    · exact Or.inr (coordinates opposite (show u 1= -v 1 by rw [uzero,zero,neg_zero]))
  · rcases sq_eq_sq_iff_eq_or_eq_neg.mp y with same | opposite
    · rw [same] at cross
      exact Or.inl (coordinates (mul_right_cancel₀ zero cross) same)
    · rw [opposite,mul_neg,← neg_mul] at cross
      have eq := mul_right_cancel₀ zero cross
      exact Or.inr (coordinates (show u 0= -v 0 by linarith only [eq]) opposite)

/-- Collision parameters between distinct squared-distance polynomials of
the finite displacement set. -/
noncomputable def bad (V : Finset Plane) : Finset ℝ :=
  let P := V.image law
  P.biUnion fun p => (P.erase p).biUnion fun q => (p-q).roots.toFinset

theorem class_at {V : Finset Plane} {t : ℝ} (good : t ∉ bad V) {u v : Plane}
    (hu : u ∈ V) (hv : v ∈ V) (equal : (law u).eval t=(law v).eval t) :
    u=v ∨ u= -v := by
  classical
  apply law_identifies
  by_contra different
  have nz : law u-law v ≠ 0 := sub_ne_zero.mpr different
  have root : IsRoot (law u-law v) t := by simp [IsRoot,equal]
  apply good
  exact mem_biUnion.mpr ⟨law u,mem_image_of_mem _ hu,mem_biUnion.mpr
    ⟨law v,mem_erase.mpr ⟨Ne.symm different,mem_image_of_mem _ hv⟩,
      Multiset.mem_toFinset.mpr ((mem_roots nz).mpr root)⟩⟩

end Erdos132.ShearPolynomials

#print axioms Erdos132.ShearPolynomials.injective
#print axioms Erdos132.ShearPolynomials.measured
#print axioms Erdos132.ShearPolynomials.law_identifies
#print axioms Erdos132.ShearPolynomials.class_at
