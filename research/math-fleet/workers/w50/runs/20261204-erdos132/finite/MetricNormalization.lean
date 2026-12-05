import PlanarGram
import RareSimilarity

namespace Erdos132.MetricNormalization

open Erdos132.PlanarGram (Plane sqDist sqDist_pos)
open OMA.S_erdos_132 (rareDistances)

noncomputable def dilate (k : ℝ) (nz : k≠0) : Plane ↪ Plane where
  toFun x := k • x
  inj' := by
    intro x y eq
    have same := congrArg (fun z : Plane => k⁻¹ • z) eq
    change k⁻¹ • (k • x)=k⁻¹ • (k • y) at same
    simpa only [smul_smul,inv_mul_cancel₀ nz,one_smul] using same

theorem dilation_distance (k : ℝ) (pos : 0<k) (x y : Plane) :
    dist (dilate k pos.ne' x) (dilate k pos.ne' y)=k*dist x y := by
  change dist (k • x) (k • y)=k*dist x y
  rw [dist_smul₀,Real.norm_eq_abs,abs_of_pos pos]

/-- The common scale used by all of the orbit tables is fixed by making the
first edge have squared distance one. -/
noncomputable def normalize (a b : Plane) (distinct : a≠b) : Plane ↪ Plane :=
  dilate (dist a b)⁻¹ (inv_ne_zero (dist_pos.mpr distinct).ne')

theorem squared_ratio (a b x y : Plane) (distinct : a≠b) :
    sqDist (normalize a b distinct x) (normalize a b distinct y)=sqDist x y / sqDist a b := by
  have pos : 0<(dist a b)⁻¹ := inv_pos.mpr (dist_pos.mpr distinct)
  change dist (dilate (dist a b)⁻¹ pos.ne' x) (dilate (dist a b)⁻¹ pos.ne' y)^2 =
    dist x y^2 / dist a b^2
  rw [dilation_distance _ pos,mul_pow,inv_pow,div_eq_mul_inv,mul_comm]

theorem first_unit (a b : Plane) (distinct : a≠b) :
    sqDist (normalize a b distinct a) (normalize a b distinct b)=1 := by
  rw [squared_ratio,div_self (sqDist_pos distinct).ne']

theorem preserves_rare (A : Finset Plane) (a b : Plane) (distinct : a≠b) :
    (rareDistances (A.map (normalize a b distinct))).card=(rareDistances A).card := by
  have pos : 0<(dist a b)⁻¹ := inv_pos.mpr (dist_pos.mpr distinct)
  apply Erdos132.RareSimilarity.rare_card A _ (dist a b)⁻¹ pos
  exact fun x _ y _ => dilation_distance _ pos x y

/-- A projective orbit's proportional metric becomes its exact field metric
on the normalized physical configuration. -/
theorem exact_matrix {I K : Type*} [Field K] (f : K →+* ℝ) (P : I → Plane) (D : I → I → K)
    (a b : Plane) (distinct : a≠b)
    (matrix : ∀ i j, sqDist (P i) (P j)=sqDist a b * f (D i j)) (i j : I) :
    sqDist (normalize a b distinct (P i)) (normalize a b distinct (P j))=f (D i j) := by
  rw [squared_ratio]
  apply (div_eq_iff (sqDist_pos distinct).ne').mpr
  rw [matrix,mul_comm]

end Erdos132.MetricNormalization

#print axioms Erdos132.MetricNormalization.dilation_distance
#print axioms Erdos132.MetricNormalization.squared_ratio
#print axioms Erdos132.MetricNormalization.first_unit
#print axioms Erdos132.MetricNormalization.preserves_rare
#print axioms Erdos132.MetricNormalization.exact_matrix
