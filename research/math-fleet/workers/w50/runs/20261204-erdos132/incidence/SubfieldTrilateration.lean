module

public import PlanarGram
public import Mathlib.Algebra.Field.Subfield.Basic
public import Mathlib.Tactic.LinearCombination

public section
namespace Erdos132.SubfieldTrilateration
open Erdos132.PlanarGram

/-- Inner product of the two displacements from a common anchor. -/
@[expose] noncomputable def polar (a b c : Plane) : ℝ :=
  (sqDist a b + sqDist a c - sqDist b c) / 2

/-- Gram determinant of the displacement vectors from a to b and c. -/
@[expose] noncomputable def det (a b c : Plane) : ℝ :=
  sqDist a b * sqDist a c - polar a b c ^ 2

private theorem polar_coords (a b c : Plane) :
    polar a b c = (b 0 - a 0)*(c 0 - a 0) + (b 1 - a 1)*(c 1 - a 1) := by
  unfold polar
  simp only [sqDist_coords]
  ring

/-- The Cramer-rule identity for an arbitrary pair of vectors, allowing
the three anchors to be degenerate. -/
theorem det_polar (a b c p z : Plane) :
    det a b c * polar a p z =
      sqDist a c * polar a b p * polar a b z -
      polar a b c * (polar a b p * polar a c z + polar a c p * polar a b z) +
      sqDist a b * polar a c p * polar a c z := by
  simp only [det,polar_coords,sqDist_coords]
  ring

private theorem polar_mem (K : Subfield ℝ) {a b c : Plane}
    (u : sqDist a b ∈ K) (v : sqDist a c ∈ K) (w : sqDist b c ∈ K) :
    polar a b c ∈ K :=
  K.div_mem (K.sub_mem (K.add_mem u v) w) (natCast_mem K 2)

/-- If the three anchor distances are independent (nonzero Gram determinant),
all nine squared distances incident to the anchors determine the last squared
distance over their field, with no algebraic extension. -/
theorem square_mem (K : Subfield ℝ) (a b c p z : Plane) (hdet : det a b c ≠ 0)
    (hab : sqDist a b ∈ K) (hac : sqDist a c ∈ K) (hbc : sqDist b c ∈ K)
    (hap : sqDist a p ∈ K) (hbp : sqDist b p ∈ K) (hcp : sqDist c p ∈ K)
    (haz : sqDist a z ∈ K) (hbz : sqDist b z ∈ K) (hcz : sqDist c z ∈ K) :
    sqDist p z ∈ K := by
  have bc := polar_mem K hab hac hbc
  have bp := polar_mem K hab hap hbp
  have cp := polar_mem K hac hap hcp
  have bz := polar_mem K hab haz hbz
  have cz := polar_mem K hac haz hcz
  have dK : det a b c ∈ K := K.sub_mem (K.mul_mem hab hac) (K.pow_mem bc 2)
  have h := det_polar a b c p z
  rw [mul_comm (det a b c)] at h
  have pz : polar a p z ∈ K := by
    rw [(eq_div_iff hdet).mpr h]
    exact K.div_mem (K.add_mem (K.sub_mem (K.mul_mem (K.mul_mem hac bp) bz)
      (K.mul_mem bc (K.add_mem (K.mul_mem bp cz) (K.mul_mem cp bz))))
      (K.mul_mem (K.mul_mem hab cp) cz)) dK
  have identity : sqDist p z = sqDist a p + sqDist a z - 2*polar a p z := by
    unfold polar
    ring
  rw [identity]
  exact K.sub_mem (K.add_mem hap haz) (K.mul_mem (natCast_mem K 2) pz)

end Erdos132.SubfieldTrilateration

#print axioms Erdos132.SubfieldTrilateration.det_polar
#print axioms Erdos132.SubfieldTrilateration.square_mem
