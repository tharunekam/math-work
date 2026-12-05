module
public import PlanarGram
public import Mathlib.Algebra.Field.Subfield.Basic
public section

namespace Erdos132.SubfieldCenters

open Erdos132.PlanarGram

@[expose] noncomputable def orient (a b c : Plane) : ℝ :=
  (b 0-a 0)*(c 1-a 1)-(b 1-a 1)*(c 0-a 0)

/-- Three affinely independent sites over a subfield locate the pin over
that field as soon as its squared distances have field-valued differences. -/
theorem center_mem_of_differences (K : Subfield ℝ) (o a b c : Plane)
    (ha : a 0∈K ∧ a 1∈K) (hb : b 0∈K ∧ b 1∈K) (hc : c 0∈K ∧ c 1∈K)
    (ab : sqDist o a - sqDist o b∈K) (ac : sqDist o a - sqDist o c∈K)
    (noncollinear : orient a b c≠0) : o 0∈K ∧ o 1∈K := by
  let X := b 0-a 0
  let Y := b 1-a 1
  let U := c 0-a 0
  let V := c 1-a 1
  let n (z : Plane) := (z 0)^2+(z 1)^2
  let S := sqDist o a-sqDist o b+n b-n a
  let T := sqDist o a-sqDist o c+n c-n a
  have hx : X∈K := K.sub_mem hb.1 ha.1
  have hy : Y∈K := K.sub_mem hb.2 ha.2
  have hu : U∈K := K.sub_mem hc.1 ha.1
  have hv : V∈K := K.sub_mem hc.2 ha.2
  have ns (z : Plane) (h : z 0∈K ∧ z 1∈K) : n z∈K :=
    K.add_mem (K.pow_mem h.1 2) (K.pow_mem h.2 2)
  have hS : S∈K := K.sub_mem (K.add_mem ab (ns b hb)) (ns a ha)
  have hT : T∈K := K.sub_mem (K.add_mem ac (ns c hc)) (ns a ha)
  have hden : 2*orient a b c∈K :=
    K.mul_mem (natCast_mem K 2) (K.sub_mem (K.mul_mem hx hv) (K.mul_mem hy hu))
  have dne : (2 : ℝ)*orient a b c≠0 := mul_ne_zero (by norm_num) noncollinear
  have s : S=2*(X*o 0+Y*o 1) := by
    simp only [S,n,X,Y,sqDist_coords]
    ring
  have t : T=2*(U*o 0+V*o 1) := by
    simp only [T,n,U,V,sqDist_coords]
    ring
  have xeq : (S*V-T*Y)/(2*orient a b c)=o 0 := by
    apply (div_eq_iff dne).mpr
    rw [s,t]
    change _ = o 0*(2*(X*V-Y*U))
    ring
  have yeq : (T*X-S*U)/(2*orient a b c)=o 1 := by
    apply (div_eq_iff dne).mpr
    rw [s,t]
    change _ = o 1*(2*(X*V-Y*U))
    ring
  constructor
  · rw [←xeq]
    exact K.div_mem (K.sub_mem (K.mul_mem hS hv) (K.mul_mem hT hy)) hden
  · rw [←yeq]
    exact K.div_mem (K.sub_mem (K.mul_mem hT hx) (K.mul_mem hS hu)) hden

end Erdos132.SubfieldCenters

#print axioms Erdos132.SubfieldCenters.center_mem_of_differences
