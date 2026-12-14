import Mathlib

namespace W32UnitStripOrbit

def norm (x y : ℤ) : ℤ := x^2-x*y+y^2

theorem rotation_preserves (x y : ℤ) :
    norm (x-y) x = norm x y := by
  unfold norm
  ring

theorem conjugate_product_norm (a b c d : ℤ) :
    norm (a*(c-d)+b*d) (b*c-a*d) = norm a b * norm c d := by
  unfold norm
  ring

theorem trace_relation (x y : ℤ) :
    2*x-y = (x+y)+(x-2*y) := by ring

theorem trace_squares (x y : ℤ) :
    (2*x-y)^2+(x+y)^2+(x-2*y)^2 = 6*norm x y := by
  unfold norm
  ring

theorem squared_distance_trace (a b c d : ℤ) :
    norm (a-c) (b-d) =
      norm a b+norm c d-(2*(a*(c-d)+b*d)-(b*c-a*d)) := by
  unfold norm
  ring

theorem fingerprint_product (a b c d : ℤ) :
    (2*(a*(c-d)+b*d)-(b*c-a*d))^2+
    ((a*(c-d)+b*d)+(b*c-a*d))^2+
    ((a*(c-d)+b*d)-2*(b*c-a*d))^2 =
      6*norm a b*norm c d := by
  unfold norm
  ring

def A : Finset (ℤ × ℤ) :=
  {(-16,-14),(-2,-16),(14,-2),(16,14),(2,16),(-14,2),
   (-16,-2),(-14,-16),(2,-14),(16,2),(14,16),(-2,14)}

def B : Finset (ℤ × ℤ) :=
  {(-15,-7),(-8,-15),(7,-8),(15,7),(8,15),(-7,8),
   (-15,-8),(-7,-15),(8,-7),(15,8),(7,15),(-8,7)}

def sq (a b : ℤ × ℤ) : ℤ := norm (a.1-b.1) (a.2-b.2)

def labels : Finset ℤ := (A.product B).image (fun z => sq z.1 z.2)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem witness_palette :
    A.card = 12 ∧ B.card = 12 ∧ Disjoint A B ∧
    labels = {31,43,73,91,337,367,427,457,703,721,751,763} := by decide

end W32UnitStripOrbit
