prelude
import Init.Omega

namespace FourPointLines.BoundedMultiplicity

/-- A failed comb with k transitions for each framed square bounds all the
faces in terms of non-square incidences. -/
theorem cover_by_exposed_sides {k squares exposed sides residual irregular faces : Nat}
    (comb : 4*squares ≤ k*exposed)
    (boundary : exposed ≤ sides + residual)
    (facePartition : faces = 4*squares + residual + irregular)
    (irregularSides : irregular ≤ sides) :
    faces ≤ (k+1)*(sides+residual) := by
  have h := Nat.mul_le_mul_left k boundary
  rw [Nat.add_mul, Nat.one_mul]
  omega

/-- y is the sum of the surplus pair charges for vertices of multiplicity
at least five. The input h counts their incident sectors. -/
theorem defect_controls_sides
    {sides corners residual defect triples h y x : Nat}
    (irregularCorners : corners ≤ 12*defect + 6*triples + h)
    (irregularSides : sides ≤ 3*corners + 6*triples)
    (partialTriangles : residual ≤ 3*corners)
    (highSectors : h ≤ 2*y)
    (surplus : x = defect + 3*triples + y) :
    sides + residual ≤ 72*x := by omega

/-- q counts n(n-1), rich counts every line with at least four points,
and cells is the number of squares in the forbidden patch. -/
theorem rich_line_coefficient {cells q rich x faces : Nat}
    (pairs : q = 14*rich + 2*x + 6)
    (euler : 4*rich ≤ faces)
    (cover : faces ≤ 72*(cells*x)) :
    (126*cells+1)*rich + 54*cells ≤ (9*cells)*q := by
  have h := Nat.le_trans euler cover
  rw [pairs]
  simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc, Nat.one_mul]
  rw [Nat.mul_left_comm cells 14 rich, Nat.mul_left_comm cells 2 x, Nat.mul_comm cells 6]
  omega

/-- Four columns of squares suffice for every overlapping five-row window. -/
theorem rectangle_coefficient {m q rich x faces : Nat}
    (pairs : q = 14*rich + 2*x + 6)
    (euler : 4*rich ≤ faces)
    (cover : faces ≤ 72*((4*m)*x)) :
    (504*m+1)*rich + 216*m ≤ (36*m)*q := by
  have h := rich_line_coefficient pairs euler cover
  simp only [← Nat.mul_assoc] at h
  exact h

#print axioms rectangle_coefficient
#print axioms cover_by_exposed_sides
#print axioms defect_controls_sides
#print axioms rich_line_coefficient
end FourPointLines.BoundedMultiplicity
