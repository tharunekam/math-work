import Init

namespace Erdos132.FoldedClassTable

def minOff (ell delta L u : Nat) : Nat :=
  max 1 ((2*(ell-(1+delta))-2*L*u+(L-1))/L)

def compatible (j ell L C delta Z u : Nat) : Bool :=
  let f := minOff ell delta L u
  let a := 2*j*Z-j^2*u
  let e := Z*(2*j+C*(f-1))-j^2*f
  let gap := j^2-C*Z
  decide (0<u ∧ j^2*u≤2*j*Z ∧ j^2*f≤Z*(2*j+C*(f-1)) ∧ u*f*gap^2≤a*e)

def rows (j ell L C delta Z : Nat) : List Nat :=
  (List.range (2*Z/j+1)).filter (compatible j ell L C delta Z)

theorem table0 : rows 23 11 4 8 0 28 = [] := by
  decide +kernel

#print axioms table0

theorem table1 : rows 23 22 4 8 0 44 = [] := by
  decide +kernel

#print axioms table1

theorem table2 : rows 101 50 4 8 0 580 = [] := by
  decide +kernel

#print axioms table2

theorem table3 : rows 101 50 22 44 2 118 = [] := by
  decide +kernel

#print axioms table3

theorem table4 : rows 101 100 4 8 0 830 = [] := by
  decide +kernel

#print axioms table4

theorem table5 : rows 101 100 22 44 2 158 = [] := by
  decide +kernel

#print axioms table5

theorem table6 : rows 1009 504 4 8 0 57684 = [] := by
  decide +kernel

#print axioms table6

theorem table7 : rows 1009 504 22 44 2 10567 = [] := by
  decide +kernel

#print axioms table7

theorem table8 : rows 1009 1008 4 8 0 82324 = [] := by
  decide +kernel

#print axioms table8

theorem table9 : rows 1009 1008 22 44 2 15064 = [] := by
  decide +kernel

#print axioms table9

end Erdos132.FoldedClassTable
