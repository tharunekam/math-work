import Init

/-! The quartic coefficient matrix and two transverse minors of a planar
symmetric cubic, evaluated by the Leibniz expansion over the integers. -/

namespace PlanarQuarticTangency

abbrev Vector := List Int
abbrev Matrix := List Vector

/-- Row (r,k) is the coefficient of h₀^(4-k) h₁^k in output r.
Column (a,s) differentiates in the a direction and selects the symmetric
cubic entry with s occurrences of the index one. -/
def coefficient (c : Vector) (r k a s : Nat) : Int := Id.run do
  let mut v : Int := 0
  for i in [0,1] do
    for j in [0,1] do
      for u in [0,1] do
        for t in [0,1] do
          if i+j+u+t == k then
            for m in [0,1] do
              if a == j && s == u+t+m then v := v + 2*c[r+i+m]!
              if a == m && s == u+t+r then v := v + 5*c[m+i+j]!
              if a == i && s == j+m+r then v := v - 4*c[m+u+t]!
  return v

def symbol (c : Vector) : Matrix :=
  (List.range 10).map fun row =>
    (List.range 8).map fun col => coefficient c (row/5) (row%5) (col/4) (col%4)

private def dot (a b : Vector) : Int := (List.zipWith (· * ·) a b).sum

/-- Laplace expansion along the first row; zero entries have no contribution. -/
def determinant : Nat → Matrix → Int
  | 0, _ => 1
  | _+1, [] => 0
  | n+1, row :: tail =>
      (row.zipIdx.map fun (a,j) =>
        if a == 0 then 0 else
          let term := a * determinant n (tail.map (·.eraseIdx j))
          if j % 2 == 0 then term else -term).sum

private def minor (m : Matrix) (omit1 omit2 : Nat) : Matrix :=
  m.zipIdx.filterMap fun (row,i) => if i == omit1 || i == omit2 then none else some row

/-- Differentiate a determinant by linearity in each of its eight rows. -/
def transverse (atValue along : Vector) (omit1 omit2 : Nat) : Int :=
  let m := minor (symbol atValue) omit1 omit2
  let v := minor (symbol along) omit1 omit2
  ((List.range 8).map fun i => determinant 8 (m.set i v[i]!)).sum

private def atQ : Vector := [1,0,0,0]
private def atR : Vector := [0,0,1,0]
private def nullQ : Vector := [0,0,0,0,0,0,0,1]
private def nullR : Vector := [-2,0,-4,0,0,-1,0,8]

set_option maxRecDepth 48000
set_option maxHeartbeats 0

theorem first_null_direction : ((symbol atQ).map (dot nullQ)) = List.replicate 10 0 := by
  decide +kernel

theorem second_null_direction : ((symbol atR).map (dot nullR)) = List.replicate 10 0 := by
  decide +kernel

theorem first_minor_derivative : transverse atQ (nullQ.drop 4) 4 8 = 5040 := by
  decide +kernel

theorem second_minor_derivative : transverse atR (nullR.take 4) 5 6 = 16320 := by
  decide +kernel

end PlanarQuarticTangency
