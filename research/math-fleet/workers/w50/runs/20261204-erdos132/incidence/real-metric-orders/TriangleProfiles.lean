import Mathlib

namespace Erdos132.TriangleProfiles

structure Bits where
  i : Int
  j : Int
  k : Int
deriving DecidableEq

def bits : List Bits := do
  let i ← [0,1]
  let j ← [0,1]
  let k ← [0,1]
  pure ⟨i,j,k⟩

def det (r t : Int) := t*(4*r-t)

def linear (r t : Int) (p : Bits) :=
  t*r*((p.i-p.j)+(p.i-p.k)) - det r t*p.i

def quadratic (r t : Int) (p : Bits) :=
  r*((p.i-p.j)^2+(p.i-p.k)^2) - (2*r-t)*(p.i-p.j)*(p.i-p.k)

def familySize (r t : Int) (p : Bits) : Nat :=
  (bits.filter fun q => decide (linear r t q=linear r t p ∧
      quadratic r t q=quadratic r t p)).length

def rootCheck (r t : Int) (p q : Bits) : Bool :=
  let m₀ := linear r t q-linear r t p
  let d₀ := quadratic r t p-quadratic r t q
  let d := |d₀|
  let m := if d₀ < 0 then -m₀ else m₀
  let z := det r t
  let den := z*d^2
  let lo := t*r^2*d^2 + linear r t p*m*d + quadratic r t p*m^2
  let hi := lo+z*m*d
  let count := (bits.filter fun s => decide
    (d*(linear r t s-linear r t p)+m*(quadratic r t s-quadratic r t p)=0)).length
  if 0<d ∧ 0<m ∧ 0<lo ∧ hi<3*den ∧ lo≠den ∧ hi≠den ∧ 4≤count then
    decide (r=1 ∧ t=1 ∧ 3*lo=den ∧ (3*hi=4*den ∨ 3*hi=7*den))
  else true

def shapeCheck (r t : Int) : Bool :=
  bits.all fun p => decide (familySize r t p ≤ 3) && bits.all (rootCheck r t p)

set_option maxRecDepth 10000 in
theorem triangle_palettes :
    shapeCheck 1 1 = true ∧ shapeCheck 1 3 = true ∧ shapeCheck 3 1 = true := by decide

/-- With the two basis vectors having squared length r and their
difference squared length t, the observer coordinates are x and y. -/
theorem gram_observer {r t x y a b : ℝ}
    (ha : a=2*r*x+(2*r-t)*y) (hb : b=(2*r-t)*x+2*r*y) :
    t*(4*r-t)*(r*x^2+(2*r-t)*x*y+r*y^2)=r*(a^2+b^2)-(2*r-t)*a*b := by
  rw [ha,hb]
  ring

theorem profile_polynomial (r t h i j k : ℝ) :
    let a := r+h*(i-j)
    let b := r+h*(i-k)
    r*(a^2+b^2)-(2*r-t)*a*b-t*(4*r-t)*h*i =
      t*r^2 + (t*r*((i-j)+(i-k))-t*(4*r-t)*i)*h +
        (r*((i-j)^2+(i-k)^2)-(2*r-t)*(i-j)*(i-k))*h^2 := by
  dsimp
  ring

theorem intersection_root {K A B U V h : ℝ} (pos : 0<h)
    (same : K+A*h+U*h^2=K+B*h+V*h^2) :
    (U-V)*h=B-A := by
  have hh : h*((U-V)*h-(B-A))=0 := by
    linear_combination same
  exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (ne_of_gt pos))

#print axioms triangle_palettes
#print axioms gram_observer
#print axioms profile_polynomial
#print axioms intersection_root

end Erdos132.TriangleProfiles
