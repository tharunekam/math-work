import Init

namespace NativeQuadrangleGram

/-- One matrix entry of the quadrangle/diagonal Gram identity before reduction modulo three. -/
theorem diagonal_entry (a b c x y z : Int) :
    a*x + b*y + c*z + (a+b+c)*(x+y+z) =
    (a+b)*(x+y) + (a+c)*(x+z) + (b+c)*(y+z) := by
  simp only [Int.add_mul, Int.mul_add]
  omega

/-- Three binary projective-quadrangle colors in canonical ternary coordinates. -/
def shortPositions : List Nat := [1, 3, 9, 13]
def totalPositions : List Nat := [4, 10, 12]
def otherPositions : List Nat := [5, 11, 14, 15, 16, 17]

def coordinate (v : Nat) (i : Fin 3) : Nat := v / 3 ^ i.val % 3

def gramEntry (points : List Nat) (i j : Fin 3) : Nat :=
  (points.map fun v => coordinate v i * coordinate v j).sum % 3

/-- All three local Gram matrices agree over the ternary field. -/
theorem normalized_gram :
    ∀ i j : Fin 3, gramEntry shortPositions i j = gramEntry totalPositions i j ∧
                   gramEntry totalPositions i j = gramEntry otherPositions i j := by decide

/-- Contained and tangent host sections are exactly the sources of excess
ordinary nonshort points over total directions in a projective hyperplane. -/
theorem other_minus_total (whole secant tangent external total other : Nat)
    (ht : total = 3*whole + secant + 2*external)
    (ha : other = 6*whole + secant + 3*tangent + 2*external) :
    other = total + 3*(whole+tangent) := by omega

/-- The weighted short section formula and the four local cut counts give
an exact unweighted relation between short and total directions. -/
theorem total_minus_short (whole secant tangent external short total : Nat)
    (hcount : whole + secant + tangent + external = 109)
    (hshort : short + 72 + 9*whole = 4*whole + 2*secant + tangent)
    (htotal : total = 3*whole + secant + 2*external) :
    total + 37 = short + 9*whole + 3*external := by omega

end NativeQuadrangleGram

#print axioms NativeQuadrangleGram.diagonal_entry
#print axioms NativeQuadrangleGram.normalized_gram
#print axioms NativeQuadrangleGram.other_minus_total
#print axioms NativeQuadrangleGram.total_minus_short
