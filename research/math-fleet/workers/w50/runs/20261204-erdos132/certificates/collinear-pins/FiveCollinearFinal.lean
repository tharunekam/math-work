import Init

namespace Erdos132.FiveCollinearFinal

set_option maxRecDepth 200000
set_option maxHeartbeats 0

/-- Coefficients of a + b √5 after scaling the unit segment to length six. -/
abbrev Coeff := Int × Int

def plus (a b : Coeff) : Coeff := (a.1+b.1,a.2+b.2)
def minus (a b : Coeff) : Coeff := (a.1-b.1,a.2-b.2)
def scale (k : Int) (a : Coeff) : Coeff := (k*a.1,k*a.2)
def square (a : Coeff) : Coeff := (a.1^2+5*a.2^2,2*a.1*a.2)

def tValues : List Coeff := [(0,0), (-3,3), (-3,-3), (12,0), (-12,0), (6,0), (-6,0), (-18,0), (18,0), (3,0), (-3,0), (3,3), (3,-3), (-2,0), (2,0)]
def uValues : List Coeff := [(6,0), (0,0), (3,3), (3,-3), (-12,0), (12,0), (-6,0), (18,0), (3,0), (9,0), (-3,0)]

def excluded (t u : Coeff) : Bool := Id.run do
  let unit : Coeff := (6,0)
  let zero : Coeff := (0,0)
  let pins := [zero,unit,t,plus unit t,u]
  let lengths := [unit,t,plus unit t,minus t unit,u,minus u unit,minus u t,minus (minus u t) unit]
  let squares := lengths.map square
  if squares.contains zero || squares.eraseDups.length != 8 then return true
  let scaled := squares.map (scale 144)
  return squares.all fun r => squares.all fun s =>
    let x := plus (36,0) (minus r s)
    let h := minus (scale 144 r) (square x)
    h == zero || pins.any fun p => !(scaled.contains (plus (square (minus x (scale 12 p))) h))

def row (i : Nat) : Bool := uValues.all (excluded tValues[i]!)

theorem row_0 : row 0 = true := by decide +kernel
theorem row_1 : row 1 = true := by decide +kernel
theorem row_2 : row 2 = true := by decide +kernel
theorem row_3 : row 3 = true := by decide +kernel
theorem row_4 : row 4 = true := by decide +kernel
theorem row_5 : row 5 = true := by decide +kernel
theorem row_6 : row 6 = true := by decide +kernel
theorem row_7 : row 7 = true := by decide +kernel
theorem row_8 : row 8 = true := by decide +kernel
theorem row_9 : row 9 = true := by decide +kernel
theorem row_10 : row 10 = true := by decide +kernel
theorem row_11 : row 11 = true := by decide +kernel
theorem row_12 : row 12 = true := by decide +kernel
theorem row_13 : row 13 = true := by decide +kernel
theorem row_14 : row 14 = true := by decide +kernel
theorem coordinate_counts : tValues.length = 15 ∧ uValues.length = 11 := by decide +kernel

#print axioms row_0
#print axioms row_1
#print axioms row_2
#print axioms row_3
#print axioms row_4
#print axioms row_5
#print axioms row_6
#print axioms row_7
#print axioms row_8
#print axioms row_9
#print axioms row_10
#print axioms row_11
#print axioms row_12
#print axioms row_13
#print axioms row_14
#print axioms coordinate_counts
end Erdos132.FiveCollinearFinal
