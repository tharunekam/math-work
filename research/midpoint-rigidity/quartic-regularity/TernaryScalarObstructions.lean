import Init

/-! Integer coefficient certificates at the cubic −x³+3xy². The input cubic
and each spatial slice of a jet are sparse tables on unordered tensor triples.
Every integer identity below transfers to real components by multilinearity.
The classification of the first derivative as λj+μn is a separate rank result. -/

namespace TernaryScalarObstructions

abbrev Cubic := List (Nat × Nat × Nat × Int)
abbrev Jet := List (Nat × Nat × Nat × Nat × Int)

def harmonic : Cubic := [(0,0,0,-1), (0,1,1,1)]
def j : Jet := [(0,0,1,2,-3), (1,0,0,2,-3), (1,1,1,2,3),
                (2,0,0,1,-1), (2,1,1,1,1)]
def n : Jet := [(2,2,2,2,1)]

private def orders (a b c : Nat) : List (Nat × Nat × Nat) :=
  [(a,b,c), (a,c,b), (b,a,c), (b,c,a), (c,a,b), (c,b,a)].eraseDups

def slice (v : Jet) (d : Nat) : Cubic :=
  v.filterMap fun (a,b,c,r,w) => if a == d then some (b,c,r,w) else none

/-- Within each homogeneous quartic, 5 times the exponent of x plus the
exponent of y distinguishes the fifteen monomials. The z exponent is implicit. -/
private def digit (a : Nat) : Nat := if a == 0 then 5 else if a == 1 then 1 else 0

private def row (r a b c d : Nat) : Nat :=
  25*r + digit a + digit b + digit c + digit d

private def addCoeff (p : Array Int) (r a b c d : Nat) (w : Int) : Array Int :=
  let k := row r a b c d
  p.set! k (p[k]! + w)

/-- Coefficients of 2C(h,V_h(h,h)) + 5V_{C(h,h)}(h,h) − 4V_h(h,C(h,h)). -/
def symbol (u : Cubic) (v : Jet) : Array Int := Id.run do
  let mut p := Array.replicate 75 (0 : Int)
  for (a,b₀,c₀,r₀,k) in v do
    for (b,c,r) in orders b₀ c₀ r₀ do
      for (s₀,i₀,l₀,w) in u do
        for (s,i,l) in orders s₀ i₀ l₀ do
          if s == r then p := addCoeff p i a b c l (2*k*w)
          if s == a then p := addCoeff p r i l b c (5*k*w)
          if s == c then p := addCoeff p r a b i l (-4*k*w)
  return p

/-- Preimages under P_C of P_{j_i}(v) for v=j or n in each direction i. -/
def preimages : List (Nat × Jet × Jet) :=
  [(0, j, [(0,0,1,1,18), (0,0,2,2,-18), (1,0,0,1,12), (1,1,1,1,-30),
           (1,1,2,2,18), (2,0,0,2,-12), (2,1,1,2,12)]),
   (0, n, [(1,2,2,2,-3), (2,1,2,2,-3)]),
   (1, j, [(0,0,0,1,-21), (0,1,1,1,3), (0,1,2,2,18), (1,0,0,0,-27),
           (1,0,1,1,9), (1,0,2,2,18), (2,0,1,2,12)]),
   (1, n, [(0,2,2,2,3), (2,0,2,2,3)]),
   (2, j, [(0,0,0,2,-3), (0,1,1,2,3), (1,0,1,2,3), (2,0,0,0,-1), (2,0,1,1,1)]),
   (2, n, [])]

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

private def labels := [0,1,2]
def basis : Jet :=
  labels.flatMap fun a => labels.flatMap fun b => labels.flatMap fun c =>
    labels.filterMap fun r => if b ≤ c ∧ c ≤ r then some (a,b,c,r,1) else none

private def zzzz (p : Array Int) : Int := p[row 2 2 2 2 2]!
private def first (p : Array Int) : Int := p[row 1 0 0 0 0]!
private def second36 (p : Array Int) : Int :=
  4*p[row 0 0 0 0 0]! - 10*p[row 0 0 0 1 1]! + 11*p[row 1 0 0 0 1]!

private def nullVector (v : Jet) : Bool := (symbol harmonic v).all (· == 0)
private theorem nullJ : nullVector j = true := by decide +kernel
private theorem nullN : nullVector n = true := by decide +kernel

theorem kernel_vectors : nullVector j = true ∧ nullVector n = true := ⟨nullJ, nullN⟩

private def preimageOK (k : Nat) : Bool :=
  let (i,v,u) := preimages[k]!
  symbol (slice j i) v == symbol harmonic u

private theorem pre0 : preimageOK 0 = true := by decide +kernel
private theorem pre1 : preimageOK 1 = true := by decide +kernel
private theorem pre2 : preimageOK 2 = true := by decide +kernel
private theorem pre3 : preimageOK 3 = true := by decide +kernel
private theorem pre4 : preimageOK 4 = true := by decide +kernel
private theorem pre5 : preimageOK 5 = true := by decide +kernel

/-- The six entire quartic preimage equations in the listed order. -/
theorem preimage_equations :
    preimageOK 0 = true ∧
    preimageOK 1 = true ∧
    preimageOK 2 = true ∧
    preimageOK 3 = true ∧
    preimageOK 4 = true ∧
    preimageOK 5 = true :=
  ⟨pre0, pre1, pre2, pre3, pre4, pre5⟩

private def checkRows (start : Nat) : Bool :=
  ((basis.drop start).take 3).all fun e =>
    let (a,b,c,r,_) := e
    let p := symbol harmonic [e]
    zzzz p == 0 &&
    first p == (if (a,b,c,r) == (0,0,0,1) then 1 else 0) &&
    second36 p == (if (a,b,c,r) == (1,0,0,1) then 36 else 0)

private theorem rows0 : checkRows 0 = true := by decide +kernel
private theorem rows3 : checkRows 3 = true := by decide +kernel
private theorem rows6 : checkRows 6 = true := by decide +kernel
private theorem rows9 : checkRows 9 = true := by decide +kernel
private theorem rows12 : checkRows 12 = true := by decide +kernel
private theorem rows15 : checkRows 15 = true := by decide +kernel
private theorem rows18 : checkRows 18 = true := by decide +kernel
private theorem rows21 : checkRows 21 = true := by decide +kernel
private theorem rows24 : checkRows 24 = true := by decide +kernel
private theorem rows27 : checkRows 27 = true := by decide +kernel

/-- Three extractors on disjoint triples of basis columns: zero, H_(0,001), and 36 H_(1,001). -/
theorem row_extractors :
    checkRows 0 = true ∧
    checkRows 3 = true ∧
    checkRows 6 = true ∧
    checkRows 9 = true ∧
    checkRows 12 = true ∧
    checkRows 15 = true ∧
    checkRows 18 = true ∧
    checkRows 21 = true ∧
    checkRows 24 = true ∧
    checkRows 27 = true :=
  ⟨rows0, rows3, rows6, rows9, rows12, rows15, rows18, rows21, rows24, rows27⟩

/-- For V=λj+μn the zzzz row of P_{V₂}(V) is 3μ². -/
theorem null_obstruction :
    ([j,n].flatMap fun v => [j,n].map fun w => zzzz (symbol (slice v 2) w)) =
      [0,0,0,3] := by decide +kernel

private theorem mixed0 : second36 (symbol (slice j 0) j) = (36*12 : Int) := by decide +kernel
private theorem mixed1 : first (symbol (slice j 1) j) = (-21 : Int) := by decide +kernel

/-- Once μ vanishes, P_C H_i = −λ² P_{j_i}(j). These two row values force
H_(0,1,001)=−12λ² and H_(1,0,001)=21λ². Their difference is −33λ². -/
theorem mixed_obstruction :
    second36 (symbol (slice j 0) j) = (36*12 : Int) ∧
    first (symbol (slice j 1) j) = (-21 : Int) := ⟨mixed0,mixed1⟩

end TernaryScalarObstructions
