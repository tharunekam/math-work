import Init

namespace Erdos132.ThreePrimeBalance

/-- Base-three code of the four coefficients of F₃[X]/(X⁴+X³+X²+X+1). -/
def pack (a b c d : Nat) : Nat := a%3 + 3*(b%3) + 9*(c%3) + 27*(d%3)

def digit (x i : Nat) : Nat := x / (3^i) % 3

/-- Multiplication by 2+X in the exact degree-four coefficient ring. -/
def step (x : Nat) : Nat :=
  let a := digit x 0
  let b := digit x 1
  let c := digit x 2
  let d := digit x 3
  pack (2*a+3-d) (a+2*b+3-d) (b+2*c+3-d) (c+d)

def oneMinus (x : Nat) : Nat :=
  pack (4-digit x 0) (3-digit x 1) (3-digit x 2) (3-digit x 3)

def powers : List Nat := [1,5,13,29,48,14,31,34,40,79,36,71,23,76,30,32,27,53,24,57,73,51,20,70,18,63,4,11,52,22,74,47,3,15,39,77,35,42,56,65,2,7,26,55,69,25,62,59,80,41,72,49,16,44,60,61,54,67,12,33,38,66,10,50,9,45,8,19,68,17,37,64,6,21,78,43,58,75,28,46]

def differences : List Nat := [80,66,18,38,23,42,54,19,74,34,20,63,69,37,55,46,43,68,2,7,10,57,27,4,62,79,72,22,61,33,60,39,41,29,9,53,47,13,3,31,40,32,5,16,51,58,15,36,49,48,70,44,73,35,6,14,78,21,45,76,30,28,24,11,67,71,1,64,17,12,50,65,26,52,8,77,59,75,56,25]

/-- 80 is the exponent sentinel for the zero residue. -/
def code (e : Nat) : Nat := powers.getD e 0

def residueLog (e : Nat) : Nat := differences.getD e 80

def tableCorrect : Bool :=
  powers.length == 80 && differences.length == 80 && code 0 == 1 &&
  code 72 == 6 &&
  (List.range 80).all (fun i =>
    step (code i) == code ((i+1)%80) &&
    oneMinus (code i) == code (residueLog i)) &&
  ((List.range 80).map (fun i => i+1)).all (fun x => powers.contains x)

/-- Signed three-term exception data reduced from ζ₃₀ to the finite-field element −X. -/
def exponents : List (Int × Int) :=
  [(2,-4),(-4,2),(3,-4),(-4,3),(-2,4),(4,-2),(-3,4),(4,-3)]

def logZeta (e : Int) : Nat := ((72*e)%80).toNat

def exceptional : List (Nat × Nat) :=
  exponents.map (fun e => (logZeta e.1,logZeta e.2))

def relative (a b : Nat) : Nat := (a+80-b)%80

def options (b : Nat) : List Nat :=
  (relative 0 b) :: ((exceptional.filter (fun h => h.1 == b)).map Prod.snd)

def purePair (b q : Nat) : Bool :=
  (b+q)%80 == 0 || exceptional.contains (b,q)

/-- One continuation at the pin 1. A difference nonzero in the residue field must be pure. -/
def arm (b c : Nat) : Bool :=
  (options b ++ options c).any fun q =>
    q != 0 && (purePair b q || residueLog q == b) &&
      (purePair c q || residueLog q == c)

/-- Exponents b,c are measured relative to the first ray. -/
def triple (b c : Nat) : Bool :=
  b != 0 && c != 0 && b != c && arm b c &&
  arm (relative 0 b) (relative c b) &&
  arm (relative 0 c) (relative b c)

def allRejected : Bool :=
  (List.range 80).all fun b => (List.range 80).all fun c => !(triple b c)

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem actual_coefficient_tables : tableCorrect = true := by decide +kernel

theorem actual_exceptional_exponents : exceptional = [(64,32),(32,64),(56,32),(32,56),(16,48),(48,16),(24,48),(48,24)] := by decide +kernel

theorem no_three_continuations : allRejected = true := by decide +kernel

/-- Exact Φ₂₄ basis (X⁸=X⁴−1) used for the one surviving angle 15°. -/
def timesRoot : List Int → List Int
  | [a,b,c,d,e,f,g,h] => [-h,a,b,c,d+h,e,f,g]
  | _ => []

def root : Nat → List Int
  | 0 => [1,0,0,0,0,0,0,0]
  | n+1 => timesRoot (root n)

def add (x y : List Int) : List Int := List.zipWith (fun a b => a+b) x y
def sub (x y : List Int) : List Int := List.zipWith (fun a b => a-b) x y

def mul (a b : List Int) : List Int :=
  (List.range 8).foldl (fun total i =>
    add total ((List.range 8).foldl (fun acc j =>
      add acc ((root ((i+j)%24)).map (fun k => a.getD i 0 * b.getD j 0 * k))) [0,0,0,0,0,0,0,0])) [0,0,0,0,0,0,0,0]

def order24Norm : List Int :=
  [1,5,7,11,13,17,19,23].foldl (fun a j =>
    mul a (sub (sub (root j) (root ((2*j)%24))) (root 0))) (root 0)

theorem exact_order24_norm : order24Norm = [4,0,0,0,0,0,0,0] := by decide +kernel

#print axioms actual_coefficient_tables
#print axioms actual_exceptional_exponents
#print axioms no_three_continuations
#print axioms exact_order24_norm
end Erdos132.ThreePrimeBalance
