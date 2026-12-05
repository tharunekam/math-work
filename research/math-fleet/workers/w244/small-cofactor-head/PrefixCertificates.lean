import Init

/- The decimal mass and rounded interval functions below are copied from the
accepted W155 source at a9a9bfeeb4fb34bb5e1acb7414afe3f4f3d742af.
The two fixed-width small-head certificates are new W244 calculations. -/
namespace OMA.A093811Tail

/-- The product of the decimal digits of a number occupying at most `fuel` places. -/
def digitP : Nat → Nat → Nat
  | 0, _ => 1
  | fuel+1, n => if n = 0 then 1 else n % 10 * digitP fuel (n/10)

/-- Sum of the single digits strictly below the bound. -/
def digitSum : Nat → Nat
  | 0 => 0
  | r+1 => digitSum r + r

/-- Cumulative digit-product mass below `n`, including the empty digit product at zero. -/
def prefixMass : Nat → Nat → Nat
  | 0, _ => 0
  | k+1, n => if n = 0 then 0 else
      1 + 45 * prefixMass k (n/10) + digitSum (n%10) * digitP k (n/10)

/-- Prefix masses give the exact mass on an interval without enumerating its heads. -/
def headRows (start length : Nat) : Nat :=
  prefixMass 6 (start+length) - prefixMass 6 start

def scale (c : Nat) := 10 ^ (c+1)
def headLo (y c upper : Nat) := y * scale c / upper
def headHi (y c lower : Nat) := ((y+1) * scale c + lower-1)/lower

def weightedHeads (y c lower upper : Nat) : Nat :=
  if lower < upper then
    9^(3-c) * headRows (headLo y c upper) (headHi y c lower + 1 - headLo y c upper)
  else 0

def firstCut (y : Nat) := Nat.sqrt (10*y)
def secondCut (y : Nat) := Nat.sqrt (100*y)

def exactNumerator (y : Nat) : Nat :=
  weightedHeads y 1 10 (firstCut y) + weightedHeads y 2 (firstCut y) (secondCut y) +
    weightedHeads y 3 (secondCut y) 100

def prefixHeadSum (p z : Nat) : Nat → Nat
  | 0 => 0
  | q+1 => prefixHeadSum p z q + digitP p (z/(q+1))

def belowH4 (p z y : Nat) : Prop :=
  3000 * (prefixHeadSum p z 99 * (45^2*9^3)*9^8 + exactNumerator y*29405275*9^p) ≤
    3757*9^p*(45^2*9^3)*9^8

instance (p z y : Nat) : Decidable (belowH4 p z y) := inferInstanceAs (Decidable (_ ≤ _))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem three_digit_prefix_table : ∀ i : Fin 60,
    belowH4 3 (100+i.val) ((100+i.val)/10) := by decide +kernel

/-- All four-digit prefixes 1000..1899 and 2000..2199. -/
def fourDigitPrefix (i : Fin 1100) : Nat :=
  if i.val < 900 then 1000 + i.val else 1100 + i.val

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem four_digit_prefix_table : ∀ i : Fin 1100,
    belowH4 4 (fourDigitPrefix i) (fourDigitPrefix i/100) := by decide +kernel

#print axioms three_digit_prefix_table
#print axioms four_digit_prefix_table

end OMA.A093811Tail
