import Init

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

def mantissaTest (y : Nat) : Bool :=
  let f := firstCut y
  let s := secondCut y
  decide (10 ≤ f ∧ f ≤ s ∧ s ≤ 100 ∧
    f*f ≤ 10*y ∧ s*s ≤ 100*y ∧ 100*100 ≤ 1000*y ∧
    headHi y 1 10 < 100000 ∧ headHi y 2 f < 100000 ∧ headHi y 3 s < 100000 ∧
    2 * (weightedHeads y 1 10 f + weightedHeads y 2 f s + weightedHeads y 3 s 100) ≤
      13 * 45^2 * 9^3)


end OMA.A093811Tail

namespace OMA.A093811Tail

private def totalHeadMass (y : Nat) : Nat :=
  let f := firstCut y
  let s := secondCut y
  weightedHeads y 1 10 f + weightedHeads y 2 f s + weightedHeads y 3 s 100

private def maximumAt99 (y : Nat) : Bool :=
  if y = 99 then totalHeadMass y == 4723 * 45^2 else totalHeadMass y < 4723 * 45^2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem maximum_check : ∀ i : Fin 90, maximumAt99 (10+i.val) = true := by
  decide +kernel

/-- Over every admissible mantissa, the upper bound 4723/729 has its unique
attaining mantissa at 99. The total mass is scaled by 45² · 9³. -/
theorem exact_mantissa_maximum (i : Fin 90) :
    totalHeadMass (10+i.val) ≤ 4723 * 45^2 ∧
      (totalHeadMass (10+i.val) = 4723 * 45^2 ↔ 10+i.val = 99) := by
  have checked := maximum_check i
  by_cases h : 10+i.val = 99
  · have eq : totalHeadMass (10+i.val) = 4723 * 45^2 := by
      simpa [maximumAt99, h] using checked
    exact ⟨Nat.le_of_eq eq, ⟨fun _ => h, fun _ => eq⟩⟩
  · have lt : totalHeadMass (10+i.val) < 4723 * 45^2 := by
      simpa [maximumAt99, h] using checked
    exact ⟨Nat.le_of_lt lt, ⟨fun eq => False.elim (Nat.ne_of_lt lt eq), fun eq => False.elim (h eq)⟩⟩

end OMA.A093811Tail
