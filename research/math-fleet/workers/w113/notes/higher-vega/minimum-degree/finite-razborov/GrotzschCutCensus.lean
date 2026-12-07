import Lean

/-! Reduced kernel certificate for the two exact endpoint minima of the eleven-site
Grötzsch equality graph. All tests use ordinary kernel reduction of natural numbers. -/

namespace W113.JinCutCensus

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def coreWeight : Nat → Nat
  | 0 => 3
  | 1 => 3
  | 2 => 3
  | 3 => 3
  | 4 => 3
  | 5 => 2
  | 6 => 2
  | 7 => 2
  | 8 => 2
  | 9 => 2
  | 10 => 4
  | _ => 0

def coreRow : Nat → Nat
  | 0 => 594
  | 1 => 165
  | 2 => 330
  | 3 => 660
  | 4 => 297
  | 5 => 1042
  | 6 => 1029
  | 7 => 1034
  | 8 => 1044
  | 9 => 1033
  | 10 => 992
  | _ => 0

def allBefore (n : Nat) (p : Nat → Bool) : Bool :=
  n.rec true (fun k prior => prior && p k)

def sumBefore (n : Nat) (f : Nat → Nat) : Nat :=
  n.rec 0 (fun k prior => prior + f k)

def units (m i : Nat) : Nat := if m.testBit i then coreWeight i else 0

def fullMass (m : Nat) : Nat := sumBefore 11 (units m)

def fullEdgeCost (m : Nat) : Nat :=
  units m 0 * units m 1 +
  units m 0 * units m 4 +
  units m 0 * units m 6 +
  units m 0 * units m 9 +
  units m 1 * units m 2 +
  units m 1 * units m 5 +
  units m 1 * units m 7 +
  units m 2 * units m 3 +
  units m 2 * units m 6 +
  units m 2 * units m 8 +
  units m 3 * units m 4 +
  units m 3 * units m 7 +
  units m 3 * units m 9 +
  units m 4 * units m 5 +
  units m 4 * units m 8 +
  units m 5 * units m 10 +
  units m 6 * units m 10 +
  units m 7 * units m 10 +
  units m 8 * units m 10 +
  units m 9 * units m 10

def slope (m pivot : Nat) : Nat := fullMass (m &&& coreRow pivot)

def pivotBound (mass cost m p doubledTarget floorCost : Nat) : Bool :=
  if m.testBit p || decide (doubledTarget < 2 * mass) ||
      decide (2 * (mass + coreWeight p) < doubledTarget) then true
  else decide (floorCost ≤ 4 * cost + 2 * (doubledTarget - 2 * mass) * slope m p)

def testPair (m p : Nat) : Bool :=
  let a := fullMass m
  let c := fullEdgeCost m
  pivotBound a c m p 28 48 && pivotBound a c m p 29 60

def checkBlock (k : Nat) : Bool :=
  allBefore 64 fun rem => allBefore 11 fun p => testPair (64*k + rem) p

private theorem checked0 : checkBlock 0 = true := by decide
private theorem checked1 : checkBlock 1 = true := by decide
private theorem checked2 : checkBlock 2 = true := by decide
private theorem checked3 : checkBlock 3 = true := by decide
private theorem checked4 : checkBlock 4 = true := by decide
private theorem checked5 : checkBlock 5 = true := by decide
private theorem checked6 : checkBlock 6 = true := by decide
private theorem checked7 : checkBlock 7 = true := by decide
private theorem checked8 : checkBlock 8 = true := by decide
private theorem checked9 : checkBlock 9 = true := by decide
private theorem checked10 : checkBlock 10 = true := by decide
private theorem checked11 : checkBlock 11 = true := by decide
private theorem checked12 : checkBlock 12 = true := by decide
private theorem checked13 : checkBlock 13 = true := by decide
private theorem checked14 : checkBlock 14 = true := by decide
private theorem checked15 : checkBlock 15 = true := by decide
private theorem checked16 : checkBlock 16 = true := by decide
private theorem checked17 : checkBlock 17 = true := by decide
private theorem checked18 : checkBlock 18 = true := by decide
private theorem checked19 : checkBlock 19 = true := by decide
private theorem checked20 : checkBlock 20 = true := by decide
private theorem checked21 : checkBlock 21 = true := by decide
private theorem checked22 : checkBlock 22 = true := by decide
private theorem checked23 : checkBlock 23 = true := by decide
private theorem checked24 : checkBlock 24 = true := by decide
private theorem checked25 : checkBlock 25 = true := by decide
private theorem checked26 : checkBlock 26 = true := by decide
private theorem checked27 : checkBlock 27 = true := by decide
private theorem checked28 : checkBlock 28 = true := by decide
private theorem checked29 : checkBlock 29 = true := by decide
private theorem checked30 : checkBlock 30 = true := by decide
private theorem checked31 : checkBlock 31 = true := by decide

private theorem checkedBlock (k : Nat) (hk : k < 32) : checkBlock k = true := by
  match k with
  | 0 => exact checked0
  | 1 => exact checked1
  | 2 => exact checked2
  | 3 => exact checked3
  | 4 => exact checked4
  | 5 => exact checked5
  | 6 => exact checked6
  | 7 => exact checked7
  | 8 => exact checked8
  | 9 => exact checked9
  | 10 => exact checked10
  | 11 => exact checked11
  | 12 => exact checked12
  | 13 => exact checked13
  | 14 => exact checked14
  | 15 => exact checked15
  | 16 => exact checked16
  | 17 => exact checked17
  | 18 => exact checked18
  | 19 => exact checked19
  | 20 => exact checked20
  | 21 => exact checked21
  | 22 => exact checked22
  | 23 => exact checked23
  | 24 => exact checked24
  | 25 => exact checked25
  | 26 => exact checked26
  | 27 => exact checked27
  | 28 => exact checked28
  | 29 => exact checked29
  | 30 => exact checked30
  | 31 => exact checked31
  | k + 32 => omega

theorem of_allBefore {p : Nat → Bool} {n i : Nat} (h : allBefore n p = true)
    (hi : i < n) : p i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    change (allBefore n p && p n) = true at h
    have hboth : allBefore n p = true ∧ p n = true := by
      cases ha : allBefore n p <;> cases hb : p n <;> simp [ha, hb] at h ⊢
    by_cases eq : i = n
    · simpa only [eq] using hboth.2
    · exact ih hboth.1 (by omega)

theorem every_physical_pivot (m p : Nat) (hm : m < 2048) (hp : p < 11) :
    testPair m p = true := by
  have h := checkedBlock (m / 64) (by omega)
  have h1 := of_allBefore (i := m % 64) h (Nat.mod_lt m (by decide))
  have h2 := of_allBefore (i := p) h1 hp
  have hm' : 64 * (m / 64) + m % 64 = m := by omega
  simpa only [hm'] using h2

theorem witness_data :
    fullMass 489 = 14 ∧ fullEdgeCost 489 = 12 ∧
      slope 489 9 = 6 ∧ coreWeight 9 = 2 ∧ (489 : Nat).testBit 9 = false := by decide

#print axioms every_physical_pivot
#print axioms witness_data

end W113.JinCutCensus
