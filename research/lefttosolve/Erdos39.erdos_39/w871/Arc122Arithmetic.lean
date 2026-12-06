prelude
import Init.Omega
import Init.Data.Nat.Lemmas

/-!
Integer certificates for the 123-scale shifted-arc construction in arc-horizon.md.
The witness table is checked for minimality at every scale. Subsequent rows derive
their available-rank counts from earlier quotas. This file checks the arithmetic;
the combinatorial selection and primality arguments are given in the companion proof.
-/
namespace Erdos39.Arc122Arithmetic

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private def allBelow (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | n+1 => allBelow f n && f n

private theorem from_allBelow {f : Nat → Bool} {n i : Nat}
    (h : allBelow f n = true) (hi : i < n) : f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [allBelow, Bool.and_eq_true] at h
    by_cases he : i = n
    · simpa [he] using h.2
    · exact ih h.1 (by omega)

private def sumBelow (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => sumBelow f n + f n

def quota : Nat → Nat
  | 0 => 1
  | 1 => 1
  | 2 => 1
  | 3 => 1
  | 4 => 1
  | 5 => 1
  | 6 => 1
  | 7 => 1
  | 8 => 1
  | 9 => 1
  | 10 => 1
  | 11 => 1
  | 12 => 1
  | 13 => 1
  | 14 => 1
  | 15 => 1
  | 16 => 1
  | 17 => 2
  | 18 => 2
  | 19 => 2
  | 20 => 3
  | 21 => 3
  | 22 => 4
  | 23 => 5
  | 24 => 7
  | 25 => 8
  | 26 => 11
  | 27 => 14
  | 28 => 19
  | 29 => 25
  | 30 => 32
  | 31 => 43
  | 32 => 57
  | 33 => 76
  | 34 => 102
  | 35 => 136
  | 36 => 182
  | 37 => 244
  | 38 => 328
  | 39 => 442
  | 40 => 595
  | 41 => 803
  | 42 => 1084
  | 43 => 1465
  | 44 => 1983
  | 45 => 2686
  | 46 => 3641
  | 47 => 4941
  | 48 => 6711
  | 49 => 9123
  | 50 => 12410
  | 51 => 16894
  | 52 => 23015
  | 53 => 31374
  | 54 => 42800
  | 55 => 58422
  | 56 => 79797
  | 57 => 109057
  | 58 => 149131
  | 59 => 204045
  | 60 => 279330
  | 61 => 382591
  | 62 => 524288
  | 63 => 718817
  | 64 => 985989
  | 65 => 1353086
  | 66 => 1857685
  | 67 => 2551566
  | 68 => 3506096
  | 69 => 4819680
  | 70 => 6628036
  | 71 => 9118411
  | 72 => 12549211
  | 73 => 17277159
  | 74 => 23794833
  | 75 => 32782600
  | 76 => 45180459
  | 77 => 62287465
  | 78 => 85899346
  | 79 => 118499029
  | 80 => 163520469
  | 81 => 225714075
  | 82 => 311652956
  | 83 => 430434397
  | 84 => 594652044
  | 85 => 821743563
  | 86 => 1135859120
  | 87 => 1570452475
  | 88 => 2171874821
  | 89 => 3004360355
  | 90 => 4156943773
  | 91 => 5753060030
  | 92 => 7963868739
  | 93 => 11026751511
  | 94 => 15270994831
  | 95 => 21153455710
  | 96 => 29308098367
  | 97 => 40614807626
  | 98 => 56294995343
  | 99 => 78044452414
  | 100 => 108217984126
  | 101 => 150086051290
  | 102 => 208191550822
  | 103 => 288845880841
  | 104 => 400818763561
  | 105 => 556297639316
  | 106 => 772222158329
  | 107 => 1072140673770
  | 108 => 1488793265247
  | 109 => 2067706086365
  | 110 => 2872193639905
  | 111 => 3990321354860
  | 112 => 5544597879189
  | 113 => 7705468942187
  | 114 => 10710106129300
  | 115 => 14888571372696
  | 116 => 20700256833648
  | 117 => 28784641412447
  | 118 => 40031996687738
  | 119 => 55681894275207
  | 120 => 77460461207125
  | 121 => 107771645724543
  | 122 => 149963775313066
  | _ => 0

def quotaCondition (j : Nat) : Prop :=
  0 < quota j ∧ (quota j - 1)^2 * (j+2)^4 < 2^j ∧ 2^j ≤ (quota j)^2 * (j+2)^4

private instance (j : Nat) : Decidable (quotaCondition j) := by unfold quotaCondition; infer_instance

theorem quota_spec (j : Nat) (hj : j < 123) : quotaCondition j := by
  have h : allBelow (fun i => decide (quotaCondition i)) 123 = true := by decide
  exact of_decide_eq_true (from_allBelow h hj)

def forbidden : Nat := sumBelow (fun j => quota j * (quota j - 1) / 2) 42
def cyclicPrime : Nat := 34500001
def diameter : Nat := 322000000000000
def slope : Nat := 376000000000000
def modulus : Nat := 570000000000029
def arc : Nat := slope / 2
private def ceilDiv (a b : Nat) := (a + b - 1) / b

def scaleAt : Nat → Nat
  | 0 => 71
  | 1 => 70
  | 2 => 69
  | 3 => 68
  | 4 => 67
  | 5 => 66
  | 6 => 65
  | 7 => 64
  | 8 => 63
  | 9 => 62
  | 10 => 61
  | 11 => 60
  | 12 => 59
  | 13 => 58
  | 14 => 57
  | 15 => 42
  | 16 => 56
  | 17 => 43
  | 18 => 55
  | 19 => 54
  | 20 => 44
  | 21 => 53
  | 22 => 45
  | 23 => 52
  | 24 => 46
  | 25 => 51
  | 26 => 50
  | 27 => 47
  | 28 => 49
  | 29 => 48
  | _ => 0

def cyclicFree (i : Nat) := cyclicPrime - 1 - sumBelow (fun t => quota (scaleAt t)) i

def cyclicSupply (i : Nat) : Nat :=
  let v := cyclicFree i
  let cycle := cyclicPrime * (cyclicPrime-1)
  let independent := max (v-forbidden) (ceilDiv (v*v) (v+2*forbidden))
  let length := min cycle (min (diameter+1) (2^scaleAt i))
  ceilDiv (length*independent) cycle

theorem cyclic_rows (i : Nat) (hi : i < 30) : quota (scaleAt i) ≤ cyclicSupply i := by
  have h : allBelow (fun t => decide (quota (scaleAt t) ≤ cyclicSupply t)) 30 = true := by decide
  exact of_decide_eq_true (from_allBelow h hi)

private def appears (j : Nat) := sumBelow (fun t => if scaleAt t = j then 1 else 0) 30

theorem cyclic_order (j : Nat) (hj : j < 30) : appears (42+j) = 1 := by
  have h : allBelow (fun t => decide (appears (42+t) = 1)) 30 = true := by decide
  exact of_decide_eq_true (from_allBelow h hj)

private def suffixWidth : Nat := (2^74-arc)/slope + 1

-- Endpoints of the five disjoint square-root intervals at scale 74.
private def piece : Nat → Nat × Nat
  | 0 => (1, 13711309)
  | 1 => (23874673, 27531799)
  | 2 => (33763887, 36441734)
  | 3 => (41352147, 43566041)
  | 4 => (47749346, 49678969)
  | _ => (0, 0)

def pieceFits (i : Nat) : Prop :=
  let (a,b) := piece i
  1 ≤ a ∧ a ≤ b ∧ b ≤ suffixWidth ∧ i*modulus ≤ a^2 ∧ b^2 < i*modulus+arc ∧
    (i+1<5 → b < (piece (i+1)).1)

private instance (i : Nat) : Decidable (pieceFits i) := by
  unfold pieceFits
  dsimp
  infer_instance

theorem square_intervals (i : Nat) (hi : i < 5) : pieceFits i := by
  have h : allBelow (fun t => decide (pieceFits t)) 5 = true := by decide
  exact of_decide_eq_true (from_allBelow h hi)

private def suffixCount := sumBelow (fun i => (piece i).2 - (piece i).1 + 1) 5
private def center := (modulus-1)/2
private def leftRadius := quota 73 / 2
private def rightRadius := quota 73 - 1 - leftRadius
private def leftSquare := leftRadius * (leftRadius+1)
private def rightSquare := rightRadius * (rightRadius-1)
private def centerShift := (3*modulus+1)/4

theorem starter_spans :
    slope > diameter ∧ 2*(arc-1) < slope ∧ diameter < 2*slope-(arc-1) ∧
    (quota 72-1)^2 < arc ∧ slope*(quota 72-1)+(quota 72-1)^2 < 2^72 ∧
    center^2 % modulus = centerShift ∧ centerShift + max leftSquare rightSquare < modulus ∧
    max leftSquare rightSquare < arc ∧ slope - 2*leftRadius > diameter ∧
    slope*(quota 73-1)+rightSquare-leftSquare < 2^73 ∧
    quota 72-1 < center-leftRadius ∧ center+rightRadius < modulus-suffixWidth ∧
    suffixCount = 24189803 ∧ quota 74 ≤ suffixCount ∧
    slope - 2*suffixWidth + 1 > diameter ∧ slope*(suffixWidth-1)+arc-1 < 2^74 := by decide

def shortLength (j : Nat) := (quota j - 1)*modulus/arc+1
def shortStart (i : Nat) := quota 72 + sumBelow (fun t => shortLength (75+t)) i

def shortCondition (i : Nat) : Prop :=
  let j := 75+i
  let len := shortLength j
  let last := shortStart i + len - 1
  last < center-leftRadius ∧ 2*last+1 < modulus-(arc-1) ∧
    quota j ≤ ceilDiv (len*arc) modulus ∧ slope*(len-1)+arc-1 < 2^j

private instance (i : Nat) : Decidable (shortCondition i) := by unfold shortCondition; dsimp; infer_instance

theorem short_rows (i : Nat) (hi : i < 23) : shortCondition i := by
  have h : allBelow (fun t => decide (shortCondition t)) 23 = true := by decide
  exact of_decide_eq_true (from_allBelow h hi)

def fullFree (i : Nat) :=
  modulus - sumBelow (fun t => quota (72+t)) 26 - sumBelow (fun t => quota (122-t)) i

def fullWidth (i : Nat) := min arc (fullFree i + (slope-diameter))
def edgeCost (i : Nat) :=
  let tail := fullWidth i - (slope-diameter)
  tail*(tail+1)/2

def fullSupply (i : Nat) := ceilDiv (fullFree i*fullWidth i-edgeCost i) modulus

def fullCondition (i : Nat) : Prop :=
  let v := fullFree i
  let w := fullWidth i
  let j := 122-i
  1 ≤ w ∧ w ≤ arc ∧ edgeCost i ≤ v*w ∧ slope*(modulus-1)+w-1 < 2^j ∧
    quota j + 380746982823 ≤ fullSupply i

private instance (i : Nat) : Decidable (fullCondition i) := by unfold fullCondition; dsimp; infer_instance

theorem full_rows (i : Nat) (hi : i < 25) : fullCondition i := by
  have h : allBelow (fun t => decide (fullCondition t)) 25 = true := by decide
  exact of_decide_eq_true (from_allBelow h hi)

theorem totals :
    forbidden = 716791 ∧ cyclicFree 30 = 1015846 ∧
    fullFree 0 = 569853923485065 ∧ fullFree 25 = 36500333211730 ∧
    fullSupply 6 = quota 116 + 380746982823 ∧
    sumBelow quota 123 = 533499700275615 ∧ quota 122 = 149963775313066 := by decide

end Erdos39.Arc122Arithmetic
