prelude
import FleetHelpers.SignedPairIncidence

namespace FleetHelpers.ExceptionalSignedPair
open FleetHelpers.MarkedCore
open FleetHelpers.MarkedDeletion
open FleetHelpers.RootRestriction
open FleetHelpers.SignedPairRestriction
open FleetHelpers.SignedPairIncidence

def regular : List Nat := [2,3,4,5,6,7,8,9,10,11,12]
def cap (j : Nat) : Nat := if j<2 then 7 else 6

structure Pattern (p h : Nat → Bool) : Prop where
  mass : signedSize 13 p h=161
  degrees : ∀ i, i<13 → signedPoint 13 i p h = (if i<2 then 38 else 37)
  pairDeletions : ∀ i j, i<13 → j<13 → i≠j → signedTwo 13 i j p h≤93

set_option maxHeartbeats 8000000
set_option maxRecDepth 30000

theorem regularData : every (fun i => decide (2≤i ∧ i<13) &&
    (sumBy cap (others 13 i)==74) && (others 13 i).contains 0) regular=true := by decide +kernel

theorem regularTight {p h : Nat → Bool} (shape : Pattern p h) (i : Nat) (reg : i∈regular)
    (j : Nat) (inside : j∈others 13 i) : pairCount 13 i j p=pairCount 13 i j h+cap j := by
  have cert : (2≤i ∧ i<13) ∧ sumBy cap (others 13 i)=74 ∧ 0∈others 13 i := by
    simpa [and_assoc] using everyMem regularData reg
  have di : signedPoint 13 i p h=37 := by
    have hr : ¬i<2 := by omega
    simpa [hr] using shape.degrees i cert.1.2
  have upper (k : Nat) (hk : k∈others 13 i) : pairCount 13 i k p≤pairCount 13 i k h+cap k := by
    have range : k∈List.range 13 ∧ k≠i := by simpa [others] using hk
    have bound := shape.pairDeletions i k cert.1.2 (List.mem_range.mp range.1) (Ne.symm range.2)
    have add := physicalInclusionExclusion 13 i k p h
    have val := shape.degrees k (List.mem_range.mp range.1)
    have mass := shape.mass
    unfold signedPair at add
    by_cases small : k<2
    · simp [small] at val
      simp [cap,small]; omega
    · simp [small] at val
      simp [cap,small]; omega
  have geom := everyMem allThirteen (List.mem_range.mpr cert.1.2)
  have dp := pairsSum 13 i p geom
  have dh := pairsSum 13 i h geom
  have total : sumBy (fun k => pairCount 13 i k p) (others 13 i) =
      sumBy (fun k => pairCount 13 i k h+cap k) (others 13 i) := by
    rw [splitSum,cert.2.1]
    unfold signedPoint at di
    omega
  exact tightEntries _ _ _ upper total inside

theorem exceptionalPair {p h : Nat → Bool} (shape : Pattern p h) : signedPair 13 0 1 p h = -1 := by
  have cross (j : Nat) (hj : j∈regular) : pairCount 13 0 j p=pairCount 13 0 j h+7 := by
    have cert : (2≤j ∧ j<13) ∧ sumBy cap (others 13 j)=74 ∧ 0∈others 13 j := by
      simpa [and_assoc] using everyMem regularData hj
    rw [swapPair 13 0 j p,swapPair 13 0 j h]
    exact regularTight shape j hj 0 cert.2.2
  have tails : sumBy (fun k => pairCount 13 0 k p) regular =
      sumBy (fun k => pairCount 13 0 k h) regular+77 := by
    calc
      _ = sumBy (fun k => pairCount 13 0 k h+7) regular := sumEqual _ _ _ cross
      _ = _ := by rw [splitSum,constantSum] <;> rfl
  have geom := everyMem allThirteen (List.mem_range.mpr (by decide : 0<13))
  have sp := pairsSum 13 0 p geom
  have sh := pairsSum 13 0 h geom
  change pairCount 13 0 1 p+sumBy (fun k => pairCount 13 0 k p) regular=2*pointCount 13 0 p at sp
  change pairCount 13 0 1 h+sumBy (fun k => pairCount 13 0 k h) regular=2*pointCount 13 0 h at sh
  have d : signedPoint 13 0 p h=38 := shape.degrees 0 (by decide)
  unfold signedPoint at d
  unfold signedPair
  omega

theorem h10Terminal (p h : Nat → Bool) (shape : Pattern p h) (safe : Ordinary 13 p)
    (limited : pointCount 13 0 h≤1) (score : 69≤signedSize 10 p h)
    (retains : 4≤edgeCount 10 h) : False := by
  have q := exceptionalPair shape
  exact tenHoleTerminal p h safe (by omega) limited score retains

#print axioms regularData
#print axioms regularTight
#print axioms exceptionalPair
#print axioms h10Terminal
end FleetHelpers.ExceptionalSignedPair
