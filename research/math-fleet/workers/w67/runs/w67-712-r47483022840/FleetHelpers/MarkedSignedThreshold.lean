prelude
import FleetHelpers.SignedDegreeSaturation
namespace FleetHelpers.MarkedSignedThreshold
open FleetHelpers.MarkedDeletion
open FleetHelpers.RootRestriction
open FleetHelpers.SignedPairRestriction
open FleetHelpers.ExceptionalSignedPair
open FleetHelpers.SignedDegreeSaturation

theorem tenHolesFromMarkedCap (cap : ∀ p : Nat → Bool, Ordinary 13 p → Uncovered 13 p → edgeCount 13 p≤170)
    (p h : Nat → Bool) (safe : Ordinary 13 p) (shape : Pattern p h)
    (bounded : pointCount 13 0 h≤1) (ten : 10≤edgeCount 13 h) : False := by
  have value := exceptionalPair shape
  have empty := emptyFromNegative 13 0 1 p h (by omega) bounded
  have missing := zeroPairIsMissing 13 p geometry13 empty
  have bound := cap p safe missing
  have s := shape.mass
  unfold signedSize at s
  omega

theorem fromDeletionCaps (cap : ∀ p : Nat → Bool, Ordinary 13 p → Uncovered 13 p → edgeCount 13 p≤170)
    (p h : Nat → Bool) (safe : Ordinary 13 p) (mass : signedSize 13 p h=161)
    (one : ∀ i,i<13 → signedOne 13 i p h≤124)
    (two : ∀ i j,i<13 → j<13 → i≠j → FleetHelpers.SignedPairIncidence.signedTwo 13 i j p h≤93)
    (a : 38≤signedPoint 13 0 p h) (b : 38≤signedPoint 13 1 p h)
    (bounded : pointCount 13 0 h≤1) (ten : 10≤edgeCount 13 h) : False :=
  tenHolesFromMarkedCap cap p h safe (physicalPattern mass one two a b) bounded ten

#print axioms tenHolesFromMarkedCap
#print axioms fromDeletionCaps
end FleetHelpers.MarkedSignedThreshold
