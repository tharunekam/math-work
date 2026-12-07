prelude
import Init

namespace MO515077.TraceZeroSix

private def bit (mask index : Nat) : Bool :=
  mask / (2 ^ index) % 2 == 1

private def marked (mask : Nat) (xs : List Nat) : List Nat :=
  xs.filter (bit mask)

private def count (mask : Nat) (xs : List Nat) : Nat :=
  (marked mask xs).length

private def allowedPools (center : Nat) : List Nat :=
  if center < 3 then [center, (center + 2) % 3]
  else [center - 3, (center - 2) % 3]

private def firstMarkCompatible (low selected : Nat) : Bool :=
  let a := count selected [0, 1, 2]
  let b := count selected [3, 4, 5]
  let l := count low [0, 1, 2]
  let eachHasParent := (marked selected (List.range 6)).all fun c =>
    (allowedPools c).any (bit low)
  let onePool := l != 1 || (a <= 1 && b <= 1)
  let twoPools := l != 2 || ((a != 3 || b <= 1) && (b != 3 || a <= 1))
  eachHasParent && onePool && twoPools

private def assign (low : Nat) : List Nat → Nat → Bool
  | [], _ => true
  | c :: tail, used => (List.range 6).any fun slot =>
      let pool := slot / 2
      !(bit used slot) && bit low pool && (allowedPools c).contains pool &&
        assign low tail (used + 2 ^ slot)

def allCompatibleProfilesMatch : Bool :=
  (List.range 8).all fun low =>
    (List.range 64).all fun selected =>
      !firstMarkCompatible low selected ||
        assign low (marked selected (List.range 6)) 0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem exact_six_center_assignment : allCompatibleProfilesMatch = true := by
  decide

#print axioms exact_six_center_assignment

end MO515077.TraceZeroSix
