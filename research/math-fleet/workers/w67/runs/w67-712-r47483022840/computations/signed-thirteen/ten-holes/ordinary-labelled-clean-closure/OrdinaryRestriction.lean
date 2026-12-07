prelude
import FleetHelpers.RootRestriction

namespace FleetHelpers.OrdinaryRestriction
open FleetHelpers.MarkedCore
open FleetHelpers.MarkedDeletion
open FleetHelpers.RootRestriction

def checkOrdinary (n v : Nat) : Bool :=
  ((masks n 3).filter (missingRoot v) == (masks (n-1) 3).map (liftMask v)) &&
  every (fun q => (masks n 4).contains (liftMask v q) &&
    (faces n (liftMask v q) == (faces (n-1) q).map (liftMask v))) (masks (n-1) 4)

theorem ordinaryRestrict {n v : Nat} {p : Nat → Bool} (geom : checkOrdinary n v=true)
    (safe : Ordinary n p) : Ordinary (n-1) (restricted v p) ∧
      edgeCount (n-1) (restricted v p)=deletion n p v := by
  have h : (masks n 3).filter (missingRoot v) = (masks (n-1) 3).map (liftMask v) ∧
      every (fun q => (masks n 4).contains (liftMask v q) &&
        (faces n (liftMask v q) == (faces (n-1) q).map (liftMask v))) (masks (n-1) 4) = true := by
    simpa [checkOrdinary] using geom
  constructor
  · intro q hq
    have good : liftMask v q ∈ masks n 4 ∧ faces n (liftMask v q) = (faces (n-1) q).map (liftMask v) := by
      simpa using everyMem h.2 hq
    obtain ⟨t,ht,absent⟩ := safe _ good.1
    rw [good.2] at ht
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp ht
    exact ⟨s,hs,absent⟩
  · unfold edgeCount deletion
    have project (ts : List Nat) : sumBy (survives p v) ts = sumBy (indicator p) (ts.filter (missingRoot v)) := by
      induction ts with
      | nil => rfl
      | cons t ts ih =>
        cases e : missingRoot v t with
        | false =>
          have k : ((t &&& (1 <<< v)) == 0) = false := e
          simp [sumBy,survives,absence,e,k,ih]
        | true =>
          have k : ((t &&& (1 <<< v)) == 0) = true := e
          simp [sumBy,survives,absence,e,k,ih]
    rw [project,h.1,sumMap] <;> rfl

def universalCap (n cap : Nat) : Prop := ∀ p : Nat → Bool, Ordinary n p → edgeCount n p ≤ cap

theorem deletionCap {n limit : Nat} {p : Nat → Bool} {v : Nat}
    (geom : every (checkOrdinary n) (List.range n) = true)
    (prior : universalCap (n-1) limit) (safe : Ordinary n p) (vertex : v < n) :
    deletion n p v ≤ limit := by
  have k := ordinaryRestrict (everyMem geom (List.mem_range.mpr vertex)) safe
  rw [←k.2]
  exact prior _ k.1

theorem allCaps {n limit up : Nat}
    (geom : every (checkOrdinary n) (List.range n) = true)
    (count : uniform n (List.range n) = true) (previous : universalCap (n-1) limit)
    (floor : ∀ mass : Nat, (n-3)*mass ≤ n*limit → mass ≤ up) : universalCap n up := by
  intro p safe
  apply floor
  have bound := boundedSum (deletion n p) (List.range n) limit
    (fun _ hin => deletionCap geom previous safe (List.mem_range.mp hin))
  rw [fullDeletionSum n _ p count, List.length_range] at bound
  exact bound

set_option maxHeartbeats 18000000
set_option maxRecDepth 20000

theorem geometry8 : every (checkOrdinary 8) (List.range 8) = true := by decide +kernel
theorem geometry9 : every (checkOrdinary 9) (List.range 9) = true := by decide +kernel
theorem geometry10 : every (checkOrdinary 10) (List.range 10) = true := by decide +kernel

theorem globalEight (base : universalCap 7 23) : universalCap 8 36 :=
  allCaps geometry8 (by decide +kernel) base (by intro m hm; omega)

theorem globalNine (base : universalCap 7 23) : universalCap 9 54 :=
  allCaps geometry9 (by decide +kernel) (globalEight base) (by intro m hm; omega)

#print axioms ordinaryRestrict
#print axioms deletionCap
#print axioms allCaps
#print axioms globalEight
#print axioms globalNine
end FleetHelpers.OrdinaryRestriction
