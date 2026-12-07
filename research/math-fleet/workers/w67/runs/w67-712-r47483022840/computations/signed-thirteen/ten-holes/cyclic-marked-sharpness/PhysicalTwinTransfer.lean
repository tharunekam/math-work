prelude
import FleetHelpers.ThreeDeletionTwins
import FleetHelpers.RootRestriction
namespace FleetHelpers.PhysicalTwinTransfer
open FleetHelpers.MarkedCore
open FleetHelpers.MarkedDeletion
open FleetHelpers.RootRestriction
open FleetHelpers.ThreeDeletionTwins

def eligible (n i j : Nat) : Bool := decide (2≤i ∧ i<n ∧ 2≤j ∧ j<n ∧ i≠j)
def incident (side i j : Nat) : Nat := side ||| (1 <<< i) ||| (1 <<< j)
def endpointLink (n side : Nat) (p : Nat → Bool) (i j : Nat) : Bool :=
  if eligible n i j then p (incident side i j) else false

def TwinEndpoints (n : Nat) (p : Nat → Bool) : Prop :=
  ∀ i j, endpointLink n 1 p i j=endpointLink n 2 p i j

def shrink (v i : Nat) := if i<v then i else i-1

def entry (n v i j : Nat) : Bool :=
  if eligible n i j && (i!=v) && (j!=v) then
    let a := shrink v i
    let b := shrink v j
    eligible (n-1) a b &&
    (liftMask v (incident 1 a b)==incident 1 i j) &&
    (liftMask v (incident 2 a b)==incident 2 i j)
  else true

def check (n v : Nat) : Bool :=
  every (fun i => every (entry n v i) (List.range n)) (List.range n)

theorem inherited {n v : Nat} {p : Nat → Bool} (geom : check n v=true)
    (child : TwinEndpoints (n-1) (restricted v p)) :
    twinsAway v (endpointLink n 1 p) (endpointLink n 2 p) := by
  intro i j iv jv
  cases e : eligible n i j with
  | false => simp [endpointLink,e]
  | true =>
    have points : 2≤i ∧ i<n ∧ 2≤j ∧ j<n ∧ i≠j := by simpa [eligible] using e
    have u := everyMem geom (List.mem_range.mpr points.2.1)
    have k := everyMem u (List.mem_range.mpr points.2.2.2.1)
    have q : eligible (n-1) (shrink v i) (shrink v j)=true ∧
        liftMask v (incident 1 (shrink v i) (shrink v j))=incident 1 i j ∧
        liftMask v (incident 2 (shrink v i) (shrink v j))=incident 2 i j := by
      simpa [entry,e,iv,jv,and_assoc] using k
    have prev := child (shrink v i) (shrink v j)
    simpa [endpointLink,e,q.1,restricted,q.2.1,q.2.2] using prev

theorem fromThreeHigh {n cap : Nat} (p : Nat → Bool) (xs : List Nat) (nd : xs.Nodup)
    (coordinates : every (check n) xs=true) (three : 3≤(high cap (deletion n p) xs).length)
    (children : ∀ v∈xs, cap≤deletion n p v → TwinEndpoints (n-1) (restricted v p)) :
    TwinEndpoints n p := by
  apply glueHigh xs nd cap (deletion n p) _ _ three
  intro v hv size
  exact inherited (everyMem coordinates hv) (children v hv size)

set_option maxRecDepth 20000
set_option maxHeartbeats 10000000

theorem maps11 : every (check 11) (outside 11)=true := by decide +kernel

theorem twins11 (p : Nat → Bool) (mass : 99≤edgeCount 11 p)
    (first : deletion 11 p 0≤75) (second : deletion 11 p 1≤75)
    (rest : ∀ v∈outside 11, deletion 11 p v≤72)
    (children : ∀ v∈outside 11, 72≤deletion 11 p v → TwinEndpoints 10 (restricted v p)) :
    TwinEndpoints 11 p := by
  have many := at11 p mass first second rest
  exact fromThreeHigh p (outside 11) (by decide) maps11 (by omega) children

theorem maps12 : every (check 12) (outside 12)=true := by decide +kernel

theorem twins12 (p : Nat → Bool) (mass : 132≤edgeCount 12 p)
    (first : deletion 12 p 0≤102) (second : deletion 12 p 1≤102)
    (rest : ∀ v∈outside 12, deletion 12 p v≤99)
    (children : ∀ v∈outside 12, 99≤deletion 12 p v → TwinEndpoints 11 (restricted v p)) :
    TwinEndpoints 12 p := by
  have many := at12 p mass first second rest
  exact fromThreeHigh p (outside 12) (by decide) maps12 (by omega) children

theorem maps13 : every (check 13) (outside 13)=true := by decide +kernel

theorem twins13 (p : Nat → Bool) (mass : 172≤edgeCount 13 p)
    (first : deletion 13 p 0≤136) (second : deletion 13 p 1≤136)
    (rest : ∀ v∈outside 13, deletion 13 p v≤132)
    (children : ∀ v∈outside 13, 132≤deletion 13 p v → TwinEndpoints 12 (restricted v p)) :
    TwinEndpoints 13 p := by
  have many := at13 p mass first second rest
  exact fromThreeHigh p (outside 13) (by decide) maps13 (by omega) children

#print axioms inherited
#print axioms fromThreeHigh
#print axioms twins11
#print axioms twins12
#print axioms twins13
end FleetHelpers.PhysicalTwinTransfer
