prelude
import FleetHelpers.ExceptionalSignedPair
namespace FleetHelpers.ThreeVertexSignedRestriction
open FleetHelpers.MarkedCore
open FleetHelpers.MarkedDeletion
open FleetHelpers.RootRestriction
open FleetHelpers.SignedPairRestriction
open FleetHelpers.SignedPairIncidence
open FleetHelpers.ExceptionalSignedPair

def keep (t : Nat) : Bool := !vertex 10 t && !vertex 11 t && !vertex 12 t
def allThree (t : Nat) : Bool := vertex 10 t && vertex 11 t && vertex 12 t

set_option maxHeartbeats 50000000
set_option maxRecDepth 60000

theorem survivingMasks : (masks 13 3).filter keep=masks 10 3 := by decide +kernel
theorem commonMask : (masks 13 3).filter allThree=[7168] := by decide +kernel

private theorem filteredCount (p sel : Nat → Bool) (xs : List Nat) :
    sumBy (indicator (fun t => p t && sel t)) xs=sumBy (indicator p) (xs.filter sel) := by
  induction xs with
  | nil => rfl
  | cons t ts ih =>
    cases e:sel t <;> simp [sumBy,indicator,e,ih]

theorem smallCount (p : Nat → Bool) : edgeCount 13 (fun t => p t && keep t)=edgeCount 10 p := by
  unfold edgeCount
  rw [filteredCount,survivingMasks]

theorem lastCount (p : Nat → Bool) : edgeCount 13 (fun t => p t && allThree t)=indicator p 7168 := by
  unfold edgeCount
  rw [filteredCount,commonMask]
  simp [sumBy]

theorem inclusion (p : Nat → Bool) :
    edgeCount 10 p + (pointCount 13 10 p + (pointCount 13 11 p + (pointCount 13 12 p+indicator p 7168))) =
      edgeCount 13 p + (pairCount 13 10 11 p + (pairCount 13 10 12 p+pairCount 13 11 12 p)) := by
  rw [←smallCount,←lastCount]
  unfold pointCount pairCount edgeCount
  simp only [←splitSum]
  apply sumEqual
  intro t _
  cases a:p t <;> cases b:vertex 10 t <;> cases c:vertex 11 t <;> cases d:vertex 12 t <;>
    simp [indicator,keep,allThree,a,b,c,d]

private theorem ordered (xs : List Nat) (f g : Nat → Nat) (cap : ∀ i∈xs, f i≤g i) : sumBy f xs≤sumBy g xs := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    have first := cap y (by simp)
    have tail := ih (fun z hz => cap z (List.mem_cons_of_mem y hz))
    simp only [sumBy]; omega

theorem unionBound (h : Nat → Bool) :
    edgeCount 13 h+(indicator h 7168+indicator h 7168)≤
      edgeCount 10 h+(pointCount 13 10 h+(pointCount 13 11 h+pointCount 13 12 h)) := by
  rw [←smallCount,←lastCount]
  unfold pointCount edgeCount
  simp only [←splitSum]
  apply ordered
  intro t _
  cases a:h t <;> cases b:vertex 10 t <;> cases c:vertex 11 t <;> cases d:vertex 12 t <;>
    simp [indicator,keep,allThree,a,b,c,d]

theorem signedInclusion (p h : Nat → Bool) :
    signedSize 10 p h+signedPoint 13 10 p h+signedPoint 13 11 p h+signedPoint 13 12 p h+
      ((indicator p 7168:Int)-(indicator h 7168:Int)) =
    signedSize 13 p h+signedPair 13 10 11 p h+signedPair 13 10 12 p h+signedPair 13 11 12 p h := by
  have a := inclusion p
  have b := inclusion h
  unfold signedSize signedPoint signedPair
  omega

theorem score69 {p h : Nat → Bool} (shape : Pattern p h) (hole : h 7168=true)
    (nonordinary : p 7168=false) : signedSize 10 p h=69 := by
  have a : signedPoint 13 10 p h=37 := shape.degrees 10 (by decide)
  have b : signedPoint 13 11 p h=37 := shape.degrees 11 (by decide)
  have c : signedPoint 13 12 p h=37 := shape.degrees 12 (by decide)
  have ab := regularTight shape 10 (by decide) 11 (by decide)
  have ac := regularTight shape 10 (by decide) 12 (by decide)
  have bc := regularTight shape 11 (by decide) 12 (by decide)
  change pairCount 13 10 11 p=pairCount 13 10 11 h+6 at ab
  change pairCount 13 10 12 p=pairCount 13 10 12 h+6 at ac
  change pairCount 13 11 12 p=pairCount 13 11 12 h+6 at bc
  have eq := signedInclusion p h
  have F := shape.mass
  simp [indicator,hole,nonordinary,signedPair] at eq
  omega

theorem fourHoles {h : Nat → Bool} (ten : 10≤edgeCount 13 h) (shared : h 7168=true)
    (a : pointCount 13 10 h≤2) (b : pointCount 13 11 h≤3) (c : pointCount 13 12 h≤3) :
    4≤edgeCount 10 h := by
  have bound := unionBound h
  simp [indicator,shared] at bound
  omega

theorem commonHoleImpossible (p h : Nat → Bool) (shape : Pattern p h) (safe : Ordinary 13 p)
    (firstHoleDegree : pointCount 13 0 h≤1) (ten : 10≤edgeCount 13 h)
    (shared : h 7168=true) (notEdge : p 7168=false)
    (at10 : pointCount 13 10 h≤2) (at11 : pointCount 13 11 h≤3) (at12 : pointCount 13 12 h≤3) : False := by
  have value := score69 shape shared notEdge
  exact h10Terminal p h shape safe firstHoleDegree (by omega) (fourHoles ten shared at10 at11 at12)

#print axioms survivingMasks
#print axioms commonMask
#print axioms inclusion
#print axioms unionBound
#print axioms signedInclusion
#print axioms score69
#print axioms fourHoles
#print axioms commonHoleImpossible
end FleetHelpers.ThreeVertexSignedRestriction
