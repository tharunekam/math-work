prelude
import FleetHelpers.OrdinaryPairCoverTen

namespace FleetHelpers.ArbitraryPairCoverTen
open FleetHelpers.MarkedCore
open FleetHelpers.MarkedDeletion
open FleetHelpers.MarkedRelabelling
open FleetHelpers.RootRestriction
open FleetHelpers.RebuiltNine
open FleetHelpers.FamilyIsomorphism
open FleetHelpers.OrdinaryPairCoverTen

def place (a b : Nat) : List Nat := a :: b :: ((List.range 10).filter (fun i => i != a && i != b))
def marks (a b : Nat) : Nat := (1 <<< a) ||| (1 <<< b)
def quads := FleetHelpers.MarkedCore.masks 10 4

def geometry (a b : Nat) : Bool :=
  let move := moved (place a b)
  let ts := tripleList 10
  every (fun t => (ts.map move).contains t) ts &&
  every (fun t => ts.contains (move t) && (!onPair t || ((move t &&& marks a b) == marks a b))) ts &&
  every (fun q => quads.contains (move q) && every (fun t =>
    ((faces 10 q).map move).contains t) (faces 10 (move q))) quads

private theorem permSum {α : Type} {a b : List α} (f : α → Nat) (h : a.Perm b) :
    sumBy f a=sumBy f b := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [sumBy,ih]
  | swap _ _ _ => simp only [sumBy]; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem placeVerified (a b : Nat) (p : Nat → Bool) (geo : geometry a b=true)
    (safe : Ordinary 10 p) (high : 73≤edgeCount 10 p) :
    ∃ t∈tripleList 10, (t &&& marks a b)=marks a b ∧ p t=true := by
  let move := moved (place a b)
  let pull := fun t => p (move t)
  have h : every (fun t => ((tripleList 10).map move).contains t) (tripleList 10)=true ∧
      every (fun t => (tripleList 10).contains (move t) &&
        (!onPair t || ((move t &&& marks a b)==marks a b))) (tripleList 10)=true ∧
      every (fun q => quads.contains (move q) && every (fun t =>
        ((faces 10 q).map move).contains t) (faces 10 (move q))) quads=true := by
    simpa [geometry,move,and_assoc] using geo
  have reindex : (tripleList 10).Perm ((tripleList 10).map move) := by
    apply permOfNodupCover (by decide)
    · intro t ht
      simpa using everyMem h.1 ht
    · simp
  have count : edgeCount 10 p=edgeCount 10 pull := by
    have w := permSum (indicator p) reindex
    rw [sumMap] at w
    exact w
  have safePull : Ordinary 10 pull := by
    intro q hq
    have cert : move q∈quads ∧ every (fun t => ((faces 10 q).map move).contains t) (faces 10 (move q))=true := by
      simpa using everyMem h.2.2 hq
    obtain ⟨t,ht,no⟩ := safe _ cert.1
    have found : t ∈ (faces 10 q).map move := by simpa using everyMem cert.2 ht
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp found
    exact ⟨u,hu,no⟩
  obtain ⟨s,hs,mark,ordinary⟩ := markedPairCovered pull safePull (by omega)
  have original : move s ∈ tripleList 10 ∧ (move s &&& marks a b)=marks a b := by
    simpa [mark] using everyMem h.2.1 hs
  exact ⟨move s,original.1,original.2,ordinary⟩

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000000
def pairsAt (a : Nat) : Bool := every (fun b => a==b || geometry a b) (List.range 10)
private theorem row0 : pairsAt 0=true := by decide +kernel
private theorem row1 : pairsAt 1=true := by decide +kernel
private theorem row2 : pairsAt 2=true := by decide +kernel
private theorem row3 : pairsAt 3=true := by decide +kernel
private theorem row4 : pairsAt 4=true := by decide +kernel
private theorem row5 : pairsAt 5=true := by decide +kernel
private theorem row6 : pairsAt 6=true := by decide +kernel
private theorem row7 : pairsAt 7=true := by decide +kernel
private theorem row8 : pairsAt 8=true := by decide +kernel
private theorem row9 : pairsAt 9=true := by decide +kernel

theorem checkedRows (a : Nat) (lo : a<10) : pairsAt a=true := by
  have options : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 ∨ a=8 ∨ a=9 := by omega
  rcases options with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row0
  · exact row1
  · exact row2
  · exact row3
  · exact row4
  · exact row5
  · exact row6
  · exact row7
  · exact row8
  · exact row9

theorem everyPairCovered (p : Nat → Bool) (safe : Ordinary 10 p) (atLeast : 73≤edgeCount 10 p)
    (a b : Fin 10) (distinct : a≠b) :
    ∃ t∈tripleList 10, (t &&& marks a.val b.val)=marks a.val b.val ∧ p t=true := by
  have da : a.val≠b.val := fun h => distinct (Fin.ext h)
  have check := everyMem (checkedRows a.val a.isLt) (List.mem_range.mpr b.isLt)
  have valid : geometry a.val b.val=true := by simpa [da] using check
  exact placeVerified _ _ _ valid safe atLeast

#print axioms placeVerified
#print axioms checkedRows
#print axioms everyPairCovered
end FleetHelpers.ArbitraryPairCoverTen
