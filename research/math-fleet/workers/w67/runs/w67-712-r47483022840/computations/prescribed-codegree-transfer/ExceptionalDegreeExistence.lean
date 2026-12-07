prelude
import FleetHelpers.SignedDegreeSaturation

namespace FleetHelpers.ExceptionalDegreeExistence
open FleetHelpers.MarkedCore
open FleetHelpers.MarkedDeletion
open FleetHelpers.RootRestriction
open FleetHelpers.SignedPairRestriction
open FleetHelpers.SignedPairIncidence
open FleetHelpers.SignedDegreeSaturation

def single (c i : Nat) := if i=c then 39 else 37
def pairUpper (c i : Nat) := if i=c then 8 else 6
def firstUpper (c i : Nat) := if i=c then 38 else 37

structure Bounds (p h : Nat → Bool) : Prop where
  mass : signedSize 13 p h=161
  one : ∀ i,i<13 → signedOne 13 i p h≤124
  two : ∀ i j,i<13 → j<13 → i≠j → signedTwo 13 i j p h≤93

set_option maxHeartbeats 10000000
set_option maxRecDepth 30000

theorem geometry : every (fun c => (sumBy (single c) (List.range 13)==483) &&
    (sumBy (firstUpper c) (List.range 13)==482) &&
    ((others 13 c).length==12) &&
    every (fun i => sumBy (pairUpper c) (others 13 i)==74) (others 13 c)) (List.range 13)=true := by
  decide +kernel

private theorem dataAt (c : Nat) (hc : c<13) :
    sumBy (single c) (List.range 13)=483 ∧ sumBy (firstUpper c) (List.range 13)=482 ∧
    (others 13 c).length=12 ∧
    every (fun i => sumBy (pairUpper c) (others 13 i)==74) (others 13 c)=true := by
  simpa [and_assoc] using everyMem geometry (List.mem_range.mpr hc)

theorem minimumDegree {p h : Nat → Bool} (b : Bounds p h) (i : Nat) (hi : i<13) :
    37≤signedPoint 13 i p h := by
  have m := b.mass
  have a := b.one i hi
  have r := signedPartition 13 i p h
  omega

theorem maximumDegree {p h : Nat → Bool} (b : Bounds p h) (c : Nat) (hc : c<13) :
    signedPoint 13 c p h≤38 := by
  apply Classical.byContradiction
  intro nh
  have heavy : 39≤signedPoint 13 c p h := by omega
  have g := dataAt c hc
  have dom (i : Nat) (hi : i∈List.range 13) : pointCount 13 i h+single c i≤pointCount 13 i p := by
    have minI := minimumDegree b i (List.mem_range.mp hi)
    unfold signedPoint at heavy minI
    by_cases eq : i=c
    · subst i; simp [single]; omega
    · simp [single,eq]; omega
  have xp := vertexSum 13 p vertexThirteen
  have xh := vertexSum 13 h vertexThirteen
  have mass := b.mass
  unfold signedSize at mass
  have same : sumBy (fun i => pointCount 13 i h+single c i) (List.range 13) =
      sumBy (fun i => pointCount 13 i p) (List.range 13) := by rw [splitSum,g.1]; omega
  have degree (i : Nat) (hi : i<13) : signedPoint 13 i p h=single c i := by
    have e := tightEntries _ _ _ dom same (List.mem_range.mpr hi)
    unfold signedPoint
    omega
  have cross (i : Nat) (hi : i∈others 13 c) : pairCount 13 c i p=pairCount 13 c i h+8 := by
    have ir : i∈List.range 13 ∧ i≠c := by simpa [others] using hi
    have di := degree i (List.mem_range.mp ir.1)
    simp [single,ir.2] at di
    have bound (j : Nat) (hj : j∈others 13 i) :
        pairCount 13 i j p≤pairCount 13 i j h+pairUpper c j := by
      have jr : j∈List.range 13 ∧ j≠i := by simpa [others] using hj
      have q := b.two i j (List.mem_range.mp ir.1) (List.mem_range.mp jr.1) (Ne.symm jr.2)
      have id := physicalInclusionExclusion 13 i j p h
      have dj := degree j (List.mem_range.mp jr.1)
      have sig := b.mass
      unfold signedPair at id
      by_cases eq : j=c <;> simp [single,eq] at dj <;> simp [pairUpper,eq] <;> omega
    have geom := everyMem allThirteen ir.1
    have pi := pairsSum 13 i p geom
    have ji := pairsSum 13 i h geom
    have row : sumBy (pairUpper c) (others 13 i)=74 := by simpa using everyMem g.2.2.2 hi
    have eq : sumBy (fun j => pairCount 13 i j p) (others 13 i) =
        sumBy (fun j => pairCount 13 i j h+pairUpper c j) (others 13 i) := by
      rw [splitSum,row]
      unfold signedPoint at di
      omega
    have rc : c∈others 13 i := by simp [others,hc,Ne.symm ir.2]
    have v := tightEntries _ _ _ bound eq rc
    rw [swapPair 13 c i p,swapPair 13 c i h]
    simpa [pairUpper] using v
  have cg := everyMem allThirteen (List.mem_range.mpr hc)
  have cp := pairsSum 13 c p cg
  have ch := pairsSum 13 c h cg
  have diff : sumBy (fun i => pairCount 13 c i p) (others 13 c) =
    sumBy (fun i => pairCount 13 c i h) (others 13 c)+96 := by
    rw [sumEqual _ _ _ cross,splitSum,constantSum,g.2.2.1]
  have dc := degree c hc
  simp [single,signedPoint] at dc
  omega

private theorem monotone (xs : List Nat) (f g : Nat → Nat) (order : ∀ i∈xs, f i≤g i) :
    sumBy f xs≤sumBy g xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons i xs ih =>
    exact Nat.add_le_add (order i (by simp)) (ih (fun j hj => order j (List.mem_cons_of_mem i hj)))

theorem secondExceptional {p h : Nat → Bool} (b : Bounds p h) (c : Nat) (hc : c<13) :
    ∃ j, j<13 ∧ j≠c ∧ signedPoint 13 j p h=38 := by
  apply Classical.byContradiction
  intro nh
  have absent (i : Nat) (hi : i<13) (unequal : i≠c) : signedPoint 13 i p h≠38 := fun u => nh ⟨i,hi,unequal,u⟩
  have upper (i : Nat) (hi : i∈List.range 13) : pointCount 13 i p≤pointCount 13 i h+firstUpper c i := by
    have ic := List.mem_range.mp hi
    have v := maximumDegree b i ic
    by_cases e : i=c
    · subst i; simp [firstUpper]; unfold signedPoint at v; omega
    · have neq := absent i ic e
      unfold signedPoint at v neq
      simp [firstUpper,e]; omega
  have one := monotone _ _ _ upper
  rw [splitSum,(dataAt c hc).2.1] at one
  have xp := vertexSum 13 p vertexThirteen
  have xh := vertexSum 13 h vertexThirteen
  have score := b.mass
  unfold signedSize at score
  omega

theorem twoExceptional {p h : Nat → Bool} (b : Bounds p h) :
    ∃ a b', a<13 ∧ b'<13 ∧ a≠b' ∧ signedPoint 13 a p h=38 ∧ signedPoint 13 b' p h=38 := by
  obtain ⟨a,ha,_,da⟩ := secondExceptional b 0 (by decide)
  obtain ⟨v,hv,hva,dv⟩ := secondExceptional b a ha
  exact ⟨a,v,ha,hv,Ne.symm hva,da,dv⟩

#print axioms minimumDegree
#print axioms maximumDegree
#print axioms secondExceptional
#print axioms twoExceptional
end FleetHelpers.ExceptionalDegreeExistence
