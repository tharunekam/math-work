import FleetHelpers.FinsetPhysicalModel
namespace FleetHelpers.FinsetSignedTerminal
open FleetHelpers.MarkedDeletion
open FleetHelpers.SignedPairRestriction
open FleetHelpers.SignedPairIncidence
open FleetHelpers.SignedDegreeSaturation
open FleetHelpers.FinsetPhysicalModel
open Finset

def atPoint {n : Nat} (F : Finset (Finset (Fin n))) (i : Fin n) := F.filter (fun T => i∈T)
def eraseOne {n : Nat} (F : Finset (Finset (Fin n))) (i : Fin n) := F.filter (fun T => i∉T)
def eraseTwo {n : Nat} (F : Finset (Finset (Fin n))) (i j : Fin n) := F.filter (fun T => i∉T ∧ j∉T)
def difference {α : Type} (A B : Finset α) : Int := (A.card:Int)-(B.card:Int)

theorem pointCountFinset {n : Nat} (dict : Coding n) (F : Finset (Finset (Fin n)))
    (u : F.IsUniform 3) (i : Fin n) : pointCount n i.val (mark F)=(atPoint F i).card := by
  have k := filteredCount dict F u (fun T => decide (i∈T))
  simpa [pointCount,atPoint,member] using k

theorem oneCountFinset {n : Nat} (dict : Coding n) (F : Finset (Finset (Fin n)))
    (u : F.IsUniform 3) (i : Fin n) : withoutOne n i.val (mark F)=(eraseOne F i).card := by
  have k := filteredCount dict F u (fun T => !(decide (i∈T)))
  simpa [withoutOne,eraseOne,member] using k

theorem twoCountFinset {n : Nat} (dict : Coding n) (F : Finset (Finset (Fin n)))
    (u : F.IsUniform 3) (i j : Fin n) : withoutTwo n i.val j.val (mark F)=(eraseTwo F i j).card := by
  have k := filteredCount dict F u (fun T => !(decide (i∈T)) && !(decide (j∈T)))
  simpa [withoutTwo,eraseTwo,member,Bool.and_assoc] using k

set_option maxHeartbeats 1000000000
set_option maxRecDepth 100000
theorem coding13 : Coding 13 := fromDiagram (by decide +kernel)

def common : Finset (Fin 13) := {10,11,12}
theorem commonVertices : decode 13 7168=common := by decide +kernel

theorem thirteenPointTerminal (F J : Finset (Finset (Fin 13))) (uniformF : F.IsUniform 3)
    (uniformJ : J.IsUniform 3) (safe : ¬F.ContainsCompleteHypergraph 3 4) (separate : Disjoint F J)
    (mass : difference F J=161)
    (one : ∀ i : Fin 13, difference (eraseOne F i) (eraseOne J i)≤124)
    (two : ∀ i j : Fin 13,i≠j → difference (eraseTwo F i j) (eraseTwo J i j)≤93)
    (a : 38≤difference (atPoint F 0) (atPoint J 0))
    (b : 38≤difference (atPoint F 1) (atPoint J 1))
    (limited : (atPoint J 0).card≤1) (ten : 10≤J.card) (shared : common∈J)
    (x : (atPoint J 10).card≤2) (y : (atPoint J 11).card≤3) (z : (atPoint J 12).card≤3) : False := by
  have edge := uniformCount coding13 F uniformF
  have holes := uniformCount coding13 J uniformJ
  have point (i : Fin 13) : signedPoint 13 i.val (mark F) (mark J)=difference (atPoint F i) (atPoint J i) := by
    rw [signedPoint,pointCountFinset coding13 F uniformF i,pointCountFinset coding13 J uniformJ i] <;> rfl
  have no : common∉F := fun hf => Finset.disjoint_left.mp separate hf shared
  apply fullPhysicalTerminal (mark F) (mark J) (ordinaryFamily coding13 F safe)
  · simpa [signedSize,edge,holes,difference] using mass
  · intro i hi
    let j : Fin 13 := ⟨i,hi⟩
    have k := one j
    have c := oneCountFinset coding13 F uniformF j
    have d := oneCountFinset coding13 J uniformJ j
    change (withoutOne 13 j.val (mark F):Int)-(withoutOne 13 j.val (mark J):Int)≤124
    simpa [c,d,difference] using k
  · intro i j hi hj different
    let a' : Fin 13 := ⟨i,hi⟩
    let b' : Fin 13 := ⟨j,hj⟩
    have k := two a' b' (fun same => different (congrArg Fin.val same))
    have c := twoCountFinset coding13 F uniformF a' b'
    have d := twoCountFinset coding13 J uniformJ a' b'
    change (withoutTwo 13 a'.val b'.val (mark F):Int)-(withoutTwo 13 a'.val b'.val (mark J):Int)≤93
    simpa [c,d,difference] using k
  · exact (point 0).symm ▸ a
  · exact (point 1).symm ▸ b
  · exact (pointCountFinset coding13 J uniformJ (0:Fin 13)).symm ▸ limited
  · exact holes.symm ▸ ten
  · simp [mark,commonVertices,shared]
  · simp [mark,commonVertices,no]
  · exact (pointCountFinset coding13 J uniformJ (10:Fin 13)).symm ▸ x
  · exact (pointCountFinset coding13 J uniformJ (11:Fin 13)).symm ▸ y
  · exact (pointCountFinset coding13 J uniformJ (12:Fin 13)).symm ▸ z

#print axioms pointCountFinset
#print axioms oneCountFinset
#print axioms twoCountFinset
#print axioms coding13
#print axioms thirteenPointTerminal
end FleetHelpers.FinsetSignedTerminal
