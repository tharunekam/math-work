import FleetHelpers.FinsetSignedTerminal
import FleetHelpers.ArbitraryExceptionalPair

namespace FleetHelpers.FinsetExceptionalPair
open Finset
open FleetHelpers.MarkedDeletion
open FleetHelpers.SignedPairRestriction
open FleetHelpers.SignedPairIncidence
open FleetHelpers.SignedDegreeSaturation
open FleetHelpers.ExceptionalDegreeExistence
open FleetHelpers.ArbitraryExceptionalPair
open FleetHelpers.FinsetPhysicalModel
open FleetHelpers.FinsetSignedTerminal

def through {n : Nat} (F : Finset (Finset (Fin n))) (a b : Fin n) := F.filter (fun T => a∈T ∧ b∈T)

theorem throughCount {n : Nat} (dict : Coding n) (F : Finset (Finset (Fin n))) (u : F.IsUniform 3)
    (a b : Fin n) : pairCount n a.val b.val (mark F)=(through F a b).card := by
  have k := filteredCount dict F u (fun T => decide (a∈T) && decide (b∈T))
  simpa [pairCount,through,member,Bool.and_assoc] using k

theorem pointDifference (F J : Finset (Finset (Fin 13))) (u : F.IsUniform 3) (w : J.IsUniform 3)
    (i : Fin 13) : signedPoint 13 i.val (mark F) (mark J)=difference (atPoint F i) (atPoint J i) := by
  rw [signedPoint,pointCountFinset coding13 F u i,pointCountFinset coding13 J w i] <;> rfl

theorem hereditaryBounds (F J : Finset (Finset (Fin 13))) (u : F.IsUniform 3) (w : J.IsUniform 3)
    (mass : difference F J=161)
    (one : ∀ i : Fin 13,difference (eraseOne F i) (eraseOne J i)≤124)
    (two : ∀ i j : Fin 13,i≠j → difference (eraseTwo F i j) (eraseTwo J i j)≤93) :
    Bounds (mark F) (mark J) := by
  refine ⟨?_,?_,?_⟩
  · simpa [signedSize,uniformCount coding13 F u,uniformCount coding13 J w,difference] using mass
  · intro i hi
    let a : Fin 13 := ⟨i,hi⟩
    change (withoutOne 13 a.val (mark F):Int)-(withoutOne 13 a.val (mark J):Int)≤124
    simpa [oneCountFinset coding13 F u a,oneCountFinset coding13 J w a,difference] using one a
  · intro i j hi hj neq
    let a : Fin 13 := ⟨i,hi⟩
    let b : Fin 13 := ⟨j,hj⟩
    change (withoutTwo 13 a.val b.val (mark F):Int)-(withoutTwo 13 a.val b.val (mark J):Int)≤93
    simpa [twoCountFinset coding13 F u a b,twoCountFinset coding13 J w a b,difference] using
      two a b (fun eq => neq (congrArg Fin.val eq))

theorem specialPair (F J : Finset (Finset (Fin 13))) (u : F.IsUniform 3) (w : J.IsUniform 3)
    (mass : difference F J=161)
    (one : ∀ i : Fin 13,difference (eraseOne F i) (eraseOne J i)≤124)
    (two : ∀ i j : Fin 13,i≠j → difference (eraseTwo F i j) (eraseTwo J i j)≤93) :
    ∃ a b : Fin 13,a≠b ∧ difference (atPoint F a) (atPoint J a)=38 ∧
      difference (atPoint F b) (atPoint J b)=38 ∧ difference (through F a b) (through J a b) = -1 := by
  have B := hereditaryBounds F J u w mass one two
  obtain ⟨i,j,hi,hj,neq,di,dj,pair⟩ := negativePair B
  let a : Fin 13 := ⟨i,hi⟩
  let b : Fin 13 := ⟨j,hj⟩
  refine ⟨a,b,fun eq => neq (congrArg Fin.val eq),?_,?_,?_⟩
  · exact (pointDifference F J u w a).symm.trans di
  · exact (pointDifference F J u w b).symm.trans dj
  · change (pairCount 13 a.val b.val (mark F):Int)-(pairCount 13 a.val b.val (mark J):Int) = -1 at pair
    simpa [throughCount coding13 F u a b,throughCount coding13 J w a b,difference] using pair

theorem lightSpecialHasNoCoedge (F J : Finset (Finset (Fin 13))) (u : F.IsUniform 3) (w : J.IsUniform 3)
    (mass : difference F J=161)
    (one : ∀ i : Fin 13,difference (eraseOne F i) (eraseOne J i)≤124)
    (two : ∀ i j : Fin 13,i≠j → difference (eraseTwo F i j) (eraseTwo J i j)≤93)
    (a : Fin 13) (da : difference (atPoint F a) (atPoint J a)=38) (light : (atPoint J a).card≤1) :
    ∃ b : Fin 13,a≠b ∧ ∀ T∈F, a∈T → b∉T := by
  have B := hereditaryBounds F J u w mass one two
  obtain ⟨j,hj,neq,zero⟩ := uncoveredAtLightExceptional B a.val a.isLt
    ((pointDifference F J u w a).trans da) (by simpa [pointCountFinset coding13 J w a] using light)
  let b : Fin 13 := ⟨j,hj⟩
  have empty : through F a b=∅ := Finset.card_eq_zero.mp ((throughCount coding13 F u a b).symm.trans zero)
  refine ⟨b,fun eq => neq (congrArg Fin.val eq),?_⟩
  intro T hT ha hb
  have e : T∈through F a b := mem_filter.mpr ⟨hT,ha,hb⟩
  rw [empty] at e
  exact Finset.notMem_empty T e

#print axioms throughCount
#print axioms hereditaryBounds
#print axioms specialPair
#print axioms lightSpecialHasNoCoedge
end FleetHelpers.FinsetExceptionalPair
