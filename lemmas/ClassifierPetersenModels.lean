import ClassifierPetersenCodes

/-!
# The eighteen split assignments give three models

Every table runs from the canonical model to split coordinates.
The kernel checks injectivity of both tables and each of the three
required incidences in every row.
-/

namespace Cage70.Petersen

open Finset Erdos64Cage35 Cage70.PartialHall Cage70.PetersenMates

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

def canonicalB : Fin 3 → Vector Vertex35 35 :=
  ![#v[3,0,13,17,22,23,5,15,1,10,29,33,2,28,32,16,14,8,31,4,30,26,24,34,12,20,25,11,27,6,7,9,18,19,21],
    #v[6,10,1,0,22,26,27,23,7,20,16,12,32,28,2,3,25,24,17,4,14,29,34,13,5,21,19,15,8,30,18,9,33,31,11],
    #v[6,8,1,17,0,23,29,15,34,10,16,2,24,22,13,11,3,28,26,4,25,30,21,33,9,5,32,31,27,7,18,19,12,20,14]]

def canonicalC : Fin 3 → Vector Vertex35 35 :=
  ![#v[5,10,0,16,3,25,27,1,26,24,19,2,30,34,13,11,29,12,17,28,4,22,32,15,23,14,33,9,8,21,6,20,7,18,31],
    #v[1,7,12,17,0,6,30,29,19,10,34,15,24,2,25,23,3,8,31,33,4,22,28,5,20,26,11,9,27,32,14,21,16,13,18],
    #v[1,10,13,0,21,6,27,8,28,31,20,25,2,33,19,3,14,24,17,7,4,9,32,15,23,34,5,11,22,12,29,26,16,18,30]]

abbrev ModelTest (f : RankMap) (t : Fin 3)
    (P : Vector PointCode 35) (L : Vector LineCode 35) : Prop :=
  (∀ x y, P.get x = P.get y → x = y) ∧
  (∀ x y, L.get x = L.get y → x = y) ∧
  ∀ x, codeInc f (P.get x) (L.get x) = true ∧
    codeInc f (P.get x) (L.get ((canonicalB t).get x)) = true ∧
    codeInc f (P.get x) (L.get ((canonicalC t).get x)) = true

def Present (f : RankMap) : Prop :=
  ∃ t P L, ModelTest f t P L

def applyRanks (sign : Bool) (u : Color → Rank3) : RankMap :=
  fun a x => act sign (u a) x

private abbrev pcCenter (a : Color) : PointCode := .inl a
private abbrev pcLift (a : Color) (r : Rank3) (i : Sheet) : PointCode := .inr (a,r,i)
private abbrev lcCross (k : Fin 10) (i : Sheet) : LineCode := .inl (k,i)
private abbrev lcStar (a : Color) (r : Rank3) : LineCode := .inr (a,r)

theorem present_true_01101 : Present (applyRanks true ![0,1,1,0,1]) := by
  refine ⟨2,
    #v[pcLift 0 0 0, pcLift 1 0 0, pcLift 2 0 0, pcCenter 0, pcLift 0 0 1, pcLift 4 2 0, pcLift 3 1 0,
       pcLift 3 2 0, pcLift 4 1 0, pcCenter 1, pcLift 1 2 1, pcLift 4 0 0, pcLift 3 0 0, pcCenter 2,
       pcLift 2 2 1, pcLift 0 2 0, pcLift 0 1 1, pcLift 0 1 0, pcLift 0 2 1, pcLift 3 1 1, pcLift 4 2 1,
       pcLift 1 0 1, pcLift 2 0 1, pcLift 2 1 0, pcLift 1 2 0, pcCenter 4, pcLift 4 0 1, pcLift 1 1 0,
       pcLift 2 2 0, pcCenter 3, pcLift 3 2 1, pcLift 1 1 1, pcLift 3 0 1, pcLift 2 1 1, pcLift 4 1 1],
    #v[lcStar 0 0, lcCross 9 0, lcCross 0 0, lcStar 0 2, lcCross 4 1, lcStar 4 2, lcCross 4 0,
       lcStar 3 2, lcCross 1 0, lcStar 1 2, lcStar 1 0, lcCross 7 0, lcStar 3 0, lcStar 2 0,
       lcCross 5 1, lcCross 6 0, lcCross 8 1, lcStar 0 1, lcCross 6 1, lcCross 3 1, lcCross 2 1,
       lcCross 9 1, lcStar 2 2, lcCross 2 0, lcCross 8 0, lcStar 4 0, lcCross 7 1, lcCross 3 0,
       lcCross 5 0, lcStar 3 1, lcCross 1 1, lcStar 1 1, lcCross 0 1, lcStar 2 1, lcStar 4 1], ?_⟩
  unfold ModelTest
  decide +kernel

theorem present_true_02220 : Present (applyRanks true ![0,2,2,2,0]) := by
  refine ⟨2,
    #v[pcLift 0 0 0, pcLift 1 0 0, pcLift 2 0 0, pcCenter 0, pcLift 0 0 1, pcLift 3 1 0, pcLift 4 2 0,
       pcLift 4 1 0, pcLift 3 2 0, pcCenter 1, pcLift 1 1 1, pcLift 3 0 0, pcLift 4 0 0, pcCenter 2,
       pcLift 2 1 1, pcLift 0 1 0, pcLift 0 2 1, pcLift 0 2 0, pcLift 0 1 1, pcLift 4 2 1, pcLift 3 1 1,
       pcLift 1 0 1, pcLift 2 0 1, pcLift 2 2 0, pcLift 1 1 0, pcCenter 3, pcLift 3 0 1, pcLift 1 2 0,
       pcLift 2 1 0, pcCenter 4, pcLift 4 1 1, pcLift 1 2 1, pcLift 4 0 1, pcLift 2 2 1, pcLift 3 2 1],
    #v[lcStar 0 0, lcCross 9 0, lcCross 0 0, lcStar 0 1, lcCross 4 1, lcStar 3 1, lcCross 4 0,
       lcStar 4 1, lcCross 1 0, lcStar 1 1, lcStar 1 0, lcCross 8 0, lcStar 4 0, lcStar 2 0,
       lcCross 6 1, lcCross 5 0, lcCross 7 1, lcStar 0 2, lcCross 5 1, lcCross 2 1, lcCross 3 1,
       lcCross 9 1, lcStar 2 1, lcCross 3 0, lcCross 7 0, lcStar 3 0, lcCross 8 1, lcCross 2 0,
       lcCross 6 0, lcStar 4 2, lcCross 1 1, lcStar 1 2, lcCross 0 1, lcStar 2 2, lcStar 3 2], ?_⟩
  unfold ModelTest
  decide +kernel

theorem present_true_20202 : Present (applyRanks true ![2,0,2,0,2]) := by
  refine ⟨2,
    #v[pcLift 0 2 0, pcLift 1 1 0, pcLift 4 0 0, pcCenter 0, pcLift 0 2 1, pcLift 2 1 0, pcLift 3 2 0,
       pcLift 3 1 0, pcLift 2 2 0, pcCenter 1, pcLift 1 2 1, pcLift 2 0 0, pcLift 3 0 0, pcCenter 4,
       pcLift 4 1 1, pcLift 0 0 0, pcLift 0 1 1, pcLift 0 1 0, pcLift 0 0 1, pcLift 3 2 1, pcLift 2 1 1,
       pcLift 1 1 1, pcLift 4 0 1, pcLift 4 2 0, pcLift 1 2 0, pcCenter 2, pcLift 2 0 1, pcLift 1 0 0,
       pcLift 4 1 0, pcCenter 3, pcLift 3 1 1, pcLift 1 0 1, pcLift 3 0 1, pcLift 4 2 1, pcLift 2 2 1],
    #v[lcStar 0 2, lcCross 7 0, lcCross 0 0, lcStar 0 0, lcCross 6 1, lcStar 2 1, lcCross 6 0,
       lcStar 3 1, lcCross 3 0, lcStar 1 2, lcStar 1 1, lcCross 9 0, lcStar 3 0, lcStar 4 0,
       lcCross 5 1, lcCross 4 0, lcCross 8 1, lcStar 0 1, lcCross 4 1, lcCross 1 1, lcCross 2 1,
       lcCross 7 1, lcStar 4 1, lcCross 2 0, lcCross 8 0, lcStar 2 0, lcCross 9 1, lcCross 1 0,
       lcCross 5 0, lcStar 3 2, lcCross 3 1, lcStar 1 0, lcCross 0 1, lcStar 4 2, lcStar 2 2], ?_⟩
  unfold ModelTest
  decide +kernel

theorem present_true_22011 : Present (applyRanks true ![2,2,0,1,1]) := by
  refine ⟨2,
    #v[pcLift 0 2 0, pcLift 1 1 0, pcLift 4 0 0, pcCenter 0, pcLift 0 2 1, pcLift 3 2 0, pcLift 2 1 0,
       pcLift 2 2 0, pcLift 3 1 0, pcCenter 1, pcLift 1 0 1, pcLift 3 0 0, pcLift 2 0 0, pcCenter 4,
       pcLift 4 2 1, pcLift 0 1 0, pcLift 0 0 1, pcLift 0 0 0, pcLift 0 1 1, pcLift 2 1 1, pcLift 3 2 1,
       pcLift 1 1 1, pcLift 4 0 1, pcLift 4 1 0, pcLift 1 0 0, pcCenter 3, pcLift 3 0 1, pcLift 1 2 0,
       pcLift 4 2 0, pcCenter 2, pcLift 2 2 1, pcLift 1 2 1, pcLift 2 0 1, pcLift 4 1 1, pcLift 3 1 1],
    #v[lcStar 0 2, lcCross 7 0, lcCross 0 0, lcStar 0 1, lcCross 6 1, lcStar 3 2, lcCross 6 0,
       lcStar 2 2, lcCross 3 0, lcStar 1 0, lcStar 1 1, lcCross 8 0, lcStar 2 0, lcStar 4 0,
       lcCross 4 1, lcCross 5 0, lcCross 9 1, lcStar 0 0, lcCross 5 1, lcCross 2 1, lcCross 1 1,
       lcCross 7 1, lcStar 4 2, lcCross 1 0, lcCross 9 0, lcStar 3 0, lcCross 8 1, lcCross 2 0,
       lcCross 4 0, lcStar 2 1, lcCross 3 1, lcStar 1 2, lcCross 0 1, lcStar 4 1, lcStar 3 1], ?_⟩
  unfold ModelTest
  decide +kernel

theorem present_true_10110 : Present (applyRanks true ![1,0,1,1,0]) := by
  refine ⟨2,
    #v[pcLift 0 1 0, pcLift 1 2 0, pcLift 3 0 0, pcCenter 0, pcLift 0 1 1, pcLift 2 2 0, pcLift 4 1 0,
       pcLift 4 2 0, pcLift 2 1 0, pcCenter 1, pcLift 1 1 1, pcLift 2 0 0, pcLift 4 0 0, pcCenter 3,
       pcLift 3 2 1, pcLift 0 0 0, pcLift 0 2 1, pcLift 0 2 0, pcLift 0 0 1, pcLift 4 1 1, pcLift 2 2 1,
       pcLift 1 2 1, pcLift 3 0 1, pcLift 3 1 0, pcLift 1 1 0, pcCenter 2, pcLift 2 0 1, pcLift 1 0 0,
       pcLift 3 2 0, pcCenter 4, pcLift 4 2 1, pcLift 1 0 1, pcLift 4 0 1, pcLift 3 1 1, pcLift 2 1 1],
    #v[lcStar 0 1, lcCross 8 0, lcCross 0 0, lcStar 0 0, lcCross 5 1, lcStar 2 2, lcCross 5 0,
       lcStar 4 2, lcCross 2 0, lcStar 1 1, lcStar 1 2, lcCross 9 0, lcStar 4 0, lcStar 3 0,
       lcCross 6 1, lcCross 4 0, lcCross 7 1, lcStar 0 2, lcCross 4 1, lcCross 1 1, lcCross 3 1,
       lcCross 8 1, lcStar 3 2, lcCross 3 0, lcCross 7 0, lcStar 2 0, lcCross 9 1, lcCross 1 0,
       lcCross 6 0, lcStar 4 1, lcCross 2 1, lcStar 1 0, lcCross 0 1, lcStar 3 1, lcStar 2 1], ?_⟩
  unfold ModelTest
  decide +kernel

theorem present_true_11022 : Present (applyRanks true ![1,1,0,2,2]) := by
  refine ⟨2,
    #v[pcLift 0 1 0, pcLift 1 2 0, pcLift 3 0 0, pcCenter 0, pcLift 0 1 1, pcLift 4 1 0, pcLift 2 2 0,
       pcLift 2 1 0, pcLift 4 2 0, pcCenter 1, pcLift 1 0 1, pcLift 4 0 0, pcLift 2 0 0, pcCenter 3,
       pcLift 3 1 1, pcLift 0 2 0, pcLift 0 0 1, pcLift 0 0 0, pcLift 0 2 1, pcLift 2 2 1, pcLift 4 1 1,
       pcLift 1 2 1, pcLift 3 0 1, pcLift 3 2 0, pcLift 1 0 0, pcCenter 4, pcLift 4 0 1, pcLift 1 1 0,
       pcLift 3 1 0, pcCenter 2, pcLift 2 1 1, pcLift 1 1 1, pcLift 2 0 1, pcLift 3 2 1, pcLift 4 2 1],
    #v[lcStar 0 1, lcCross 8 0, lcCross 0 0, lcStar 0 2, lcCross 5 1, lcStar 4 1, lcCross 5 0,
       lcStar 2 1, lcCross 2 0, lcStar 1 0, lcStar 1 2, lcCross 7 0, lcStar 2 0, lcStar 3 0,
       lcCross 4 1, lcCross 6 0, lcCross 9 1, lcStar 0 0, lcCross 6 1, lcCross 3 1, lcCross 1 1,
       lcCross 8 1, lcStar 3 1, lcCross 1 0, lcCross 9 0, lcStar 4 0, lcCross 7 1, lcCross 3 0,
       lcCross 4 0, lcStar 2 2, lcCross 2 1, lcStar 1 1, lcCross 0 1, lcStar 3 2, lcStar 4 2], ?_⟩
  unfold ModelTest
  decide +kernel

theorem present_false_02222 : Present (applyRanks false ![0,2,2,2,2]) := by
  refine ⟨1,
    #v[pcLift 1 1 1, pcLift 2 2 1, pcLift 3 1 1, pcCenter 1, pcLift 1 2 0, pcLift 4 0 1, pcLift 0 2 1,
       pcLift 0 1 1, pcLift 4 1 1, pcCenter 2, pcLift 2 0 0, pcLift 4 2 1, pcLift 0 0 1, pcCenter 3,
       pcLift 3 2 0, pcLift 1 2 1, pcLift 1 0 0, pcLift 1 0 1, pcLift 1 1 0, pcLift 4 2 0, pcLift 2 1 0,
       pcLift 0 1 0, pcLift 3 0 0, pcLift 3 0 1, pcLift 2 0 1, pcLift 4 1 0, pcCenter 4, pcLift 2 1 1,
       pcLift 3 2 1, pcCenter 0, pcLift 0 2 0, pcLift 2 2 0, pcLift 0 0 0, pcLift 3 1 0, pcLift 4 0 0],
    #v[lcStar 1 2, lcCross 3 1, lcStar 3 2, lcStar 1 0, lcCross 2 0, lcCross 0 1, lcCross 7 1,
       lcCross 5 1, lcCross 1 1, lcStar 2 2, lcStar 2 0, lcStar 4 0, lcCross 4 1, lcStar 3 1,
       lcCross 6 0, lcCross 2 1, lcCross 9 0, lcStar 1 1, lcCross 7 0, lcStar 4 2, lcStar 2 1,
       lcCross 5 0, lcCross 8 0, lcCross 8 1, lcCross 9 1, lcCross 1 0, lcStar 4 1, lcCross 6 1,
       lcStar 3 0, lcStar 0 1, lcStar 0 2, lcCross 3 0, lcStar 0 0, lcCross 4 0, lcCross 0 0], ?_⟩
  unfold ModelTest
  decide +kernel

theorem present_false_01111 : Present (applyRanks false ![0,1,1,1,1]) := by
  refine ⟨1,
    #v[pcLift 1 1 0, pcLift 2 2 0, pcLift 3 1 0, pcCenter 1, pcLift 1 2 1, pcLift 4 0 0, pcLift 0 2 0,
       pcLift 0 1 0, pcLift 4 1 0, pcCenter 2, pcLift 2 0 1, pcLift 4 2 0, pcLift 0 0 0, pcCenter 3,
       pcLift 3 2 1, pcLift 1 2 0, pcLift 1 0 1, pcLift 1 0 0, pcLift 1 1 1, pcLift 4 2 1, pcLift 2 1 1,
       pcLift 0 1 1, pcLift 3 0 1, pcLift 3 0 0, pcLift 2 0 0, pcLift 4 1 1, pcCenter 4, pcLift 2 1 0,
       pcLift 3 2 0, pcCenter 0, pcLift 0 2 1, pcLift 2 2 1, pcLift 0 0 1, pcLift 3 1 1, pcLift 4 0 1],
    #v[lcStar 1 1, lcCross 3 0, lcStar 3 1, lcStar 1 2, lcCross 2 1, lcCross 0 0, lcCross 7 0,
       lcCross 5 0, lcCross 1 0, lcStar 2 1, lcStar 2 2, lcStar 4 2, lcCross 4 0, lcStar 3 0,
       lcCross 6 1, lcCross 2 0, lcCross 9 1, lcStar 1 0, lcCross 7 1, lcStar 4 1, lcStar 2 0,
       lcCross 5 1, lcCross 8 1, lcCross 8 0, lcCross 9 0, lcCross 1 1, lcStar 4 0, lcCross 6 0,
       lcStar 3 2, lcStar 0 1, lcStar 0 2, lcCross 3 1, lcStar 0 0, lcCross 4 1, lcCross 0 1], ?_⟩
  unfold ModelTest
  decide +kernel

theorem present_false_10111 : Present (applyRanks false ![1,0,1,1,1]) := by
  refine ⟨1,
    #v[pcLift 0 2 1, pcLift 2 1 1, pcLift 3 2 1, pcCenter 0, pcLift 0 1 0, pcLift 4 0 1, pcLift 1 1 1,
       pcLift 1 2 1, pcLift 4 2 1, pcCenter 2, pcLift 2 0 0, pcLift 4 1 1, pcLift 1 0 1, pcCenter 3,
       pcLift 3 1 0, pcLift 0 1 1, pcLift 0 0 0, pcLift 0 0 1, pcLift 0 2 0, pcLift 4 1 0, pcLift 2 2 0,
       pcLift 1 2 0, pcLift 3 0 0, pcLift 3 0 1, pcLift 2 0 1, pcLift 4 2 0, pcCenter 4, pcLift 2 2 1,
       pcLift 3 1 1, pcCenter 1, pcLift 1 1 0, pcLift 2 1 0, pcLift 1 0 0, pcLift 3 2 0, pcLift 4 0 0],
    #v[lcStar 0 1, lcCross 6 1, lcStar 3 1, lcStar 0 0, lcCross 5 0, lcCross 0 1, lcCross 7 1,
       lcCross 2 1, lcCross 4 1, lcStar 2 1, lcStar 2 0, lcStar 4 0, lcCross 1 1, lcStar 3 2,
       lcCross 3 0, lcCross 5 1, lcCross 9 0, lcStar 0 2, lcCross 7 0, lcStar 4 1, lcStar 2 2,
       lcCross 2 0, lcCross 8 0, lcCross 8 1, lcCross 9 1, lcCross 4 0, lcStar 4 2, lcCross 3 1,
       lcStar 3 0, lcStar 1 2, lcStar 1 1, lcCross 6 0, lcStar 1 0, lcCross 1 0, lcCross 0 0], ?_⟩
  unfold ModelTest
  decide +kernel

theorem present_false_11011 : Present (applyRanks false ![1,1,0,1,1]) := by
  refine ⟨1,
    #v[pcLift 0 1 0, pcLift 1 2 0, pcLift 3 0 0, pcCenter 0, pcLift 0 2 1, pcLift 4 1 0, pcLift 2 2 0,
       pcLift 2 1 0, pcLift 4 2 0, pcCenter 1, pcLift 1 0 1, pcLift 4 0 0, pcLift 2 0 0, pcCenter 3,
       pcLift 3 1 1, pcLift 0 2 0, pcLift 0 0 1, pcLift 0 0 0, pcLift 0 1 1, pcLift 4 0 1, pcLift 1 1 1,
       pcLift 2 1 1, pcLift 3 2 1, pcLift 3 2 0, pcLift 1 0 0, pcLift 4 2 1, pcCenter 4, pcLift 1 1 0,
       pcLift 3 1 0, pcCenter 2, pcLift 2 2 1, pcLift 1 2 1, pcLift 2 0 1, pcLift 3 0 1, pcLift 4 1 1],
    #v[lcStar 0 1, lcCross 8 0, lcStar 3 0, lcStar 0 2, lcCross 7 1, lcCross 1 0, lcCross 5 0,
       lcCross 2 0, lcCross 4 0, lcStar 1 1, lcStar 1 2, lcStar 4 0, lcCross 0 0, lcStar 3 2,
       lcCross 3 1, lcCross 7 0, lcCross 9 1, lcStar 0 0, lcCross 5 1, lcStar 4 2, lcStar 1 0,
       lcCross 2 1, lcCross 6 1, lcCross 6 0, lcCross 9 0, lcCross 4 1, lcStar 4 1, lcCross 3 0,
       lcStar 3 1, lcStar 2 1, lcStar 2 2, lcCross 8 1, lcStar 2 0, lcCross 0 1, lcCross 1 1], ?_⟩
  unfold ModelTest
  decide +kernel

theorem present_false_11101 : Present (applyRanks false ![1,1,1,0,1]) := by
  refine ⟨1,
    #v[pcLift 0 0 1, pcLift 1 0 1, pcLift 2 0 1, pcCenter 0, pcLift 0 2 0, pcLift 4 2 1, pcLift 3 1 1,
       pcLift 3 2 1, pcLift 4 1 1, pcCenter 1, pcLift 1 2 0, pcLift 4 0 1, pcLift 3 0 1, pcCenter 2,
       pcLift 2 2 0, pcLift 0 2 1, pcLift 0 1 0, pcLift 0 1 1, pcLift 0 0 0, pcLift 4 0 0, pcLift 1 1 0,
       pcLift 3 2 0, pcLift 2 1 0, pcLift 2 1 1, pcLift 1 2 1, pcLift 4 1 0, pcCenter 4, pcLift 1 1 1,
       pcLift 2 2 1, pcCenter 3, pcLift 3 1 0, pcLift 1 0 0, pcLift 3 0 0, pcLift 2 0 0, pcLift 4 2 0],
    #v[lcStar 0 2, lcCross 9 1, lcStar 2 2, lcStar 0 1, lcCross 7 0, lcCross 2 1, lcCross 4 1,
       lcCross 1 1, lcCross 5 1, lcStar 1 0, lcStar 1 2, lcStar 4 2, lcCross 0 1, lcStar 2 0,
       lcCross 3 0, lcCross 7 1, lcCross 8 0, lcStar 0 0, lcCross 4 0, lcStar 4 0, lcStar 1 1,
       lcCross 1 0, lcCross 6 0, lcCross 6 1, lcCross 8 1, lcCross 5 0, lcStar 4 1, lcCross 3 1,
       lcStar 2 1, lcStar 3 2, lcStar 3 1, lcCross 9 0, lcStar 3 0, lcCross 0 0, lcCross 2 0], ?_⟩
  unfold ModelTest
  decide +kernel

theorem present_false_11110 : Present (applyRanks false ![1,1,1,1,0]) := by
  refine ⟨1,
    #v[pcLift 0 0 0, pcLift 1 0 0, pcLift 2 0 0, pcCenter 0, pcLift 0 1 1, pcLift 3 1 0, pcLift 4 2 0,
       pcLift 4 1 0, pcLift 3 2 0, pcCenter 1, pcLift 1 1 1, pcLift 3 0 0, pcLift 4 0 0, pcCenter 2,
       pcLift 2 1 1, pcLift 0 1 0, pcLift 0 2 1, pcLift 0 2 0, pcLift 0 0 1, pcLift 3 0 1, pcLift 1 2 1,
       pcLift 4 1 1, pcLift 2 2 1, pcLift 2 2 0, pcLift 1 1 0, pcLift 3 2 1, pcCenter 3, pcLift 1 2 0,
       pcLift 2 1 0, pcCenter 4, pcLift 4 2 1, pcLift 1 0 1, pcLift 4 0 1, pcLift 2 0 1, pcLift 3 1 1],
    #v[lcStar 0 0, lcCross 9 0, lcStar 2 0, lcStar 0 1, lcCross 8 1, lcCross 3 0, lcCross 4 0,
       lcCross 1 0, lcCross 6 0, lcStar 1 2, lcStar 1 0, lcStar 3 0, lcCross 0 0, lcStar 2 2,
       lcCross 2 1, lcCross 8 0, lcCross 7 1, lcStar 0 2, lcCross 4 1, lcStar 3 2, lcStar 1 1,
       lcCross 1 1, lcCross 5 1, lcCross 5 0, lcCross 7 0, lcCross 6 1, lcStar 3 1, lcCross 2 0,
       lcStar 2 1, lcStar 4 1, lcStar 4 2, lcCross 9 1, lcStar 4 0, lcCross 0 1, lcCross 3 1], ?_⟩
  unfold ModelTest
  decide +kernel

theorem present_false_11111 : Present (applyRanks false ![1,1,1,1,1]) := by
  refine ⟨0,
    #v[pcLift 0 0 0, pcLift 1 0 0, pcLift 2 0 0, pcCenter 0, pcLift 0 1 1, pcLift 3 1 0, pcLift 4 2 0,
       pcLift 4 1 0, pcLift 3 2 0, pcCenter 1, pcLift 1 1 1, pcLift 3 0 0, pcLift 4 0 0, pcCenter 2,
       pcLift 2 1 1, pcLift 0 1 0, pcLift 0 2 1, pcLift 0 2 0, pcLift 0 0 1, pcLift 2 2 1, pcLift 4 1 1,
       pcLift 3 0 1, pcLift 1 2 1, pcLift 2 2 0, pcLift 1 1 0, pcLift 3 2 1, pcCenter 3, pcLift 1 2 0,
       pcLift 2 1 0, pcLift 4 0 1, pcCenter 4, pcLift 1 0 1, pcLift 4 2 1, pcLift 3 1 1, pcLift 2 0 1],
    #v[lcCross 9 0, lcCross 1 0, lcCross 0 0, lcStar 0 0, lcCross 5 1, lcCross 4 0, lcStar 4 2,
       lcStar 4 1, lcCross 6 0, lcStar 1 2, lcStar 1 0, lcCross 8 0, lcCross 7 0, lcStar 2 0,
       lcCross 6 1, lcCross 5 0, lcStar 0 1, lcStar 0 2, lcCross 4 1, lcCross 3 1, lcCross 1 1,
       lcCross 0 1, lcCross 8 1, lcCross 3 0, lcStar 1 1, lcStar 3 1, lcStar 3 2, lcCross 2 0,
       lcStar 2 1, lcCross 7 1, lcStar 4 0, lcCross 9 1, lcCross 2 1, lcStar 3 0, lcStar 2 2], ?_⟩
  unfold ModelTest
  decide +kernel

theorem present_false_20222 : Present (applyRanks false ![2,0,2,2,2]) := by
  refine ⟨1,
    #v[pcLift 0 2 0, pcLift 2 1 0, pcLift 3 2 0, pcCenter 0, pcLift 0 1 1, pcLift 4 0 0, pcLift 1 1 0,
       pcLift 1 2 0, pcLift 4 2 0, pcCenter 2, pcLift 2 0 1, pcLift 4 1 0, pcLift 1 0 0, pcCenter 3,
       pcLift 3 1 1, pcLift 0 1 0, pcLift 0 0 1, pcLift 0 0 0, pcLift 0 2 1, pcLift 4 1 1, pcLift 2 2 1,
       pcLift 1 2 1, pcLift 3 0 1, pcLift 3 0 0, pcLift 2 0 0, pcLift 4 2 1, pcCenter 4, pcLift 2 2 0,
       pcLift 3 1 0, pcCenter 1, pcLift 1 1 1, pcLift 2 1 1, pcLift 1 0 1, pcLift 3 2 1, pcLift 4 0 1],
    #v[lcStar 0 2, lcCross 6 0, lcStar 3 2, lcStar 0 1, lcCross 5 1, lcCross 0 0, lcCross 7 0,
       lcCross 2 0, lcCross 4 0, lcStar 2 2, lcStar 2 1, lcStar 4 1, lcCross 1 0, lcStar 3 0,
       lcCross 3 1, lcCross 5 0, lcCross 9 1, lcStar 0 0, lcCross 7 1, lcStar 4 2, lcStar 2 0,
       lcCross 2 1, lcCross 8 1, lcCross 8 0, lcCross 9 0, lcCross 4 1, lcStar 4 0, lcCross 3 0,
       lcStar 3 1, lcStar 1 2, lcStar 1 1, lcCross 6 1, lcStar 1 0, lcCross 1 1, lcCross 0 1], ?_⟩
  unfold ModelTest
  decide +kernel

theorem present_false_22022 : Present (applyRanks false ![2,2,0,2,2]) := by
  refine ⟨1,
    #v[pcLift 0 1 1, pcLift 1 2 1, pcLift 3 0 1, pcCenter 0, pcLift 0 2 0, pcLift 4 1 1, pcLift 2 2 1,
       pcLift 2 1 1, pcLift 4 2 1, pcCenter 1, pcLift 1 0 0, pcLift 4 0 1, pcLift 2 0 1, pcCenter 3,
       pcLift 3 1 0, pcLift 0 2 1, pcLift 0 0 0, pcLift 0 0 1, pcLift 0 1 0, pcLift 4 0 0, pcLift 1 1 0,
       pcLift 2 1 0, pcLift 3 2 0, pcLift 3 2 1, pcLift 1 0 1, pcLift 4 2 0, pcCenter 4, pcLift 1 1 1,
       pcLift 3 1 1, pcCenter 2, pcLift 2 2 0, pcLift 1 2 0, pcLift 2 0 0, pcLift 3 0 0, pcLift 4 1 0],
    #v[lcStar 0 2, lcCross 8 1, lcStar 3 1, lcStar 0 0, lcCross 7 0, lcCross 1 1, lcCross 5 1,
       lcCross 2 1, lcCross 4 1, lcStar 1 2, lcStar 1 0, lcStar 4 1, lcCross 0 1, lcStar 3 0,
       lcCross 3 0, lcCross 7 1, lcCross 9 0, lcStar 0 1, lcCross 5 0, lcStar 4 0, lcStar 1 1,
       lcCross 2 0, lcCross 6 0, lcCross 6 1, lcCross 9 1, lcCross 4 0, lcStar 4 2, lcCross 3 1,
       lcStar 3 2, lcStar 2 1, lcStar 2 2, lcCross 8 0, lcStar 2 0, lcCross 0 0, lcCross 1 0], ?_⟩
  unfold ModelTest
  decide +kernel

theorem present_false_22202 : Present (applyRanks false ![2,2,2,0,2]) := by
  refine ⟨1,
    #v[pcLift 0 0 0, pcLift 1 0 0, pcLift 2 0 0, pcCenter 0, pcLift 0 2 1, pcLift 4 2 0, pcLift 3 1 0,
       pcLift 3 2 0, pcLift 4 1 0, pcCenter 1, pcLift 1 2 1, pcLift 4 0 0, pcLift 3 0 0, pcCenter 2,
       pcLift 2 2 1, pcLift 0 2 0, pcLift 0 1 1, pcLift 0 1 0, pcLift 0 0 1, pcLift 4 0 1, pcLift 1 1 1,
       pcLift 3 2 1, pcLift 2 1 1, pcLift 2 1 0, pcLift 1 2 0, pcLift 4 1 1, pcCenter 4, pcLift 1 1 0,
       pcLift 2 2 0, pcCenter 3, pcLift 3 1 1, pcLift 1 0 1, pcLift 3 0 1, pcLift 2 0 1, pcLift 4 2 1],
    #v[lcStar 0 0, lcCross 9 0, lcStar 2 0, lcStar 0 2, lcCross 7 1, lcCross 2 0, lcCross 4 0,
       lcCross 1 0, lcCross 5 0, lcStar 1 1, lcStar 1 0, lcStar 4 0, lcCross 0 0, lcStar 2 1,
       lcCross 3 1, lcCross 7 0, lcCross 8 1, lcStar 0 1, lcCross 4 1, lcStar 4 1, lcStar 1 2,
       lcCross 1 1, lcCross 6 1, lcCross 6 0, lcCross 8 0, lcCross 5 1, lcStar 4 2, lcCross 3 0,
       lcStar 2 2, lcStar 3 2, lcStar 3 1, lcCross 9 1, lcStar 3 0, lcCross 0 1, lcCross 2 1], ?_⟩
  unfold ModelTest
  decide +kernel

theorem present_false_22220 : Present (applyRanks false ![2,2,2,2,0]) := by
  refine ⟨1,
    #v[pcLift 0 0 1, pcLift 1 0 1, pcLift 2 0 1, pcCenter 0, pcLift 0 1 0, pcLift 3 1 1, pcLift 4 2 1,
       pcLift 4 1 1, pcLift 3 2 1, pcCenter 1, pcLift 1 1 0, pcLift 3 0 1, pcLift 4 0 1, pcCenter 2,
       pcLift 2 1 0, pcLift 0 1 1, pcLift 0 2 0, pcLift 0 2 1, pcLift 0 0 0, pcLift 3 0 0, pcLift 1 2 0,
       pcLift 4 1 0, pcLift 2 2 0, pcLift 2 2 1, pcLift 1 1 1, pcLift 3 2 0, pcCenter 3, pcLift 1 2 1,
       pcLift 2 1 1, pcCenter 4, pcLift 4 2 0, pcLift 1 0 0, pcLift 4 0 0, pcLift 2 0 0, pcLift 3 1 0],
    #v[lcStar 0 1, lcCross 9 1, lcStar 2 1, lcStar 0 2, lcCross 8 0, lcCross 3 1, lcCross 4 1,
       lcCross 1 1, lcCross 6 1, lcStar 1 0, lcStar 1 1, lcStar 3 1, lcCross 0 1, lcStar 2 0,
       lcCross 2 0, lcCross 8 1, lcCross 7 0, lcStar 0 0, lcCross 4 0, lcStar 3 0, lcStar 1 2,
       lcCross 1 0, lcCross 5 0, lcCross 5 1, lcCross 7 1, lcCross 6 0, lcStar 3 2, lcCross 2 1,
       lcStar 2 2, lcStar 4 1, lcStar 4 2, lcCross 9 0, lcStar 4 0, lcCross 0 0, lcCross 3 0], ?_⟩
  unfold ModelTest
  decide +kernel

theorem present_false_22222 : Present (applyRanks false ![2,2,2,2,2]) := by
  refine ⟨0,
    #v[pcLift 0 0 1, pcLift 1 0 1, pcLift 2 0 1, pcCenter 0, pcLift 0 1 0, pcLift 3 1 1, pcLift 4 2 1,
       pcLift 4 1 1, pcLift 3 2 1, pcCenter 1, pcLift 1 1 0, pcLift 3 0 1, pcLift 4 0 1, pcCenter 2,
       pcLift 2 1 0, pcLift 0 1 1, pcLift 0 2 0, pcLift 0 2 1, pcLift 0 0 0, pcLift 2 2 0, pcLift 4 1 0,
       pcLift 3 0 0, pcLift 1 2 0, pcLift 2 2 1, pcLift 1 1 1, pcLift 3 2 0, pcCenter 3, pcLift 1 2 1,
       pcLift 2 1 1, pcLift 4 0 0, pcCenter 4, pcLift 1 0 0, pcLift 4 2 0, pcLift 3 1 0, pcLift 2 0 0],
    #v[lcCross 9 1, lcCross 1 1, lcCross 0 1, lcStar 0 1, lcCross 5 0, lcCross 4 1, lcStar 4 0,
       lcStar 4 2, lcCross 6 1, lcStar 1 0, lcStar 1 1, lcCross 8 1, lcCross 7 1, lcStar 2 1,
       lcCross 6 0, lcCross 5 1, lcStar 0 2, lcStar 0 0, lcCross 4 0, lcCross 3 0, lcCross 1 0,
       lcCross 0 0, lcCross 8 0, lcCross 3 1, lcStar 1 2, lcStar 3 2, lcStar 3 0, lcCross 2 1,
       lcStar 2 2, lcCross 7 0, lcStar 4 1, lcCross 9 0, lcCross 2 0, lcStar 3 1, lcStar 2 0], ?_⟩
  unfold ModelTest
  decide +kernel

theorem all_tables (sign : Bool) (a b c d e : Rank3)
    (h : [a,b,c,d,e] ∈ assignments sign) :
    Present (applyRanks sign ![a,b,c,d,e]) := by
  cases sign
  · simp only [assignments, Bool.false_eq_true, if_false, List.mem_cons,
      List.not_mem_nil, or_false] at h
    rcases h with eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq
    · cases eq
      exact present_false_02222
    · cases eq
      exact present_false_01111
    · cases eq
      exact present_false_10111
    · cases eq
      exact present_false_11011
    · cases eq
      exact present_false_11101
    · cases eq
      exact present_false_11110
    · cases eq
      exact present_false_11111
    · cases eq
      exact present_false_20222
    · cases eq
      exact present_false_22022
    · cases eq
      exact present_false_22202
    · cases eq
      exact present_false_22220
    · cases eq
      exact present_false_22222
  · simp only [assignments, if_true, List.mem_cons,
      List.not_mem_nil, or_false] at h
    rcases h with eq | eq | eq | eq | eq | eq
    · cases eq
      exact present_true_01101
    · cases eq
      exact present_true_02220
    · cases eq
      exact present_true_20202
    · cases eq
      exact present_true_22011
    · cases eq
      exact present_true_10110
    · cases eq
      exact present_true_11022

theorem table_for (sign : Bool) (u : Color → Rank3)
    (h : [u 0, u 1, u 2, u 3, u 4] ∈ assignments sign) :
    Present (applyRanks sign u) := by
  have eq : ![u 0, u 1, u 2, u 3, u 4] = u := by
    funext a
    fin_cases a <;> rfl
  have test := all_tables sign _ _ _ _ _ h
  rw [eq] at test
  exact test

theorem supports_of_table {R : Matrix35} {c : Chart} {p : LiftMap} {l : SectionMap}
    {z : StarMap} {f : RankMap} {v : VoltageMap} (hp : Coordinates R c l v p)
    (hv : SplitAt c v) (hz : Stars R c p f z)
    (pi : Function.Injective (decodePoint c p)) (li : Function.Injective (decodeLine c l z))
    (ht : Present f) : Supports canonicalB canonicalC R := by
  obtain ⟨t, P, L, ip, il, edges⟩ := ht
  let u : Vertex35 → Vertex35 := fun x => decodePoint c p (P.get x)
  let w : Vertex35 → Vertex35 := fun y => decodeLine c l z (L.get y)
  have iu : Function.Injective u := fun x y he => ip x y (pi he)
  have iw : Function.Injective w := fun x y he => il x y (li he)
  refine ⟨t, false, Equiv.ofBijective u (Finite.injective_iff_bijective.mp iu),
    Equiv.ofBijective w (Finite.injective_iff_bijective.mp iw), ?_⟩
  intro x y xy
  change R (decodePoint c p (P.get x)) (decodeLine c l z (L.get y)) = true
  apply code_sound hp hv hz
  rcases xy with rfl | rfl | rfl
  · exact (edges _).1
  · exact (edges _).2.1
  · exact (edges _).2.2

end Cage70.Petersen

#print axioms Cage70.Petersen.all_tables
#print axioms Cage70.Petersen.table_for
#print axioms Cage70.Petersen.supports_of_table
