import FourBallSelectors

namespace VegaSingleTransfer
open VegaFourBall

def policies : Array (Nat × V) := #[(3398,0),(3398,3),(1452,11),(1452,12),(3214,0),(5255,11),(3409,3),(2364,12)]

private def schedule : Array (Array Nat) := #[
    #[0,2,5,0,0,0,2,0,4,0,5,3,0],
    #[2,0,0,4,2,6,0,4,0,2,5,3,2],
    #[5,1,0,2,7,2,1,2,0,6,2,4,5],
    #[1,6,2,0,0,0,5,0,2,0,2,7,0],
    #[1,2,7,0,0,0,2,0,4,0,6,3,0],
    #[1,6,6,0,0,0,4,0,3,0,3,7,0],
    #[2,0,0,5,2,4,0,7,0,2,6,3,2],
    #[1,4,5,0,0,0,7,0,3,0,3,4,0],
    #[6,1,0,5,4,2,1,2,0,4,2,7,4],
    #[1,2,6,0,0,0,2,0,4,0,7,3,0],
    #[5,0,0,4,6,2,0,2,0,7,0,0,5],
    #[2,0,0,4,2,5,0,4,0,2,0,0,2],
    #[1,2,6,0,0,0,2,0,4,0,7,3,0]]

def policy (i j : V) : Nat × V := policies[(schedule[i.val]!)[j.val]!]!

def initial (_ : V) : Int := 2
def finalCapacity (i j k : V) : Int :=
  2 + (if k = i then 2 else 0) - (if k = j then 2 else 0)

def selector (p : Nat × V) (c : V → Int) (k : V) : Int :=
  if p.1.testBit k.val then c k
  else if k = p.2 then 13 - sigma (List.finRange 13)
    (fun x => if p.1.testBit x.val then c x else 0)
  else 0

def lowerRow (i j : V) := selector (policy i j) initial
def upperRow (i j : V) := selector (policy i j) (finalCapacity i j)
def cost (x y : V → Int) : Int := sigma edges (fun e => x e.1 * y e.2)

def BoxAndMass (c x : V → Int) : Prop :=
  (∀ k, 0 ≤ x k ∧ x k ≤ c k) ∧ sigma (List.finRange 13) x = 13
instance (c x : V → Int) : Decidable (BoxAndMass c x) := by
  unfold BoxAndMass
  infer_instance

def Verified (i j : V) : Prop :=
  BoxAndMass initial (lowerRow i j) ∧
  BoxAndMass (finalCapacity i j) (upperRow i j) ∧
  cost (lowerRow i j) (lowerRow i j) ≤ 24 ∧
  cost (lowerRow i j) (upperRow i j) ≤ 24 ∧
  cost (upperRow i j) (lowerRow i j) ≤ 24 ∧
  cost (upperRow i j) (upperRow i j) ≤ 24 ∧
  sigma (List.finRange 13) initial = 26 ∧
  sigma (List.finRange 13) (finalCapacity i j) = 26
instance (i j : V) : Decidable (Verified i j) := by
  unfold Verified
  infer_instance

set_option maxRecDepth 100000
set_option maxHeartbeats 0
private theorem check0 : ∀ j : V, Verified 0 j := by decide
private theorem check1 : ∀ j : V, Verified 1 j := by decide
private theorem check2 : ∀ j : V, Verified 2 j := by decide
private theorem check3 : ∀ j : V, Verified 3 j := by decide
private theorem check4 : ∀ j : V, Verified 4 j := by decide
private theorem check5 : ∀ j : V, Verified 5 j := by decide
private theorem check6 : ∀ j : V, Verified 6 j := by decide
private theorem check7 : ∀ j : V, Verified 7 j := by decide
private theorem check8 : ∀ j : V, Verified 8 j := by decide
private theorem check9 : ∀ j : V, Verified 9 j := by decide
private theorem check10 : ∀ j : V, Verified 10 j := by decide
private theorem check11 : ∀ j : V, Verified 11 j := by decide
private theorem check12 : ∀ j : V, Verified 12 j := by decide

/-- All 156 nonconstant coordinate-transfer segments and the 13 constant cases
have integer half-mass selectors with all four ordered energy controls at most 24. -/
theorem all_transfers (i j : V) : Verified i j := by
  revert j
  refine Fin.cases (motive := fun t : Fin 13 => ∀ j : V, Verified t j) check0 (fun k => ?_) i
  refine Fin.cases (motive := fun t : Fin 12 => ∀ j : V, Verified (t.succ) j) check1 (fun k => ?_) k
  refine Fin.cases (motive := fun t : Fin 11 => ∀ j : V, Verified (t.succ.succ) j) check2 (fun k => ?_) k
  refine Fin.cases (motive := fun t : Fin 10 => ∀ j : V, Verified (t.succ.succ.succ) j) check3 (fun k => ?_) k
  refine Fin.cases (motive := fun t : Fin 9 => ∀ j : V, Verified (t.succ.succ.succ.succ) j) check4 (fun k => ?_) k
  refine Fin.cases (motive := fun t : Fin 8 => ∀ j : V, Verified (t.succ.succ.succ.succ.succ) j) check5 (fun k => ?_) k
  refine Fin.cases (motive := fun t : Fin 7 => ∀ j : V, Verified (t.succ.succ.succ.succ.succ.succ) j) check6 (fun k => ?_) k
  refine Fin.cases (motive := fun t : Fin 6 => ∀ j : V, Verified (t.succ.succ.succ.succ.succ.succ.succ) j) check7 (fun k => ?_) k
  refine Fin.cases (motive := fun t : Fin 5 => ∀ j : V, Verified (t.succ.succ.succ.succ.succ.succ.succ.succ) j) check8 (fun k => ?_) k
  refine Fin.cases (motive := fun t : Fin 4 => ∀ j : V, Verified (t.succ.succ.succ.succ.succ.succ.succ.succ.succ) j) check9 (fun k => ?_) k
  refine Fin.cases (motive := fun t : Fin 3 => ∀ j : V, Verified (t.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ) j) check10 (fun k => ?_) k
  refine Fin.cases (motive := fun t : Fin 2 => ∀ j : V, Verified (t.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ) j) check11 (fun k => ?_) k
  exact Fin.cases (motive := fun t : Fin 1 => ∀ j : V, Verified (t.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ) j) check12 (fun k => Fin.elim0 k) k

end VegaSingleTransfer
#print axioms VegaSingleTransfer.all_transfers
