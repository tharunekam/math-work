import PolygonResiduePairs
import SmallRingCatalogue

namespace Erdos132.SmallRingGrade

open Erdos132.PolygonFieldTable Erdos132.PolygonResiduePairs
open Erdos132.SmallRingWitnessData Erdos132.SmallRingCatalogue

def fieldFor : ℕ → FieldData
  | 3 => order3
  | 4 => order4
  | 5 => order5
  | 6 => order6
  | 7 => order7
  | 8 => order8
  | 9 => order9
  | 10 => order10
  | 11 => order11
  | 12 => order12
  | 13 => order13
  | 14 => order14
  | 15 => order15
  | 16 => order16
  | 17 => order17
  | 18 => order18
  | 19 => order19
  | 20 => order20
  | 21 => order21
  | 22 => order22
  | 23 => order23
  | 24 => order24
  | 25 => order25
  | _ => order3

def grade (s : Stratum) : Bool :=
  let f := fieldFor s.n
  (valid f && decide (f.order = 2*s.n)) && s.cases.toList.all (verifies f s.n s.m s.phase)

/-- An exhaustive checked table discharges any particular allowed first
collision. Only the stored finite-spectrum data are hypotheses here. -/
theorem lookup (table : strata.toList.all grade = true)
    {n m p fixed i j : ℕ} (permitted : allowed n m) (hp : p ≤ 1)
    (orientation : fixed=n ∨ fixed=m) (internal : i < fixed/2)
    (cross : j < (n+2-p)/2) :
    ∃ w : Witness, w.fixedOrder=fixed ∧ w.internalIndex=i ∧ w.crossIndex=j ∧
      valid (fieldFor n) = true ∧ (fieldFor n).order=2*n ∧
      verifies (fieldFor n) n m p w = true := by
  obtain ⟨s,hs,hn,hm,phase⟩ := find_family permitted hp
  subst n
  subst m
  subst p
  obtain ⟨w,hw,hf,hi,hj⟩ := find_collision s hs fixed i j orientation internal cross
  have passed := List.all_eq_true.mp table s hs
  simp only [grade,Bool.and_eq_true,decide_eq_true_eq] at passed
  exact ⟨w,hf,hi,hj,passed.1.1,passed.1.2,List.all_eq_true.mp passed.2 w hw⟩

end Erdos132.SmallRingGrade
#print axioms Erdos132.SmallRingGrade.lookup
