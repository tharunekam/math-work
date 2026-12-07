import Mutual21Multiplicity
import CrossingPrice00
import CrossingPrice01
import CrossingPrice02
import CrossingPrice03
import CrossingPrice04
import CrossingPrice05
import CrossingPrice06
import CrossingPrice07
import CrossingPrice08
import CrossingPrice09
import CrossingPrice10
import CrossingPrice11
import CrossingPrice12
import CrossingPrice13
import CrossingPrice14
import CrossingPrice15
import CrossingPrice16
import CrossingPrice17
import CrossingPrice18
import CrossingPrice19
import CrossingPrice20
import CrossingPrice21
import CrossingPrice22
import CrossingPrice23
import CrossingPrice24
import CrossingPrice25
import CrossingPrice26
import CrossingPrice27
import CrossingPrice28
import CrossingPrice29
import CrossingPrice30
import CrossingPrice31
import CrossingPrice32
import CrossingPrice33
import CrossingPrice34
import CrossingPrice35
import CrossingPrice36
import CrossingPrice37
import CrossingPrice38
import CrossingPrice39
import CrossingPrice40
import CrossingPrice41
import CrossingPrice42
import CrossingPrice43
import CrossingPrice44
import CrossingPrice45
import CrossingPrice46

namespace Erdos142Interval90.Mutual21
open Erdos142Interval90.FractionalCrossing

def FractionalCover (scale : Nat) (w : Nat → Nat) : Prop :=
  ∀ r ∈ residualPairs, scale ≤ loadAt r w

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem present : weightedRows.all (fun e => decide (e.1 ∈ residualPairs)) = true := by decide +kernel

theorem fractional_lower {scale : Nat} {w : Nat → Nat} (cover : FractionalCover scale w) :
    28027612604008205531801852 * scale ≤ 1112321132514347555943083 * total crossingCodes w := by
  have packed (c : Nat) (hc : c ∈ crossingCodes) : total weightedRows (fun e => amount (occupied e.1 c) e.2) ≤ 6673926795086085335658498 :=
    of_decide_eq_true (List.all_eq_true.mp dual_checked c hc)
  have enough (e : Row × Nat) (he : e ∈ weightedRows) :
      scale ≤ total crossingCodes (fun c => amount (occupied e.1 c) (w c)) :=
    cover e.1 (of_decide_eq_true (List.all_eq_true.mp present e he))
  have weak := weak_duality weightedRows crossingCodes (fun e c => occupied e.1 c) Prod.snd w 6673926795086085335658498 scale packed enough
  rw [masses.1] at weak
  omega

private theorem all_prices : residualPairs.all primalCovers = true := by
  simp only [residualPairs,List.all_append,price00,price01,price02,price03,price04,price05,price06,price07,price08,price09,price10,price11,price12,price13,price14,price15,price16,price17,price18,price19,price20,price21,price22,price23,price24,price25,price26,price27,price28,price29,price30,price31,price32,price33,price34,price35,price36,price37,price38,price39,price40,price41,price42,price43,price44,price45,price46,Bool.and_self]

theorem attainable : FractionalCover 3336963397543042667829249 primal ∧
    1112321132514347555943083 * total crossingCodes primal = 28027612604008205531801852 * 3336963397543042667829249 := by
  constructor
  · intro r hr
    exact of_decide_eq_true (List.all_eq_true.mp all_prices r hr)
  · rw [masses.2]
    decide +kernel

theorem integral_lower {w : Nat → Nat} (cover : FractionalCover 1 w) :
    26 ≤ total crossingCodes w := by
  have h := fractional_lower cover
  omega

#print axioms fractional_lower
#print axioms attainable
#print axioms integral_lower
end Erdos142Interval90.Mutual21
