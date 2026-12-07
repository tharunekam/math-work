module
prelude
public import ArithmeticCore
import Init.RCases
@[expose] public section

namespace SunA154258.ConsecutiveShifts.CheckedCandidates
open SunA154258.ConsecutiveShifts.PrimeObstructions

/-- The least prime is b. A tuple with largest anchor a starts at b+a. -/
structure Candidate where
  width : Nat
  anchorParity : Nat
  largestAnchor : Nat
  shape : Constraint

def candidates : List Candidate := [
  ⟨128,0,2,⟨3,[0,2,4,6,42,48,96],[]⟩⟩,
  ⟨128,0,2,⟨5,[0,6,12,42,48,54,86],[]⟩⟩,
  ⟨128,0,2,⟨3,[0,6,12,38,42,52,86],[]⟩⟩,
  ⟨128,0,2,⟨5,[0,6,12,32,38,44,60],[]⟩⟩,
  ⟨128,0,2,⟨3,[0,6,12,44,50,58,90],[]⟩⟩,
  ⟨128,0,2,⟨3,[0,6,12,38,44,52,84],[]⟩⟩,
  ⟨128,0,4,⟨5,[0,6,12,32,38,44,60],[]⟩⟩,
  ⟨128,0,4,⟨3,[0,6,12,38,44,52,84],[]⟩⟩,
  ⟨128,0,4,⟨3,[0,6,12,44,50,58,90],[]⟩⟩,
  ⟨128,1,3,⟨5,[0,6,12,32,38,44,60],[]⟩⟩,
  ⟨128,1,3,⟨3,[0,6,12,44,50,58,90],[]⟩⟩,
  ⟨128,1,3,⟨3,[0,6,12,38,44,52,84],[]⟩⟩,
  ⟨128,1,5,⟨3,[0,6,12,38,44,52,84],[]⟩⟩,
  ⟨127,0,2,⟨3,[0,2,4,6,42,48,98],[]⟩⟩,
  ⟨127,0,2,⟨3,[0,2,4,6,42,48,96],[]⟩⟩,
  ⟨127,0,52,⟨3,[0,50,52,64,82,96,130],[]⟩⟩,
  ⟨127,0,2,⟨3,[0,4,14,40,46,58,78],[]⟩⟩,
  ⟨127,0,2,⟨5,[0,6,12,42,48,54,86],[]⟩⟩,
  ⟨127,0,2,⟨5,[0,6,12,42,48,54,78],[5]⟩⟩,
  ⟨127,0,2,⟨3,[0,6,12,38,42,52,86],[]⟩⟩,
  ⟨127,0,2,⟨3,[0,6,12,42,54,68,106],[]⟩⟩,
  ⟨127,0,2,⟨5,[0,6,12,32,38,44,60],[]⟩⟩,
  ⟨127,0,2,⟨3,[0,6,12,44,50,58,90],[]⟩⟩,
  ⟨127,0,2,⟨3,[0,6,12,38,44,52,84],[]⟩⟩,
  ⟨127,0,4,⟨5,[0,6,12,32,38,44,60],[]⟩⟩,
  ⟨127,0,4,⟨3,[0,6,12,38,44,52,84],[]⟩⟩,
  ⟨127,0,4,⟨3,[0,6,12,44,50,58,90],[]⟩⟩,
  ⟨127,0,6,⟨3,[0,6,12,38,44,52,84],[]⟩⟩,
  ⟨127,0,64,⟨5,[0,64,66,70,96,102,108],[]⟩⟩,
  ⟨127,1,3,⟨3,[0,2,4,6,42,48,96],[]⟩⟩,
  ⟨127,1,3,⟨5,[0,6,12,42,48,54,86],[]⟩⟩,
  ⟨127,1,3,⟨3,[0,6,12,38,42,52,86],[]⟩⟩,
  ⟨127,1,3,⟨5,[0,6,12,32,38,44,60],[]⟩⟩,
  ⟨127,1,3,⟨3,[0,6,12,44,50,58,90],[]⟩⟩,
  ⟨127,1,3,⟨3,[0,6,12,38,44,52,84],[]⟩⟩,
  ⟨127,1,5,⟨5,[0,6,12,32,38,44,60],[]⟩⟩,
  ⟨127,1,5,⟨3,[0,6,12,38,44,52,84],[]⟩⟩,
  ⟨127,1,5,⟨3,[0,6,12,44,50,58,90],[]⟩⟩
]

private def sameShape (x y : Constraint) : Bool :=
  x.divisor == y.divisor && x.offsets == y.offsets && x.possibleBases == y.possibleBases

private theorem sameShape_eq (x y : Constraint) (h : sameShape x y = true) : x=y := by
  rcases x with ⟨q,ds,bs⟩
  rcases y with ⟨q',ds',bs'⟩
  simp only [sameShape, Bool.and_eq_true_iff, beq_iff_eq] at h
  obtain ⟨⟨rfl,rfl⟩,rfl⟩ := h
  rfl

private theorem table_certificate : candidates.all (fun c =>
    (constraints.any (sameShape c.shape)) && (c.shape.possibleBases == [] ||
      (c.width == 127 && c.anchorParity == 0 && c.largestAnchor == 2 &&
       c.shape.possibleBases == [5] && c.shape.offsets == [0,6,12,42,48,54,78]))) = true := by
  decide +kernel

/-- Finite arithmetic conclusion for every enumerated anchor tuple. The upstream geometric/exhaustive
    reduction to this table is a separate step. -/
theorem only_candidate (c : Candidate) (hc : c ∈ candidates) (b n : Nat)
    (hn : n = b + c.largestAnchor) (primes : ∀ d ∈ c.shape.offsets, OddPrime (b+d)) :
    c.width = 127 ∧ c.anchorParity = 0 ∧ b = 5 ∧ n = 7 ∧
    c.shape.offsets = [0,6,12,42,48,54,78] := by
  have table := List.all_eq_true.mp table_certificate c hc
  have t := Bool.and_eq_true_iff.mp table
  obtain ⟨u,hu,hm⟩ := List.any_eq_true.mp t.1
  have eq : c.shape=u := sameShape_eq c.shape u hm
  have listed : c.shape ∈ constraints := by simpa only [eq] using hu
  have mem := all_base_restrictions c.shape listed b primes
  have loc := t.2
  simp only [Bool.and_eq_true_iff, Bool.or_eq_true_iff, beq_iff_eq] at loc
  rcases loc with empty | ⟨⟨⟨⟨width,parity⟩,top⟩,keep⟩,offsets⟩
  · simp [empty] at mem
  · have hb : b=5 := by simpa only [keep,List.mem_cons,List.not_mem_nil,or_false] using mem
    exact ⟨width,parity,hb,by omega,offsets⟩

#print axioms only_candidate
end SunA154258.ConsecutiveShifts.CheckedCandidates
