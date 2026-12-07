prelude
import W868Draft.SatProfiles

namespace W868.SatProfiles

def minimumDegree (p : Profile) := p.2.1 + p.2.2.1 + p.2.2.2.1 + p.2.2.2.2

def weightFits (p : Profile) : Bool := decide (minimumDegree p * p.1.2.2.2 ≤ 19)

def weightedRegistry (n : Nat) := (registry n).filter weightFits

def finalRegistry (n : Nat) := (weightedRegistry n).filter fun p => p.1.2.1 != 1

theorem weighted_counts : (weightedRegistry 11).length = 8 ∧
    (weightedRegistry 12).length = 4 ∧ (weightedRegistry 13).length = 4 := by decide

theorem finalRegistry11 : finalRegistry 11 = [
  ((1,2,3,4),(1,1,1,1)),
  ((1,3,3,3),(1,1,1,1)),
  ((1,3,3,3),(1,1,1,2)),
  ((2,2,2,4),(1,1,1,1)),
  ((2,2,3,3),(1,1,1,1)),
  ((2,2,3,3),(1,1,1,2)),
  ((2,2,3,3),(1,2,1,1))] := by decide

theorem finalRegistry12 : finalRegistry 12 = [
  ((1,2,4,4),(1,1,1,1)),
  ((1,3,3,4),(1,1,1,1)),
  ((2,2,3,4),(1,1,1,1)),
  ((2,3,3,3),(1,1,1,1))] := by decide

theorem finalRegistry13 : finalRegistry 13 = [
  ((1,3,4,4),(1,1,1,1)),
  ((2,2,4,4),(1,1,1,1)),
  ((2,3,3,4),(1,1,1,1)),
  ((3,3,3,3),(1,1,1,1))] := by decide

theorem final_counts : (finalRegistry 11).length = 7 ∧
    (finalRegistry 12).length = 4 ∧ (finalRegistry 13).length = 4 := by decide

end W868.SatProfiles

#print axioms W868.SatProfiles.weighted_counts
#print axioms W868.SatProfiles.finalRegistry11
#print axioms W868.SatProfiles.finalRegistry12
#print axioms W868.SatProfiles.finalRegistry13
#print axioms W868.SatProfiles.final_counts
