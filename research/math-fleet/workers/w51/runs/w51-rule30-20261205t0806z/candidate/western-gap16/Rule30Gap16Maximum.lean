import Rule30Gap16SpacetimeArrival
import Rule30Gap16SharpOnset

namespace W51.Gap16Packed.Maximum

open W51.Gap16Packed.Arrival W51.Gap16Packed.ArrivalCertificate
open W51.Gap16Packed.SpacetimeArrival W51.Gap16Packed.Chain

/-- Displacement sixteen always creates a discrepancy by age 87,867.
Exactly the observers from distance 29,466 onward first disagree at that age. -/
theorem exact_observers (d : Nat) :
    (¬ Prefix d (d+16) 87867) ∧
    ((Prefix d (d+16) 87866 ∧ trace d 87867 ≠ trace (d+16) 87867) ↔ 29466≤d) := by
  have impossible : ¬ Prefix d (d+16) 87867 := by
    intro h
    have bad := (observer_cutoff 16 87867 117324 87867 (by decide) sixteen).mp ⟨d,h⟩
    omega
  refine ⟨impossible,fun h => (sharp_onset d).mp h.1,fun late => ?_⟩
  have front := (sharp_onset d).mpr late
  refine ⟨front,fun endBit => impossible (fun r bound => ?_)⟩
  by_cases small : r≤87866
  · exact front r small
  · obtain rfl : r=87867 := by omega
    exact endBit

/-- All observations are taken at fixed physical columns, relative to their
respective first black cells. -/
theorem physical_maximum (s : Nat → Int → Bool) (start : ∀ x, s 0 x=decide (x=0))
    (update : ∀ t x, s (t+1) x=xor (s t (x-1)) (s t x || s t (x+1))) (d : Nat) :
    (¬ ∀ (r : Nat), r≤87867 → s (d+r) (-(d:Int))=s (d+16+r) (-((d+16:Nat):Int))) ∧
    (((∀ (r : Nat), r≤87866 → s (d+r) (-(d:Int))=s (d+16+r) (-((d+16:Nat):Int))) ∧
      s (d+87867) (-(d:Int))≠s (d+16+87867) (-((d+16:Nat):Int))) ↔ 29466≤d) := by
  simpa only [Prefix,physical_trace s start update] using exact_observers d

#print axioms exact_observers
#print axioms physical_maximum
end W51.Gap16Packed.Maximum
