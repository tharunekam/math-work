module

public import CoreMathlib
public import TranslatedCore
import Init.RCases

@[expose] public section
namespace A154258.SegmentedPrimeCover
open A154258.Bits

/-- Sun's original witness conditions, with an explicit upper bound on the Fibonacci contribution. -/
def OriginalBounded (cap n : Nat) : Prop :=
  ∃ p s t : Nat, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
    (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ Nat.fib s + Nat.fib t^2 ≤ cap ∧
    p + Nat.fib s + Nat.fib t^2 = n

theorem original_of_core {cap n : Nat} (h : CoreBounded cap n) : OriginalBounded cap n := by
  obtain ⟨p,s,t,ge,factor,odd,hs,ht,par,cap',eq⟩ := h
  refine ⟨p,s,t,(Core.prime_iff_unit_factors p).2 ⟨ge,factor⟩, Nat.odd_iff.mpr odd, hs,ht,?_,?_,?_⟩
  · simpa only [Core.fibPair_eq, Nat.odd_iff] using par
  · simpa only [Core.fibPair_eq] using cap'
  · simpa only [Core.fibPair_eq] using eq

theorem original_of_certified {cap n : Nat} (h : Certified cap n) : OriginalBounded cap n :=
  original_of_core (from_certificate h)

#print axioms original_of_certified
end A154258.SegmentedPrimeCover
