import Init

namespace ProjectionRepairCheck

def chartRestrict (bit : Nat → Bool) (u : Nat) : Bool :=
  bit (u % 1023) && decide (u % 15 = 7 ∨ u % 15 = 11 ∨ u % 15 = 13 ∨ u % 15 = 14)

theorem restriction (bit : Nat → Bool) (u d : Nat)
    (h10 : bit (d % 1023) = true)
    (h4 : d % 15 = 7 ∨ d % 15 = 11 ∨ d % 15 = 13 ∨ d % 15 = 14)
    (h1023 : u % 1023 = d % 1023) (h15 : u % 15 = d % 15) :
    chartRestrict bit u = true := by
  simpa only [chartRestrict, Bool.and_eq_true, decide_eq_true_eq, h1023, h15] using And.intro h10 h4

#print axioms restriction
end ProjectionRepairCheck
