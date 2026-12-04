import Init
/-! Exact integer steps of the 3/2 upper bound, both lattice stages and the surviving solution.
    The analytic height and period hypotheses have separate certificates. -/
namespace JSP000550.ThreeHalvesCutoff
set_option exponentiation.threshold 60000
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
def K : Nat := 180^2106*105*(1+5*11000*40)^8
theorem gaudron_multiplier : K < 10^4803 := by decide
theorem first_lattice : (14:Nat)*10^2500 < 2^12000 := by decide
theorem first_center : 6*(2:Nat)^48000 < 10^2500*(10^5976)^2 := by decide
theorem second_lattice : (14:Nat)*10^4 < 2^19 := by decide
theorem second_center : 6*(2:Nat)^80 < 10^4*(10^11)^2 := by decide
def F (t:Nat) := t*(t*t-1)*(t*t-4)
theorem surviving_centers : 2*F 13 = 3*F 12 ∧ 13<12+5 := by decide
#print axioms gaudron_multiplier
#print axioms first_lattice
#print axioms first_center
#print axioms second_lattice
#print axioms second_center
#print axioms surviving_centers
end JSP000550.ThreeHalvesCutoff
