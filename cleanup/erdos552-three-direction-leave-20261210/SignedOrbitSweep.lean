import Mathlib

/-! Arithmetic interface for the signed-orbit sweep. The orbit partition,
inverse additive-combinatorial theorem, and graph assembly are separate. -/
namespace Erdos552.SignedOrbitSweep

theorem occupancy_capacity (p n0 n1 n2 n3 L K : ℕ)
    (hp : p = 1 + 6*(n0+n1+n2+n3))
    (hL : L = n1+2*n2+3*n3)
    (hK : K = 6*n0+4*n1) :
    K+2*L+2*n2 = p-1 := by omega

theorem scale_choice (p L E K1 K2 k : ℕ)
    (havg : K1+K2+4*L+4*E = 2*(p-1))
    (hk : k+2*L+2*E ≤ p-1) :
    k ≤ K1 ∨ k ≤ K2 := by omega

theorem equality_criterion (p k L E K : ℕ)
    (hbudget : k+2*L = p-1)
    (hcapacity : K+2*L+2*E = p-1) :
    k ≤ K ↔ E = 0 := by omega

end Erdos552.SignedOrbitSweep

#print axioms Erdos552.SignedOrbitSweep.occupancy_capacity
#print axioms Erdos552.SignedOrbitSweep.scale_choice
#print axioms Erdos552.SignedOrbitSweep.equality_criterion
