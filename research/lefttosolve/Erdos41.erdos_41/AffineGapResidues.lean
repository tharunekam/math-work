module
prelude
public import RationalGapPaths
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos41.AffineGapResidues

/-- Two matched paths carry congruences at both endpoints for either
orientation and any common affine offset. -/
theorem pair_paths {den L : Nat} {num offset : Int} {a b : Nat → Int}
    (coprime : Nat.gcd den num.natAbs = 1)
    (first : ∀ i, i < L → (den:Int)*a (i+1) = num*a i+offset)
    (second : ∀ i, i < L → (den:Int)*b (i+1) = num*b i+offset) :
    den^L ∣ (a 0-b 0).natAbs ∧ num.natAbs^L ∣ (a L-b L).natAbs := by
  apply RationalGapPaths.endpoints (u := fun i => (a i-b i).natAbs) coprime
  intro i hi
  have lin : (den:Int)*(a (i+1)-b (i+1)) = num*(a i-b i) := by
    rw [Int.mul_sub, first i hi, second i hi, Int.mul_sub]
    omega
  simpa only [Int.natAbs_mul, Int.natAbs_natCast] using congrArg Int.natAbs lin

/-- Positive endpoint distances bound each primitive slope power. -/
theorem diameter {den L : Nat} {num offset : Int} {a b : Nat → Int}
    (coprime : Nat.gcd den num.natAbs = 1)
    (first : ∀ i, i < L → (den:Int)*a (i+1) = num*a i+offset)
    (second : ∀ i, i < L → (den:Int)*b (i+1) = num*b i+offset)
    (start : a 0 ≠ b 0) (finish : a L ≠ b L) :
    den^L ≤ (a 0-b 0).natAbs ∧ num.natAbs^L ≤ (a L-b L).natAbs := by
  have both := pair_paths coprime first second
  exact ⟨Nat.le_of_dvd (Int.natAbs_pos.mpr (by omega)) both.1,
    Nat.le_of_dvd (Int.natAbs_pos.mpr (by omega)) both.2⟩

end Erdos41.AffineGapResidues

#print axioms Erdos41.AffineGapResidues.pair_paths
#print axioms Erdos41.AffineGapResidues.diameter
