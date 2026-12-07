prelude
import EndpointSeeds
import EasternGapBudget

namespace Rule30GapEndpoints
open Rule30WindowSum (total)
open Rule30GapBudget (shortPairs)
open Rule30SharpFlipTransfer (Orbit Law bit)
open Rule30EndpointSeeds (orbit orbit_law)

def count (x : Orbit) (z : Int) (n : Nat) : Nat := total (fun t=>bit (x t z)) n
def gaps (x : Orbit) (last n : Nat) : Nat := shortPairs last (fun t=>x t 0) n

def upperSeed : Orbit := orbit 0x3000d1e2d19b9d335b 34

theorem upper_counts : count upperSeed 0 35 = 2 ∧
    count upperSeed 2 35 = 16 ∧ gaps upperSeed 17 35 = 0 := by decide +kernel

def lowerNineSeed : Orbit := orbit 0x53dffffc6b 18

theorem lowerNine_counts : count lowerNineSeed 0 19 = 3 ∧
    count lowerNineSeed 2 19 = 1 ∧ gaps lowerNineSeed 8 19 = 0 := by decide +kernel

def lowerEightSeed : Orbit := orbit 0x36bfffeab 16

theorem lowerEight_counts : count lowerEightSeed 0 17 = 3 ∧
    count lowerEightSeed 2 17 = 1 ∧ gaps lowerEightSeed 7 17 = 0 := by decide +kernel

/-- The witness windows start at zero and have no chargeable black pairs. -/
theorem upper_error_necessary (price cap : Nat)
    (universal : ∀ (x : Orbit), Law x → ∀ n, count x 2 n ≤ 2*count x 0 n + price*gaps x 17 n + cap) :
    12 ≤ cap := by
  have h := universal upperSeed (orbit_law _ _) 35
  obtain ⟨b,a,g⟩ := upper_counts
  rw [a,b,g,Nat.mul_zero] at h
  omega

theorem lower_nine_error_necessary (price cap : Nat)
    (universal : ∀ (x : Orbit), Law x → ∀ n, 2*count x 0 n ≤ count x 2 n + price*gaps x 8 n + cap) :
    5 ≤ cap := by
  have h := universal lowerNineSeed (orbit_law _ _) 19
  obtain ⟨b,a,g⟩ := lowerNine_counts
  rw [a,b,g,Nat.mul_zero] at h
  omega

theorem lower_eight_error_necessary (price cap : Nat)
    (universal : ∀ (x : Orbit), Law x → ∀ n, 2*count x 0 n ≤ count x 2 n + price*gaps x 7 n + cap) :
    5 ≤ cap := by
  have h := universal lowerEightSeed (orbit_law _ _) 17
  obtain ⟨b,a,g⟩ := lowerEight_counts
  rw [a,b,g,Nat.mul_zero] at h
  omega

end Rule30GapEndpoints
#print axioms Rule30GapEndpoints.upper_counts
#print axioms Rule30GapEndpoints.lowerNine_counts
#print axioms Rule30GapEndpoints.lowerEight_counts
#print axioms Rule30GapEndpoints.upper_error_necessary
#print axioms Rule30GapEndpoints.lower_nine_error_necessary
#print axioms Rule30GapEndpoints.lower_eight_error_necessary
