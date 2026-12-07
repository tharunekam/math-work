import Mathlib

namespace MathFleet.W104.OverlapCRT

/-- A common divisor sees the same residue from either modulus. -/
theorem residue_compatibility (x m n g : ℕ) (hm : g ∣ m) (hn : g ∣ n) :
    (x % m) % g = (x % n) % g := by
  rw [Nat.mod_mod_of_dvd _ hm, Nat.mod_mod_of_dvd _ hn]

def inverseResidues (n : ℕ) : List ℕ :=
  (List.range n).map (fun j => (2^n - 1) - 2^j)

def compatiblePairs (a b : List ℕ) (g : ℕ) : ℕ :=
  (a.flatMap (fun x => (b.filter (fun y => x % g == y % g)).map (fun y => (x,y)))).length

/-- The two lists are the exact inverse orbits at degrees 16 and 24. -/
theorem degree48_compatible_count :
    compatiblePairs (inverseResidues 16) (inverseResidues 24) 255 = 48 := by
  decide +kernel

/-- Counting at the common degree 8 requires compatibility, not independence. -/
theorem degree48_modulus_overlap :
    Nat.gcd (2^16-1) (2^24-1) = 255 := by decide +kernel

theorem degree48_join_modulus :
    Nat.lcm (2^16-1) (2^24-1) = 4311744255 := by decide +kernel

#print axioms residue_compatibility
#print axioms degree48_compatible_count
#print axioms degree48_modulus_overlap
#print axioms degree48_join_modulus
end MathFleet.W104.OverlapCRT
