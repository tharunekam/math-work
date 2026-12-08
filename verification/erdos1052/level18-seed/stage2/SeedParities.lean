import SeedResidues

namespace SeedParities

open SeedResidues

private theorem base_remainder : base % 212 = 53 := by
  unfold base
  have small : squareMod 53 212 18 = 53 := by decide +kernel
  exact (squareMod_eq 53 212 18).symm.trans small

theorem pure_residue : SeedResidues.pure % 106 = 27 := by
  have h := base_remainder
  unfold SeedResidues.pure
  omega

theorem triple_residue : triple % 106 = 1 := by
  have h := base_remainder
  have a : base % 106 = 53 := by omega
  have b : (base-1) % 106 = 52 := by omega
  have c : (base*(base-1)) % 106 = 0 := by rw [Nat.mul_mod, a, b]
  unfold triple
  omega

theorem pure_ordinary : (¬ 2 ∣ SeedResidues.pure) ∧ (¬ 53 ∣ SeedResidues.pure) := by
  have h := pure_residue
  omega

theorem triple_ordinary : (¬ 2 ∣ triple) ∧ (¬ 53 ∣ triple) := by
  have h := triple_residue
  omega

end SeedParities
