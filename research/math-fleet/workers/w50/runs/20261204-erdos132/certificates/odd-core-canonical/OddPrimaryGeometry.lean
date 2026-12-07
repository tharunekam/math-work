import OddOrbitRows
import CyclotomicPowerWitness

namespace Erdos132.OddPrimaryGeometry

open OddGridAxis PhysicalOddSpokes OddGridSpectrum OddSignedOrbit OddOrbitPure OddOrbitRows
open CyclotomicPowerWitness
open scoped Classical

theorem double_spokes {q : ℕ} [NeZero q] {ζ : ℂ} (hz : IsPrimitiveRoot ζ q) (odd : Odd q)
    {z : ℂ} (nz : z≠0) (nu : ‖z‖≠1) : (matching (grid q) z).card≤4 := by
  have pos : 0<q := Nat.pos_of_ne_zero (NeZero.ne q)
  obtain ⟨σ,rule⟩ := physical_double hz odd
  exact four (grid q) pos.ne' (circleField ζ).toSubfield σ.toRingEquiv.toRingHom
    (fun t ht => ⟨root_mem hz ((mem_grid pos).mp ht),(mem_grid pos).mp ht⟩) rule nz nu

theorem geometry {m : ℕ} (large : 8≤m) {ζ : ℂ} (hz : IsPrimitiveRoot ζ (2*m+1))
    {A : Finset ℂ} (sub : grid (2*m+1)⊆A) (center : (0:ℂ)∈A) (cap : (palette A).card+6≤3*m) :
    (∃b : ℝ,A⊆insert 0 (grid (2*m+1)∪ringSites (2*m+1) b)) ∧ A.card≤2*(2*m+1)+1 := by
  let q := 2*m+1
  have pos : 0<q := by dsimp [q];omega
  letI : NeZero (2*m+1) := ⟨by omega⟩
  have odd : Odd (2*m+1) := ⟨m,by omega⟩
  obtain ⟨σ,rule⟩ := physical_double hz odd
  obtain ⟨b,cover⟩ := single_orbit large hz (circleField ζ).toSubfield σ.toRingEquiv.toRingHom
    (fun t ht => root_mem hz ((mem_grid pos).mp ht)) rule sub center cap
  exact ⟨⟨b,cover⟩,population hz A b cover⟩

#print axioms Erdos132.CyclotomicPowerWitness.root_mem
#print axioms double_spokes
#print axioms geometry

end Erdos132.OddPrimaryGeometry
