import BaseFourteen
import FleetResearch.W23.A401119.Orbit
import FleetResearch.W23.A401119.FiberScaling
import Degree28NormalizationArithmetic

namespace MathFleet.W104.Degree28Normalization

open OMA.S_oeis_a401119 MathFleet.W23.A401119

set_option maxHeartbeats 10000000

/-- Rotate any canonical admissible exponent so its restriction to degree 14 is
the chosen binary necklace representative, keeping its degree-28 orbit and uniformity. -/
theorem normalize_slot {d : ℕ} (hd : 1 ≤ d) (_hdmax : d ≤ 268435454)
    (hc : Nat.gcd d 268435455 = 1) (hΔ : diffUnif 28 d = 4) :
    ∃ s ∈ BaseFourteen.survivors, ∃ t < 16385,
      0 < s + 16383 * t ∧ Nat.gcd (s + 16383 * t) 268435455 = 1 ∧
      diffUnif 28 (s + 16383 * t) = 4 ∧ orbit 28 (s + 16383 * t) = orbit 28 d := by
  let k := BaseFourteen.shift (d % 16383)
  let u := 2 ^ k * d % 268435455
  have hd0 : d ≠ 0 := Nat.ne_of_gt hd
  have hmem : u ∈ orbit 28 d := by
    apply Finset.mem_image.mpr
    exact ⟨k % 28, Finset.mem_range.mpr (Nat.mod_lt _ (by decide)),
      (power_index_remainder 28 d k).symm⟩
  have hu : Nat.gcd u 268435455 = 1 :=
    orbit_member_coprime (n := 28) (by decide) hc hmem
  have hu0 : u ≠ 0 := by
    intro hz
    rw [hz, Nat.gcd_zero_left] at hu
    exact (by decide : (268435455 : ℕ) ≠ 1) hu
  have hres : u % 16383 = BaseFourteen.representative (d % 16383) :=
    shift_restriction d k
  have hseed : u % 16383 ∈ BaseFourteen.survivors := by
    rw [hres]
    exact BaseFourteen.qualifying_restriction (n := 28) (by decide) (by decide) hd0
      (base_unit d hc) (Nat.le_of_eq hΔ)
  have hslot := slot_index u (Nat.mod_lt _ (by decide))
  refine ⟨u % 16383, hseed, u / 16383, hslot.1, ?_⟩
  rw [hslot.2]
  exact ⟨Nat.pos_of_ne_zero hu0, hu,
    (diffUnif_shift_mod 28 d k (by decide) hd0 hu0).trans hΔ,
    orbit_eq_of_mem (by decide) hmem⟩

#print axioms normalize_slot

end MathFleet.W104.Degree28Normalization
