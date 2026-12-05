import BaseThirteen
import FleetResearch.W23.A401119.Orbit
import FleetResearch.W23.A401119.FiberScaling
import Degree26NormalizationArithmetic

namespace MathFleet.W104.Degree26Normalization

open OMA.S_oeis_a401119 MathFleet.W23.A401119

set_option maxHeartbeats 10000000

/-- Rotate any canonical admissible exponent so its restriction to degree 13 is
the chosen binary necklace representative, keeping its degree-26 orbit and uniformity. -/
theorem normalize_slot {d : ℕ} (hd : 1 ≤ d) (_hdmax : d ≤ 67108862)
    (hc : Nat.gcd d 67108863 = 1) (hΔ : diffUnif 26 d = 4) :
    ∃ s ∈ BaseThirteen.survivors, ∃ t < 8193,
      0 < s + 8191 * t ∧ Nat.gcd (s + 8191 * t) 67108863 = 1 ∧
      diffUnif 26 (s + 8191 * t) = 4 ∧ orbit 26 (s + 8191 * t) = orbit 26 d := by
  let k := BaseThirteen.shift (d % 8191)
  let u := 2 ^ k * d % 67108863
  have hd0 : d ≠ 0 := Nat.ne_of_gt hd
  have hmem : u ∈ orbit 26 d := by
    apply Finset.mem_image.mpr
    exact ⟨k % 26, Finset.mem_range.mpr (Nat.mod_lt _ (by decide)),
      (power_index_remainder 26 d k).symm⟩
  have hu : Nat.gcd u 67108863 = 1 :=
    orbit_member_coprime (n := 26) (by decide) hc hmem
  have hu0 : u ≠ 0 := by
    intro hz
    rw [hz, Nat.gcd_zero_left] at hu
    exact (by decide : (67108863 : ℕ) ≠ 1) hu
  have hres : u % 8191 = BaseThirteen.representative (d % 8191) :=
    shift_restriction d k
  have hseed : u % 8191 ∈ BaseThirteen.survivors := by
    rw [hres]
    exact BaseThirteen.qualifying_restriction (n := 26) (by decide) (by decide) hd0
      (base_unit d hc) (Nat.le_of_eq hΔ)
  have hslot := slot_index u (Nat.mod_lt _ (by decide))
  refine ⟨u % 8191, hseed, u / 8191, hslot.1, ?_⟩
  rw [hslot.2]
  exact ⟨Nat.pos_of_ne_zero hu0, hu,
    (diffUnif_shift_mod 26 d k (by decide) hd0 hu0).trans hΔ,
    orbit_eq_of_mem (by decide) hmem⟩

#print axioms normalize_slot

end MathFleet.W104.Degree26Normalization
