import BaseEleven
import FleetResearch.W23.A401119.Orbit
import FleetResearch.W23.A401119.FiberScaling
import Degree22NormalizationArithmetic

namespace MathFleet.W104.Degree22Normalization

open OMA.S_oeis_a401119 MathFleet.W23.A401119

set_option maxHeartbeats 10000000

/-- Rotate any canonical admissible exponent so its restriction to degree 11 is
the chosen binary necklace representative, keeping its degree-22 orbit and uniformity. -/
theorem normalize_slot {d : ℕ} (hd : 1 ≤ d) (_hdmax : d ≤ 4194302)
    (hc : Nat.gcd d 4194303 = 1) (hΔ : diffUnif 22 d = 4) :
    ∃ s ∈ BaseEleven.survivors, ∃ t < 2049,
      0 < s + 2047 * t ∧ Nat.gcd (s + 2047 * t) 4194303 = 1 ∧
      diffUnif 22 (s + 2047 * t) = 4 ∧ orbit 22 (s + 2047 * t) = orbit 22 d := by
  let k := BaseEleven.shift (d % 2047)
  let u := 2 ^ k * d % 4194303
  have hd0 : d ≠ 0 := Nat.ne_of_gt hd
  have hmem : u ∈ orbit 22 d := by
    apply Finset.mem_image.mpr
    exact ⟨k % 22, Finset.mem_range.mpr (Nat.mod_lt _ (by decide)),
      (power_index_remainder 22 d k).symm⟩
  have hu : Nat.gcd u 4194303 = 1 :=
    orbit_member_coprime (n := 22) (by decide) hc hmem
  have hu0 : u ≠ 0 := by
    intro hz
    rw [hz, Nat.gcd_zero_left] at hu
    exact (by decide : (4194303 : ℕ) ≠ 1) hu
  have hres : u % 2047 = BaseEleven.representative (d % 2047) :=
    shift_restriction d k
  have hseed : u % 2047 ∈ BaseEleven.survivors := by
    rw [hres]
    exact BaseEleven.qualifying_restriction (n := 22) (by decide) (by decide) hd0
      (base_unit d hc) (Nat.le_of_eq hΔ)
  have hslot := slot_index u (Nat.mod_lt _ (by decide))
  refine ⟨u % 2047, hseed, u / 2047, hslot.1, ?_⟩
  rw [hslot.2]
  exact ⟨Nat.pos_of_ne_zero hu0, hu,
    (diffUnif_shift_mod 22 d k (by decide) hd0 hu0).trans hΔ,
    orbit_eq_of_mem (by decide) hmem⟩

#print axioms normalize_slot

end MathFleet.W104.Degree22Normalization
