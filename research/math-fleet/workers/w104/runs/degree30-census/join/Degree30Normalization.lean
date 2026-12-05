import BaseFifteen
import FleetResearch.W23.A401119.Orbit
import FleetResearch.W23.A401119.FiberScaling
import Degree30NormalizationArithmetic

namespace MathFleet.W104.Degree30Normalization

open OMA.S_oeis_a401119 MathFleet.W23.A401119

set_option maxHeartbeats 10000000

/-- Rotate any canonical admissible exponent so its restriction to degree 15 is
the chosen binary necklace representative, keeping its degree-30 orbit and uniformity. -/
theorem normalize_slot {d : ℕ} (hd : 1 ≤ d) (_hdmax : d ≤ 1073741822)
    (hc : Nat.gcd d 1073741823 = 1) (hΔ : diffUnif 30 d = 4) :
    ∃ s ∈ BaseFifteen.survivors, ∃ t < 32769,
      0 < s + 32767 * t ∧ Nat.gcd (s + 32767 * t) 1073741823 = 1 ∧
      diffUnif 30 (s + 32767 * t) = 4 ∧ orbit 30 (s + 32767 * t) = orbit 30 d := by
  let k := BaseFifteen.shift (d % 32767)
  let u := 2 ^ k * d % 1073741823
  have hd0 : d ≠ 0 := Nat.ne_of_gt hd
  have hmem : u ∈ orbit 30 d := by
    apply Finset.mem_image.mpr
    exact ⟨k % 30, Finset.mem_range.mpr (Nat.mod_lt _ (by decide)),
      (power_index_remainder 30 d k).symm⟩
  have hu : Nat.gcd u 1073741823 = 1 :=
    orbit_member_coprime (n := 30) (by decide) hc hmem
  have hu0 : u ≠ 0 := by
    intro hz
    rw [hz, Nat.gcd_zero_left] at hu
    exact (by decide : (1073741823 : ℕ) ≠ 1) hu
  have hres : u % 32767 = BaseFifteen.representative (d % 32767) :=
    shift_restriction d k
  have hseed : u % 32767 ∈ BaseFifteen.survivors := by
    rw [hres]
    exact BaseFifteen.qualifying_restriction (n := 30) (by decide) (by decide) hd0
      (base_unit d hc) (Nat.le_of_eq hΔ)
  have hslot := slot_index u (Nat.mod_lt _ (by decide))
  refine ⟨u % 32767, hseed, u / 32767, hslot.1, ?_⟩
  rw [hslot.2]
  exact ⟨Nat.pos_of_ne_zero hu0, hu,
    (diffUnif_shift_mod 30 d k (by decide) hd0 hu0).trans hΔ,
    orbit_eq_of_mem (by decide) hmem⟩

#print axioms normalize_slot

end MathFleet.W104.Degree30Normalization
