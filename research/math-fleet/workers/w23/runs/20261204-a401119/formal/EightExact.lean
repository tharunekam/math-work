import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.EightCover
import FleetResearch.W23.A401119.Kasami256
import FleetResearch.W23.A401119.EightWitnesses
import FleetResearch.W23.A401119.SubfieldProjection
import Mathlib

namespace MathFleet.W23.A401119

open OMA.S_oeis_a401119

theorem dimension_eight_exact : a 8 = 1 := by
  apply le_antisymm _ (one_le_a (by decide) (by decide))
  exact eight_upper_of_four_witnesses
    (lt_of_lt_of_le (by decide : 4 < 6) six_le_diffUnif_eight_seven)
    (lt_of_lt_of_le (by decide : 4 < 6) six_le_diffUnif_eight_eleven)
    (lt_of_lt_of_le (by decide : 4 < 6) six_le_diffUnif_eight_thirteen)
    (lt_of_lt_of_le (by decide : 4 < 6) six_le_diffUnif_eight_fortythree)

theorem unique_inverse_projection_mod_255 {n d : ℕ} (hn : 0 < n) (hn8 : 8 ∣ n)
    (hd : d ∈ (Finset.Icc 1 (2^n-2)).filter
      (fun j => Nat.gcd j (2^n-1)=1 ∧ diffUnif n j=4)) :
    orbit 8 (d%255) = orbit 8 254 :=
  unique_subfield_forces_inverse_orbit (by decide) hn (by decide) hn8 dimension_eight_exact hd

theorem canonical_minus_one_mod_255 {n d : ℕ} (hn : 0 < n) (hn8 : 8 ∣ n)
    (hd : d ∈ (Finset.Icc 1 (2^n-2)).filter
      (fun j => Nat.gcd j (2^n-1)=1 ∧ diffUnif n j=4)) :
    ∃ e ∈ orbit n d, ∃ u : ℕ, e+1=255*u :=
  unique_even_subfield_normal_form (by decide) hn (by decide) hn8 dimension_eight_exact hd

end MathFleet.W23.A401119
