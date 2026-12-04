import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.ArchivedCover24
import Mathlib

/-! Consequences of a completed replay of the original released w10 table.
The conditional interface keeps the numeric replay visibly distinct from the
infinite family of dimensions to which the conclusion then applies. -/

namespace MathFleet.W23.A401119

open OMA.S_oeis_a401119

theorem inverse_residue_count_twenty_four : (orbit 24 16777214).card=24 :=
  orbit_card (by decide) (by decide)

theorem inverse_residue_proportion_twenty_four :
    Nat.totient 16777215=276480*(orbit 24 16777214).card := by
  rw [inverse_residue_count_twenty_four, show 16777215=69615*241 by decide,
    Nat.totient_mul (by decide : Nat.Coprime 69615 241), crt24_modulus_totient]
  decide +kernel

theorem projection_at_twenty_four_of_archive {n d : ℕ}
    (hrows : archived24Failures.all archived24RowCheck=true)
    (hn : 0<n) (hdiv : 24∣n)
    (hd : d ∈ (Finset.Icc 1 (2^n-2)).filter
      (fun j => Nat.gcd j (2^n-1)=1 ∧ diffUnif n j=4)) :
    orbit 24 (d%16777215)=orbit 24 16777214 :=
  unique_subfield_forces_inverse_orbit (by decide) hn (by decide) hdiv
    (dimension_twenty_four_of_archive hrows) hd

theorem canonical_minus_one_at_twenty_four_of_archive {n d : ℕ}
    (hrows : archived24Failures.all archived24RowCheck=true)
    (hn : 0<n) (hdiv : 24∣n)
    (hd : d ∈ (Finset.Icc 1 (2^n-2)).filter
      (fun j => Nat.gcd j (2^n-1)=1 ∧ diffUnif n j=4)) :
    ∃ e∈orbit n d, ∃ u : ℕ, e+1=16777215*u :=
  unique_even_subfield_normal_form (by decide) hn (by decide) hdiv
    (dimension_twenty_four_of_archive hrows) hd

end MathFleet.W23.A401119
