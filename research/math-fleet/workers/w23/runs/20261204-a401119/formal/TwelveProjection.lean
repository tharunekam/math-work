import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.TwelveExact
import FleetResearch.W23.A401119.SubfieldProjection
import Mathlib

namespace MathFleet.W23.A401119

open OMA.S_oeis_a401119

theorem admissible_reduction_at_twelve {n d : ℕ} (hn : 0 < n) (h12 : 12 ∣ n)
    (hd : d ∈ (Finset.Icc 1 (2^n-2)).filter
      (fun i => Nat.gcd i (2^n-1)=1 ∧ diffUnif n i=4)) :
    orbit 12 (d%4095) ∈ twelvePositiveOrbits := by
  have h := even_subfield_admissible_residue (t:=12) (by decide) hn (by decide) h12 hd
  obtain ⟨hr,hc,hf⟩ := Finset.mem_filter.mp h
  exact twelve_unit_orbit_of_residual_exclusions twelve_residual_exclusions hr hc hf

theorem orbit_projection_at_twelve {n : ℕ} (hn : 0 < n) (h12 : 12 ∣ n) (u : Finset ℕ)
    (hu : u ∈ ((Finset.Icc 1 (2^n-2)).filter
      (fun i => Nat.gcd i (2^n-1)=1 ∧ diffUnif n i=4)).image (orbit n)) :
    u.image (fun i => i%4095) ∈ twelvePositiveOrbits := by
  have h := even_subfield_admissible_orbit (t:=12) (by decide) hn (by decide) h12 u hu
  obtain ⟨r,hr,he⟩ := Finset.mem_image.mp h
  obtain ⟨hr1,hr2,hr3⟩ := Finset.mem_filter.mp hr
  change orbit 12 r = u.image (fun i => i%4095) at he
  rw [← he]
  exact twelve_unit_orbit_of_residual_exclusions twelve_residual_exclusions hr1 hr2 hr3

end MathFleet.W23.A401119
