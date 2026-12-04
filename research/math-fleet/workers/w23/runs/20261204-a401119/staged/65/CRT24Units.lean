import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.CRT24Arithmetic
import Mathlib

namespace MathFleet.W23.A401119

theorem crt24_all_allowed_units {r : ℕ} (hr : r∈crt24Residues) : Nat.Coprime r 69615 := by
  have hh (s : ℕ) (hs : Nat.Coprime s 69615) (h : r∈crt24LocalOrbit s) :
      Nat.Coprime r 69615 := by
    obtain ⟨k,_,he⟩ := Finset.mem_image.mp h
    rw [← he]
    have hprod : Nat.Coprime (2^k*s) 69615 :=
      Nat.coprime_mul_iff_left.mpr ⟨(by decide : Nat.Coprime 2 69615).pow_left k,hs⟩
    exact (Nat.mod_modEq (2^k*s) 69615).gcd_eq.trans hprod
  rw [crt24_residues_exact_orbits] at hr
  rcases Finset.mem_union.mp hr with h|h
  · rcases Finset.mem_union.mp h with h|h
    · exact hh 69614 (by decide) h
    · exact hh 49724 (by decide) h
  · exact hh 39779 (by decide) h

theorem crt24_unit_residue_proportion :
    Nat.totient 69615 = 384 * (crt24Residues.filter (fun r=>Nat.Coprime r 69615)).card := by
  rw [Finset.filter_eq_self.mpr (fun _ hr=>crt24_all_allowed_units hr)]
  exact crt24_one_in_three_hundred_eighty_four

end MathFleet.W23.A401119
