import OMAStatements.S_oeis_a401119
import Mathlib

/-! Finite arithmetic behind the simultaneous degree-eight and degree-twelve
restrictions. No differential-uniformity assumption enters this module. -/

namespace MathFleet.W23.A401119

open OMA.S_oeis_a401119

def crt24TwelveResidues : Finset ℕ :=
  (orbit 12 73 ∪ orbit 12 731) ∪ orbit 12 2047

def crt24Seeds : Finset ℕ := {69614, 49724, 39779}

def crt24Residues : Finset ℕ :=
  crt24TwelveResidues.biUnion (fun r =>
    ((Finset.range 17).filter (fun j => (r + 4095 * j) % 255 ∈ orbit 8 254)).image
      (fun j => r + 4095 * j))

def crt24LocalOrbit (s : ℕ) : Finset ℕ :=
  (Finset.range 24).image (fun k => (2 ^ k * s) % 69615)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1500000 in
theorem crt24_residues_exact_orbits :
    crt24Residues = (crt24LocalOrbit 69614 ∪ crt24LocalOrbit 49724) ∪ crt24LocalOrbit 39779 := by
  decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1500000 in
theorem crt24_three_orbit_count : crt24Residues.card = 72 := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1500000 in
theorem crt24_rotation_table :
    crt24Residues.filter (fun r => ∃ k : Fin 24, (2 ^ k.val * r) % 69615 ∈ crt24Seeds)
      = crt24Residues := by
  decide +kernel

theorem crt24_recombine (d : ℕ) (h12 : d % 4095 ∈ crt24TwelveResidues)
    (h8 : d % 255 ∈ orbit 8 254) : d % 69615 ∈ crt24Residues := by
  let r := d % 4095
  let j := d / 4095 % 17
  have hrepr : d % 69615 = r + 4095 * j := Nat.mod_mul (a := 4095) (b := 17) (x := d)
  have hj : j ∈ Finset.range 17 := Finset.mem_range.mpr (Nat.mod_lt _ (by decide))
  have hm : (r + 4095 * j) % 255 = d % 255 := by
    rw [← hrepr]
    exact Nat.mod_mod_of_dvd _ (by decide : 255 ∣ 69615)
  apply Finset.mem_biUnion.mpr
  refine ⟨r, h12, Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨hj, ?_⟩, hrepr.symm⟩⟩
  rwa [hm]

theorem crt24_rotates_to_seed (d : ℕ) (h : d % 69615 ∈ crt24Residues) :
    ∃ k : Fin 24, (2 ^ k.val * d) % 69615 ∈ crt24Seeds := by
  have ht : d % 69615 ∈ crt24Residues.filter
      (fun r => ∃ k : Fin 24, (2 ^ k.val * r) % 69615 ∈ crt24Seeds) := by
    rw [crt24_rotation_table]
    exact h
  obtain ⟨k, hk⟩ := (Finset.mem_filter.mp ht).2
  exact ⟨k, by simpa only [Nat.mul_mod_mod] using hk⟩

def crt24NormalizedLifts : Finset ℕ :=
  crt24Seeds.biUnion (fun s => (Finset.range 241).image (fun j => s + 69615 * j))

def crt24NormalizedUnits : Finset ℕ :=
  crt24NormalizedLifts.filter (fun d => Nat.Coprime d 16777215)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
theorem crt24_normalized_lift_card : crt24NormalizedLifts.card = 723 := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
theorem crt24_normalized_unit_card : crt24NormalizedUnits.card = 720 := by decide +kernel

theorem crt24_mem_normalized_units {d : ℕ} (hd : d < 16777215)
    (hc : Nat.Coprime d 16777215) (hs : d % 69615 ∈ crt24Seeds) :
    d ∈ crt24NormalizedUnits := by
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_biUnion.mpr ⟨d % 69615, hs, Finset.mem_image.mpr
    ⟨d / 69615, Finset.mem_range.mpr (by omega), ?_⟩⟩, hc⟩
  exact Nat.mod_add_div d 69615

theorem crt24_modulus_totient : Nat.totient 69615 = 27648 := by
  calc
    Nat.totient 69615 = (((Nat.totient 9 * Nat.totient 5) * Nat.totient 7) *
        Nat.totient 13) * Nat.totient 17 := by
      rw [show 69615 = 4095 * 17 by decide, Nat.totient_mul (by decide : Nat.Coprime 4095 17),
        show 4095 = 315 * 13 by decide, Nat.totient_mul (by decide : Nat.Coprime 315 13),
        show 315 = 45 * 7 by decide, Nat.totient_mul (by decide : Nat.Coprime 45 7),
        show 45 = 9 * 5 by decide, Nat.totient_mul (by decide : Nat.Coprime 9 5)]
    _ = 27648 := by decide +kernel

theorem crt24_one_in_three_hundred_eighty_four :
    Nat.totient 69615 = 384 * crt24Residues.card := by
  rw [crt24_modulus_totient, crt24_three_orbit_count]

end MathFleet.W23.A401119
