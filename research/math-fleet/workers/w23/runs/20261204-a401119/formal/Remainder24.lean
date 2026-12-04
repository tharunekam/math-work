import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.EightExact
import FleetResearch.W23.A401119.TwelveExact
import FleetResearch.W23.A401119.CRT24Pairing
import Mathlib

/-! Simultaneous subfield restrictions on actual differential-uniformity-four
exponents. The final dimension-24 theorem reduces a possible admissible
exponent to a finite list, without asserting the exclusions on that list. -/

namespace MathFleet.W23.A401119

open OMA.S_oeis_a401119

theorem admissible_mod69615_mem {n d : ℕ} (hn : 0 < n) (h24 : 24 ∣ n)
    (hd : d ∈ (Finset.Icc 1 (2 ^ n - 2)).filter
      (fun i => Nat.gcd i (2 ^ n - 1) = 1 ∧ diffUnif n i = 4)) :
    d % 69615 ∈ crt24Residues := by
  have h12 : 12 ∣ n := (by decide : 12 ∣ 24).trans h24
  have h8 : 8 ∣ n := (by decide : 8 ∣ 24).trans h24
  have hL : d % 4095 ∈ crt24TwelveResidues := by
    rw [crt24TwelveResidues, ← twelve_allowed_residues_as_orbits]
    exact admissible_mod4095_mem_explicit hn h12 hd
  have hE := unique_inverse_projection_mod_255 hn h8 hd
  have hR : d % 255 ∈ orbit 8 254 := by
    rw [← hE]
    apply Finset.mem_image.mpr
    refine ⟨0, Finset.mem_range.mpr (by decide), ?_⟩
    change (2 ^ (0 : ℕ) * (d % 255)) % 255 = d % 255
    simp
  exact crt24_recombine d hL hR

theorem admissible_rotation_mod69615 {n d : ℕ} (hn : 0 < n) (h24 : 24 ∣ n)
    (hd : d ∈ (Finset.Icc 1 (2 ^ n - 2)).filter
      (fun i => Nat.gcd i (2 ^ n - 1) = 1 ∧ diffUnif n i = 4)) :
    ∃ e ∈ orbit n d, e % 69615 = 69614 ∨ e % 69615 = 49724 ∨ e % 69615 = 39779 := by
  obtain ⟨k, hk⟩ := crt24_rotates_to_seed d (admissible_mod69615_mem hn h24 hd)
  have hle := Nat.le_of_dvd hn h24
  have hm : 69615 ∣ 2 ^ n - 1 := (by decide : 69615 ∣ 2 ^ 24 - 1).trans
    (subfield_mersenne_dvd h24)
  let e := (2 ^ k.val * d) % (2 ^ n - 1)
  have he : e ∈ orbit n d :=
    Finset.mem_image.mpr ⟨k.val, Finset.mem_range.mpr (k.isLt.trans_le hle), rfl⟩
  have hseed : e % 69615 ∈ crt24Seeds := by
    rw [show e % 69615 = (2 ^ k.val * d) % 69615 from Nat.mod_mod_of_dvd _ hm]
    exact hk
  exact ⟨e, he, by simpa only [crt24Seeds, Finset.mem_insert, Finset.mem_singleton] using hseed⟩

theorem admissible_at_twenty_four_has_normalized_unit {d : ℕ}
    (hd : d ∈ (Finset.Icc 1 (2 ^ 24 - 2)).filter
      (fun i => Nat.gcd i (2 ^ 24 - 1) = 1 ∧ diffUnif 24 i = 4)) :
    ∃ e ∈ orbit 24 d, e ∈ crt24NormalizedUnits := by
  obtain ⟨e, he, hs⟩ := admissible_rotation_mod69615 (by decide) (by decide) hd
  have hc := orbit_member_coprime (by decide : 0 < 24) (Finset.mem_filter.mp hd).2.1 he
  have hr := orbit_member_Icc (by decide : 2 ≤ 24) (Finset.mem_filter.mp hd).2.1 he
  have hu : e ≤ 16777214 := (Finset.mem_Icc.mp hr).2
  have hseed : e % 69615 ∈ crt24Seeds := by
    simpa only [crt24Seeds, Finset.mem_insert, Finset.mem_singleton] using hs
  exact ⟨e, he, crt24_mem_normalized_units (by omega) hc hseed⟩

theorem admissible_at_twenty_four_has_pair_representative {d : ℕ}
    (hd : d ∈ (Finset.Icc 1 (2 ^ 24 - 2)).filter
      (fun i => Nat.gcd i (2 ^ 24 - 1) = 1 ∧ diffUnif 24 i = 4)) :
    ∃ e ∈ orbit 24 d, ∃ r ∈ crt24PairRepresentatives,
      (e = r ∨ (e * r) % 16777215 = 1) ∧ diffUnif 24 r = 4 := by
  obtain ⟨e, he, hm⟩ := admissible_at_twenty_four_has_normalized_unit hd
  obtain ⟨r, hr, hcase⟩ := crt24_pair_covers hm
  have hcop := (Finset.mem_filter.mp hd).2.1
  have hde := (Finset.mem_filter.mp hd).2.2
  have ep := (Finset.mem_Icc.mp (orbit_member_Icc (by decide : 2 ≤ 24) hcop he)).1
  have dp := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
  have hdeq : diffUnif 24 e = diffUnif 24 d := by
    obtain ⟨k, _, h⟩ := Finset.mem_image.mp he
    rw [← h]
    exact diffUnif_shift_mod 24 d k (by decide) (by omega) (by omega)
  refine ⟨e, he, r, hr, hcase, ?_⟩
  rcases hcase with h | h
  · rw [← h]
    exact hdeq.trans hde
  · have r0 : r ≠ 0 := by
      rintro rfl
      simp at h
    exact (diffUnif_eq_of_mod_inverse 24 e r (by decide) (by omega) r0 h).symm.trans
      (hdeq.trans hde)

end MathFleet.W23.A401119
