import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.SixExhaustion
import FleetResearch.W23.A401119.Inverse
import Mathlib

/-! Six-point equivalences in the two branches where the expected numbers are
three and one. The Bracken–Leander membership and distinctness proof is reused
from the verified three-orbit lower bound for oeis-a401119 (@max-otc). -/

namespace MathFleet.W23.A401119

open OMA.S_oeis_a401119
open Classical

noncomputable def brackenNamedOrbitFamily (n : ℕ) : Finset (Finset ℕ) :=
  {orbit n (blExponent (n / 4)), orbit n (mersenneInverse n (blExponent (n / 4))),
    orbit n (2 ^ n - 2)}

def ordinaryInverseOrbitFamily (n : ℕ) : Finset (Finset ℕ) :=
  {orbit n (2 ^ n - 2)}

theorem bracken_named_card_subset {k : ℕ} (hk : 3 ≤ k) (ho : Odd k) :
    (brackenNamedOrbitFamily (4 * k)).card = 3 ∧
      brackenNamedOrbitFamily (4 * k) ⊆ canonicalOrbitFamily (4 * k) := by
  classical
  let n := 4*k
  let d := blExponent k
  let e := mersenneInverse n d
  let S := ((Finset.Icc 1 (2^n-2)).filter
    (fun j => Nat.gcd j (2^n-1) = 1 ∧ diffUnif n j = 4)).image (orbit n)
  have hn : 2 ≤ n := by dsimp [n]; omega
  have hq : 4 ≤ 2^n := Nat.pow_le_pow_right (by decide : 0 < 2) hn
  have heven : Even n := ⟨2*k, by dsimp [n]; omega⟩
  have hd : d ∈ Finset.Icc 1 (2^n-2) := bl_exponent_mem_Icc (by omega : 0 < k)
  have hc : Nat.gcd d (2^n-1) = 1 := bl_exponent_gcd ho
  have hf : diffUnif n d = 4 := diffUnif_bl_eq_four (by omega : 0 < k) ho
  have hepos : 0 < e := mersenne_inverse_pos hn hc
  have helt : e < 2^n-1 := mersenne_inverse_lt hn d
  have hep : (d*e) % (2^n-1) = 1 := by
    have h := mersenne_inverse_spec hc
    change (d*e) % (2^n-1) = 1 % (2^n-1) at h
    rwa [Nat.mod_eq_of_lt (mersenne_one_lt hn)] at h
  have hdf := diffUnif_eq_of_mod_inverse n d e (by omega) (Nat.ne_of_gt (Finset.mem_Icc.mp hd).1) (Nat.ne_of_gt hepos) hep
  have h1 : orbit n d ∈ S := Finset.mem_image.mpr ⟨d, Finset.mem_filter.mpr ⟨hd, hc, hf⟩, rfl⟩
  have h2 : orbit n e ∈ S := Finset.mem_image.mpr ⟨e,
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
      mersenne_inverse_coprime hc, hdf.symm.trans hf⟩, rfl⟩
  have h3 : orbit n (2^n-2) ∈ S := Finset.mem_image.mpr ⟨2^n-2,
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, inverse_exponent_gcd hn,
      diffUnif_inverse hn heven⟩, rfl⟩
  have h12 : orbit n d ≠ orbit n e := bl_orbit_ne_mersenne_inverse hk ho
  have h13 : orbit n d ≠ orbit n (2^n-2) := bl_orbit_ne_ordinary_inverse hk
  have h23 : orbit n e ≠ orbit n (2^n-2) := inverse_bl_orbit_ne_ordinary_inverse hk ho
  have hs : ({orbit n d, orbit n e, orbit n (2^n-2)} : Finset (Finset ℕ)) ⊆ S := by
    intro u hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl
    · exact h1
    · exact h2
    · exact h3
  have hcard : ({orbit n d, orbit n e, orbit n (2^n-2)} : Finset (Finset ℕ)).card = 3 := by
    simp [h12,h13,h23]
  have hn4 : (4 * k) / 4 = k := by omega
  have hT : brackenNamedOrbitFamily (4 * k) = {orbit n d, orbit n e, orbit n (2^n-2)} := by
    rw [brackenNamedOrbitFamily, hn4]
  rw [hT]
  exact ⟨hcard, hs⟩

theorem ordinary_inverse_named_subset {n : ℕ} (hn : 2 ≤ n) (he : Even n) :
    ordinaryInverseOrbitFamily n ⊆ canonicalOrbitFamily n := by
  classical
  have hq : 4 ≤ 2^n := Nat.pow_le_pow_right (by decide : 0 < 2) hn
  intro u hu
  have hu' : u = orbit n (2 ^ n - 2) := Finset.mem_singleton.mp hu
  rw [hu']
  exact Finset.mem_image.mpr ⟨2^n-2,
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩,
      inverse_exponent_gcd hn, diffUnif_inverse hn he⟩, rfl⟩

theorem mod_eight_four_count_iff_outsiders {n : ℕ} (hn : 12 ≤ n) (hm : n % 8 = 4) :
    a n = 3 ↔ outsidersHaveSix n (brackenNamedOrbitFamily n) := by
  have h4 : 4 * (n / 4) = n := by omega
  have ho : Odd (n / 4) := Nat.odd_iff.mpr (by omega)
  have hs := bracken_named_card_subset (k := n / 4) (by omega) ho
  rw [h4] at hs
  have he : Even n := Nat.even_iff.mpr (by omega)
  have ht := canonical_count_iff_outsiders (by omega : 0 < n) he
    (brackenNamedOrbitFamily n) hs.2
  rwa [hs.1] at ht

theorem mod_eight_zero_count_iff_outsiders {n : ℕ} (hn : 12 ≤ n) (hm : n % 8 = 0) :
    a n = 1 ↔ outsidersHaveSix n (ordinaryInverseOrbitFamily n) := by
  have he : Even n := Nat.even_iff.mpr (by omega)
  have ht := canonical_count_iff_outsiders (by omega : 0 < n) he
    (ordinaryInverseOrbitFamily n) (ordinary_inverse_named_subset (by omega) he)
  have hc : (ordinaryInverseOrbitFamily n).card = 1 := Finset.card_singleton _
  rwa [hc] at ht

end MathFleet.W23.A401119
