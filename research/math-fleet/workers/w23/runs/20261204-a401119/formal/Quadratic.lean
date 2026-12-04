import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.GoldClassification
import FleetResearch.W23.A401119.BinaryOrbit
import Mathlib

namespace MathFleet.W23.A401119

open OMA.S_oeis_a401119

theorem shifted_gold_unit_du_four_iff {n i j : ℕ} (hn : 2 ≤ n) (he : Even n)
    (hij : i ≤ j) :
    Nat.gcd (2^i+2^j) (2^n-1) = 1 ∧ diffUnif n (2^i+2^j) = 4 ↔
      Nat.gcd n (j-i) = 2 ∧ Odd (n/2) := by
  have hsplit : 2^i+2^j = 2^i*(2^(j-i)+1) := by
    rw [mul_add, mul_one, ← pow_add, show i + (j-i) = j by omega, add_comm]
  rw [hsplit, diffUnif_frobenius]
  have ht := (two_coprime_mersenne (by omega : 0 < n)).pow_left i
  have hu : Nat.gcd (2^i*(2^(j-i)+1)) (2^n-1) = 1 ↔
      Nat.gcd (2^(j-i)+1) (2^n-1) = 1 := by
    change Nat.Coprime (2^i*(2^(j-i)+1)) (2^n-1) ↔ Nat.Coprime (2^(j-i)+1) (2^n-1)
    rw [Nat.coprime_mul_iff_left, and_iff_right ht]
  rw [hu]
  exact gold_unit_du_four_iff hn he

theorem two_bits_expand {d : ℕ} (hd : binaryWeight d = 2) :
    ∃ i j : ℕ, i ≤ j ∧ d=2^i+2^j := by
  have hlen : d.bitIndices.length=2 := hd
  obtain ⟨i,j,hij⟩ := List.length_eq_two.mp hlen
  have hs := Nat.sum_map_two_pow_bitIndices d
  rw [hij] at hs
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hs
  rcases le_total i j with h | h
  · exact ⟨i,j,h,hs.symm⟩
  · exact ⟨j,i,h,hs.symm.trans (Nat.add_comm _ _)⟩

theorem quadratic_unit_four_forces_odd_half {n d : ℕ} (hn : 2 ≤ n) (he : Even n)
    (hw : binaryWeight d = 2) (hc : Nat.gcd d (2^n-1) = 1) (hd : diffUnif n d = 4) :
    Odd (n/2) := by
  obtain ⟨i,j,hij,rfl⟩ := two_bits_expand hw
  exact ((shifted_gold_unit_du_four_iff hn he hij).mp ⟨hc,hd⟩).2

theorem no_quadratic_unit_four_of_four_dvd {n d : ℕ} (hn : 2 ≤ n) (hfour : 4 ∣ n)
    (hw : binaryWeight d = 2) (hc : Nat.gcd d (2^n-1) = 1) :
    diffUnif n d ≠ 4 := by
  intro hd
  have he : Even n := Nat.even_iff.mpr (by omega)
  have hh := Nat.odd_iff.mp (quadratic_unit_four_forces_odd_half hn he hw hc hd)
  omega

end MathFleet.W23.A401119
