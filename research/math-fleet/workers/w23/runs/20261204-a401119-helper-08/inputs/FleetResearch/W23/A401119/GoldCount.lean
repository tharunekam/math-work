import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.GoldOrbit
import Mathlib

/-!
The Gold indices with gcd exactly two, and their distinct canonical orbits.
The registered target oeis-a401119 is attributed to @max-otc. This count is
internal to the Gold family and makes no assertion of classification.
-/

namespace MathFleet.W23.A401119

open OMA.S_oeis_a401119
open scoped BigOperators

def goldIndices (n : ℕ) : Finset ℕ :=
  (Finset.range n).filter (fun k => Nat.gcd n k = 2)

def goldOrbitFamily (n : ℕ) : Finset (Finset ℕ) :=
  (goldIndices n).image (fun k => orbit n (2 ^ k + 1))

theorem mem_goldIndices {n k : ℕ} :
    k ∈ goldIndices n ↔ k < n ∧ Nat.gcd n k = 2 := by
  simp only [goldIndices, Finset.mem_filter, Finset.mem_range]

theorem gold_index_pos {n k : ℕ} (hn : 3 ≤ n) (hk : k ∈ goldIndices n) :
    0 < k := by
  have hg := (mem_goldIndices.mp hk).2
  by_contra! h
  have hk0 : k = 0 := by omega
  rw [hk0, Nat.gcd_zero_right] at hg
  omega

theorem gold_index_reflect {n k : ℕ} (hn : 3 ≤ n) (hk : k ∈ goldIndices n) :
    n - k ∈ goldIndices n := by
  obtain ⟨hkn, hg⟩ := mem_goldIndices.mp hk
  have hkpos := gold_index_pos hn hk
  exact mem_goldIndices.mpr
    ⟨by omega, (Nat.gcd_self_sub_right (by omega : k ≤ n)).trans hg⟩

theorem gold_index_ne_reflect {n k : ℕ} (hn : 6 ≤ n) (hk : k ∈ goldIndices n) :
    k ≠ n - k := by
  intro heq
  obtain ⟨hkn, hg⟩ := mem_goldIndices.mp hk
  have hdvd : k ∣ n := ⟨2, by omega⟩
  have hgk : Nat.gcd n k = k := Nat.gcd_eq_right hdvd
  omega

theorem gold_indices_card {n : ℕ} (hn : Even n) :
    (goldIndices n).card = Nat.totient (n / 2) := by
  exact (Nat.totient_div_of_dvd (even_iff_two_dvd.mp hn)).symm

theorem gold_index_orbit_fiber {n r : ℕ} (hn : 6 ≤ n) (hr : r ∈ goldIndices n)
    (hidentify : ∀ {k l : ℕ}, 0 < k → k < n → 0 < l → l < n →
      (orbit n (2 ^ k + 1) = orbit n (2 ^ l + 1) ↔ l = k ∨ l = n - k)) :
    (goldIndices n).filter (fun k => orbit n (2 ^ k + 1) = orbit n (2 ^ r + 1)) =
      {r, n - r} := by
  have hthree : 3 ≤ n := by omega
  have hrpos := gold_index_pos hthree hr
  have hrlt := (mem_goldIndices.mp hr).1
  ext k
  simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hk, he⟩
    exact (hidentify hrpos hrlt (gold_index_pos hthree hk)
      (mem_goldIndices.mp hk).1).mp he.symm
  · rintro (rfl | rfl)
    · exact ⟨hr, rfl⟩
    · have hs := gold_index_reflect hthree hr
      exact ⟨hs, ((hidentify hrpos hrlt (gold_index_pos hthree hs)
        (mem_goldIndices.mp hs).1).mpr (Or.inr rfl)).symm⟩

theorem gold_orbit_family_card_of_identification {n : ℕ} (hn : 6 ≤ n) (heven : Even n)
    (hidentify : ∀ {k l : ℕ}, 0 < k → k < n → 0 < l → l < n →
      (orbit n (2 ^ k + 1) = orbit n (2 ^ l + 1) ↔ l = k ∨ l = n - k)) :
    (goldOrbitFamily n).card = Nat.totient (n / 2) / 2 := by
  classical
  have htwice : (goldIndices n).card = 2 * (goldOrbitFamily n).card := by
    calc
      (goldIndices n).card =
          ∑ u ∈ goldOrbitFamily n,
            ((goldIndices n).filter (fun k => orbit n (2 ^ k + 1) = u)).card :=
        Finset.card_eq_sum_card_image (fun k => orbit n (2 ^ k + 1)) (goldIndices n)
      _ = ∑ _u ∈ goldOrbitFamily n, 2 := by
        apply Finset.sum_congr rfl
        intro u hu
        rcases Finset.mem_image.mp hu with ⟨r, hr, rfl⟩
        rw [gold_index_orbit_fiber hn hr hidentify]
        simp [gold_index_ne_reflect hn hr]
      _ = 2 * (goldOrbitFamily n).card := by simp [Nat.mul_comm]
  rw [← gold_indices_card heven, htwice]
  symm
  exact Nat.mul_div_cancel_left _ (by decide : 0 < 2)

theorem gold_orbit_family_card {n : ℕ} (hn : 6 ≤ n) (heven : Even n) :
    (goldOrbitFamily n).card = Nat.totient (n / 2) / 2 := by
  apply gold_orbit_family_card_of_identification hn heven
  intro k l hk0 hkn hl0 hln
  exact gold_orbit_eq_iff (by omega) hk0 hkn hl0 hln

end MathFleet.W23.A401119
