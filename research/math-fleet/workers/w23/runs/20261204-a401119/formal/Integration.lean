import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.FiberScaling
import FleetResearch.W23.A401119.Orbit
import FleetResearch.W23.A401119.Inverse
import Mathlib

namespace MathFleet.W23.A401119

open Classical

open OMA.S_oeis_a401119
open scoped BigOperators

theorem self_mem_orbit {n d : ℕ} (hn : 0 < n) (hd : d < 2 ^ n - 1) :
    d ∈ orbit n d := by
  apply Finset.mem_image.mpr
  refine ⟨0, Finset.mem_range.mpr hn, ?_⟩
  simp only [pow_zero, one_mul, Nat.mod_eq_of_lt hd]

theorem orbit_partition_card (s : Finset ℕ) {n : ℕ} (hn : 2 ≤ n)
    (hbound : ∀ d ∈ s, d < 2 ^ n - 1)
    (hcop : ∀ d ∈ s, Nat.gcd d (2 ^ n - 1) = 1)
    (hstable : ∀ d ∈ s, orbit n d ⊆ s) :
    s.card = n * (s.image (orbit n)).card := by
  classical
  have hnpos : 0 < n := by omega
  have hdisjoint : (↑(s.image (orbit n)) : Set (Finset ℕ)).PairwiseDisjoint id := by
    intro u hu v hv huv
    rcases Finset.mem_image.mp hu with ⟨d, hd, rfl⟩
    rcases Finset.mem_image.mp hv with ⟨e, he, rfl⟩
    rcases orbit_eq_or_disjoint (n := n) (d := d) (e := e) hnpos with h | h
    · exact (huv h).elim
    · exact h
  have hunion : (s.image (orbit n)).biUnion id = s := by
    ext x
    constructor
    · intro hx
      rcases Finset.mem_biUnion.mp hx with ⟨u, hu, hxu⟩
      rcases Finset.mem_image.mp hu with ⟨d, hd, rfl⟩
      exact hstable d hd hxu
    · intro hx
      apply Finset.mem_biUnion.mpr
      refine ⟨orbit n x, Finset.mem_image.mpr ⟨x, hx, rfl⟩, ?_⟩
      exact self_mem_orbit hnpos (hbound x hx)
  calc
    s.card = ((s.image (orbit n)).biUnion id).card :=
      congrArg Finset.card hunion.symm
    _ = ∑ u ∈ s.image (orbit n), u.card := Finset.card_biUnion hdisjoint
    _ = ∑ _u ∈ s.image (orbit n), n := by
      apply Finset.sum_congr rfl
      intro u hu
      rcases Finset.mem_image.mp hu with ⟨d, hd, rfl⟩
      exact orbit_card hn (hcop d hd)
    _ = n * (s.image (orbit n)).card := by
      simp [Nat.mul_comm]

theorem orbit_image_card_eq_div (s : Finset ℕ) {n : ℕ} (hn : 2 ≤ n)
    (hbound : ∀ d ∈ s, d < 2 ^ n - 1)
    (hcop : ∀ d ∈ s, Nat.gcd d (2 ^ n - 1) = 1)
    (hstable : ∀ d ∈ s, orbit n d ⊆ s) :
    (s.image (orbit n)).card = s.card / n := by
  rw [orbit_partition_card s hn hbound hcop hstable]
  symm
  exact Nat.mul_div_cancel_left _ (by omega)

theorem diffUnif_eq_of_mem_orbit {n d e : ℕ} (hn : 2 ≤ n)
    (hd : Nat.gcd d (2 ^ n - 1) = 1) (hdpos : 0 < d)
    (he : e ∈ orbit n d) :
    diffUnif n e = diffUnif n d := by
  have hepos : 0 < e := (Finset.mem_Icc.mp (orbit_member_Icc hn hd he)).1
  obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp he
  exact diffUnif_shift_mod n d k (by omega) (by omega) (by omega)

theorem admissible_orbit_stable {n : ℕ} (hn : 2 ≤ n) (d : ℕ)
    (hd : d ∈ (Finset.Icc 1 (2 ^ n - 2)).filter
      (fun d => Nat.gcd d (2 ^ n - 1) = 1 ∧ diffUnif n d = 4)) :
    orbit n d ⊆ (Finset.Icc 1 (2 ^ n - 2)).filter
      (fun e => Nat.gcd e (2 ^ n - 1) = 1 ∧ diffUnif n e = 4) := by
  intro e he
  obtain ⟨hdrange, hdcop, hdunif⟩ := Finset.mem_filter.mp hd
  refine Finset.mem_filter.mpr
    ⟨orbit_member_Icc hn hdcop he, orbit_member_coprime (by omega) hdcop he, ?_⟩
  exact (diffUnif_eq_of_mem_orbit hn hdcop
    (Finset.mem_Icc.mp hdrange).1 he).trans hdunif

theorem admissible_card_eq_mul_a {n : ℕ} (hn : 2 ≤ n) :
    ((Finset.Icc 1 (2 ^ n - 2)).filter
      (fun d => Nat.gcd d (2 ^ n - 1) = 1 ∧ diffUnif n d = 4)).card =
      n * a n := by
  unfold a
  apply orbit_partition_card _ hn
  · intro d hd
    have h := Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1
    omega
  · intro d hd
    exact (Finset.mem_filter.mp hd).2.1
  · exact admissible_orbit_stable hn

theorem a_eq_admissible_card_div {n : ℕ} (hn : 2 ≤ n) :
    a n = ((Finset.Icc 1 (2 ^ n - 2)).filter
      (fun d => Nat.gcd d (2 ^ n - 1) = 1 ∧ diffUnif n d = 4)).card / n := by
  rw [admissible_card_eq_mul_a hn]
  symm
  exact Nat.mul_div_cancel_left _ (by omega)

theorem n_dvd_admissible_card {n : ℕ} (hn : 2 ≤ n) :
    n ∣ ((Finset.Icc 1 (2 ^ n - 2)).filter
      (fun d => Nat.gcd d (2 ^ n - 1) = 1 ∧ diffUnif n d = 4)).card := by
  exact ⟨a n, admissible_card_eq_mul_a hn⟩


/- Integration of the inverse-exponent baseline for the exact oeis-a401119
definition attributed to @max-otc. No classification assertion is used here. -/

theorem inverse_exponent_mem_Icc {n : ℕ} (hn : 2 ≤ n) :
    2 ^ n - 2 ∈ Finset.Icc 1 (2 ^ n - 2) := by
  have hfour : 4 ≤ 2 ^ n := by
    simpa using (Nat.pow_le_pow_right (by decide : 0 < 2) hn)
  exact Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩

theorem inverse_exponent_admissible {n : ℕ} (hn : 2 ≤ n) (heven : Even n) :
    2 ^ n - 2 ∈ (Finset.Icc 1 (2 ^ n - 2)).filter
      (fun d => Nat.gcd d (2 ^ n - 1) = 1 ∧ diffUnif n d = 4) := by
  classical
  exact Finset.mem_filter.mpr
    ⟨inverse_exponent_mem_Icc hn, inverse_exponent_gcd hn, diffUnif_inverse hn heven⟩

theorem inverse_orbit_mem {n : ℕ} (hn : 2 ≤ n) (heven : Even n) :
    orbit n (2 ^ n - 2) ∈
      ((Finset.Icc 1 (2 ^ n - 2)).filter
        (fun d => Nat.gcd d (2 ^ n - 1) = 1 ∧ diffUnif n d = 4)).image (orbit n) := by
  classical
  exact Finset.mem_image.mpr
    ⟨2 ^ n - 2, inverse_exponent_admissible hn heven, rfl⟩

theorem inverse_orbit_card {n : ℕ} (hn : 2 ≤ n) :
    (orbit n (2 ^ n - 2)).card = n :=
  orbit_card hn (inverse_exponent_gcd hn)

theorem one_le_a {n : ℕ} (hn : 2 ≤ n) (heven : Even n) :
    1 ≤ a n := by
  classical
  unfold a
  exact Finset.card_pos.mpr ⟨orbit n (2 ^ n - 2), inverse_orbit_mem hn heven⟩

end MathFleet.W23.A401119
