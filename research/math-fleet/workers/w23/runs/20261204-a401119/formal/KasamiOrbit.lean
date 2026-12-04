import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.BinaryOrbit
import FleetResearch.W23.A401119.GoldCount
import FleetResearch.W23.A401119.KasamiAlgebra
import Mathlib

/-!
Finite counting of the Kasami orbit candidates for the registered @max-otc
problem oeis-a401119. No differential-uniformity upper bound is assumed
or claimed: this module counts the candidate family itself.
-/

namespace MathFleet.W23.A401119

open OMA.S_oeis_a401119

def kasamiOrbitFamily (n : ℕ) : Finset (Finset ℕ) :=
  (goldIndices n).image (fun k => orbit n (kasamiExponent k))

theorem kasami_reflect_mod {n k : ℕ} (hk : k ≤ n) :
    Nat.ModEq (2 ^ n - 1) (2 ^ (2 * k) * kasamiExponent (n - k)) (kasamiExponent k) := by
  have hlin : Nat.ModEq (2 ^ n - 1)
      (2 ^ (2 * k) * 2 ^ (n - k)) (2 ^ k) := by
    rw [← pow_add, show 2 * k + (n - k) = n + k by omega, pow_add]
    simpa only [one_mul] using (power_period n).mul_right (2 ^ k)
  have hsq : Nat.ModEq (2 ^ n - 1) (2 ^ (2 * k) * 2 ^ (2 * (n - k))) 1 := by
    rw [← pow_add, show 2 * k + 2 * (n - k) = n * 2 by omega, pow_mul]
    simpa only [one_pow] using (power_period n).pow 2
  have hsum : Nat.ModEq (2 ^ n - 1)
      (2 ^ (2 * k) * kasamiExponent (n - k) + 2 ^ (2 * k) * 2 ^ (n - k))
      (kasamiExponent k + 2 ^ k) := by
    rw [← Nat.mul_add, kasami_exponent_add, kasami_exponent_add, Nat.mul_add, Nat.mul_one]
    simpa only [Nat.add_comm 1 (2 ^ (2 * k))] using hsq.add_right (2 ^ (2 * k))
  exact hlin.add_right_cancel hsum

theorem kasami_orbit_reflect {n k : ℕ} (hn : 0 < n) (hk : k ≤ n) :
    orbit n (kasamiExponent (n - k)) = orbit n (kasamiExponent k) := by
  have hm : kasamiExponent k % (2 ^ n - 1) ∈ orbit n (kasamiExponent (n - k)) := by
    apply Finset.mem_image.mpr
    refine ⟨(2 * k) % n, Finset.mem_range.mpr (Nat.mod_lt _ hn), ?_⟩
    exact (power_index_remainder n (kasamiExponent (n - k)) (2 * k)).symm.trans
      (kasami_reflect_mod hk)
  simpa only [orbit_mod_base] using (orbit_eq_of_mem hn hm).symm

theorem kasami_small_representative {n k : ℕ} (hn : 6 ≤ n) (hk : k ∈ goldIndices n) :
    ∃ j ∈ goldIndices n, 0 < j ∧ 2 * j < n ∧ (j = k ∨ j = n - k) ∧
      orbit n (kasamiExponent j) = orbit n (kasamiExponent k) := by
  obtain ⟨hkn, _⟩ := mem_goldIndices.mp hk
  have hp := gold_index_pos (by omega : 3 ≤ n) hk
  have hne := gold_index_ne_reflect hn hk
  by_cases hsmall : k < n - k
  · exact ⟨k, hk, hp, by omega, Or.inl rfl, rfl⟩
  · exact ⟨n - k, gold_index_reflect (by omega) hk, by omega, by omega, Or.inr rfl,
      kasami_orbit_reflect (by omega) (by omega)⟩

theorem kasami_small_lt_modulus {n k : ℕ} (hn : 2 ≤ n) (hk : 2 * k < n) :
    kasamiExponent k < 2 ^ n - 1 := by
  have hlt := power_lt_modulus hn hk
  have hp : 0 < 2 ^ k := pow_pos (by decide : 0 < 2) k
  have ha := kasami_exponent_add k
  omega

theorem kasami_weight_of_orbit_equality {n k d : ℕ} (hn : 2 ≤ n) (hk : 0 < k)
    (hkn : 2 * k < n) (hd : d < 2 ^ n - 1) (heq : orbit n (kasamiExponent k) = orbit n d) :
    k + 1 = binaryWeight d := by
  have hklt := kasami_small_lt_modulus hn hkn
  have hself : kasamiExponent k ∈ orbit n (kasamiExponent k) := by
    apply Finset.mem_image.mpr
    refine ⟨0, Finset.mem_range.mpr (by omega), ?_⟩
    simp only [pow_zero, one_mul, Nat.mod_eq_of_lt hklt]
  rw [heq] at hself
  have hw := binary_weight_of_orbit_mem hn hd hself
  rw [show binaryWeight (kasamiExponent k) = k + 1 from binary_weight_kasami hk] at hw
  exact hw

theorem kasami_orbit_eq_iff {n k l : ℕ} (hn : 6 ≤ n) (hk : k ∈ goldIndices n)
    (hl : l ∈ goldIndices n) : orbit n (kasamiExponent k) = orbit n (kasamiExponent l) ↔
      l = k ∨ l = n - k := by
  constructor
  · intro he
    obtain ⟨i, _hi, hip, hin, hir, hie⟩ := kasami_small_representative hn hk
    obtain ⟨j, _hj, hjp, hjn, hjr, hje⟩ := kasami_small_representative hn hl
    have hsmall := hie.trans (he.trans hje.symm)
    have hw := kasami_weight_of_orbit_equality (by omega) hip hin
      (kasami_small_lt_modulus (by omega) hjn) hsmall
    rw [show binaryWeight (kasamiExponent j) = j + 1 from binary_weight_kasami hjp] at hw
    have hkn := (mem_goldIndices.mp hk).1
    have hln := (mem_goldIndices.mp hl).1
    omega
  · rintro (rfl | rfl)
    · rfl
    · exact (kasami_orbit_reflect (by omega) (Nat.le_of_lt (mem_goldIndices.mp hk).1)).symm

theorem index_image_card_eq_of_kernel {B C : Type*} [DecidableEq B] [DecidableEq C]
    (s : Finset ℕ) (f : ℕ → B) (g : ℕ → C)
    (hker : ∀ i ∈ s, ∀ j ∈ s, f i = f j ↔ g i = g j) :
    (s.image f).card = (s.image g).card := by
  classical
  let rep (u : B) (hu : u ∈ s.image f) : ℕ := (Finset.mem_image.mp hu).choose
  have hrep (u : B) (hu : u ∈ s.image f) : rep u hu ∈ s ∧ f (rep u hu) = u :=
    (Finset.mem_image.mp hu).choose_spec
  apply Finset.card_bij (fun u hu => g (rep u hu))
  · intro u hu
    exact Finset.mem_image.mpr ⟨rep u hu, (hrep u hu).1, rfl⟩
  · intro u hu v hv h
    exact (hrep u hu).2.symm.trans (((hker _ (hrep u hu).1 _ (hrep v hv).1).mpr h).trans
      (hrep v hv).2)
  · intro v hv
    rcases Finset.mem_image.mp hv with ⟨k, hk, rfl⟩
    have hu : f k ∈ s.image f := Finset.mem_image.mpr ⟨k, hk, rfl⟩
    exact ⟨f k, hu, (hker _ (hrep _ hu).1 _ hk).mp (hrep _ hu).2⟩

theorem kasami_orbit_family_card {n : ℕ} (hn : 6 ≤ n) (heven : Even n) :
    (kasamiOrbitFamily n).card = Nat.totient (n / 2) / 2 := by
  calc
    (kasamiOrbitFamily n).card = (goldOrbitFamily n).card := by
      apply index_image_card_eq_of_kernel (goldIndices n)
        (fun k => orbit n (kasamiExponent k)) (fun k => orbit n (2 ^ k + 1))
      intro k hk l hl
      exact (kasami_orbit_eq_iff hn hk hl).trans (gold_orbit_eq_iff (by omega)
        (gold_index_pos (by omega) hk) (mem_goldIndices.mp hk).1
        (gold_index_pos (by omega) hl) (mem_goldIndices.mp hl).1).symm
    _ = Nat.totient (n / 2) / 2 := gold_orbit_family_card hn heven

theorem kasami_gold_orbit_disjoint {n : ℕ} (hn : 6 ≤ n) :
    Disjoint (kasamiOrbitFamily n) (goldOrbitFamily n) := by
  apply Finset.disjoint_left.mpr
  intro u hkas hgold
  rcases Finset.mem_image.mp hkas with ⟨k, hk, rfl⟩
  rcases Finset.mem_image.mp hgold with ⟨l, hl, he⟩
  obtain ⟨j, hj, hjp, hjn, _, hje⟩ := kasami_small_representative hn hk
  have hlt := (Finset.mem_Icc.mp (gold_exponent_mem_Icc (by omega : 3 ≤ n)
    (mem_goldIndices.mp hl).1)).2
  have hq : 4 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ n)
  have hw := kasami_weight_of_orbit_equality (by omega) hjp hjn
    (by omega : 2 ^ l + 1 < 2 ^ n - 1) (hje.trans he.symm)
  rw [binary_weight_gold (gold_index_pos (by omega) hl)] at hw
  have hjg := (mem_goldIndices.mp hj).2
  have htwo : 2 ∣ j := hjg ▸ Nat.gcd_dvd_right n j
  omega

theorem binary_weight_inverse_exponent {n : ℕ} (hn : 0 < n) :
    binaryWeight (2 ^ n - 2) = n - 1 := by
  have hp : 0 < 2 ^ (n - 1) := pow_pos (by decide : 0 < 2) _
  have hq : 2 ^ n = 2 ^ (n - 1) * 2 := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ n)]
  rw [show 2 ^ n - 2 = 2 * (2 ^ (n - 1) - 1) by omega,
    binary_weight_double, binary_weight_mersenne]

theorem inverse_orbit_not_mem_kasami_family {n : ℕ} (hn : 6 ≤ n) :
    orbit n (2 ^ n - 2) ∉ kasamiOrbitFamily n := by
  intro h
  rcases Finset.mem_image.mp h with ⟨k, hk, he⟩
  obtain ⟨j, _hj, hjp, hjn, _, hje⟩ := kasami_small_representative hn hk
  have hq : 4 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ n)
  have hw := kasami_weight_of_orbit_equality (by omega) hjp hjn
    (by omega : 2 ^ n - 2 < 2 ^ n - 1) (hje.trans he)
  rw [binary_weight_inverse_exponent (by omega)] at hw
  omega

end MathFleet.W23.A401119
