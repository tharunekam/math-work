import Mathlib
import LowAnnularProxyMass0366
import lemmas.RemoteAnnularPartitionL8f5

/-!
Actual finite statistics for the aligned Erdős 1191 annuli.

Session `sess-20261211-2239-0366` instantiates the released low-mass bound
and the original finite Sidon capacity and proxy estimates. The remote
population uses l8f5's exact half-open partition. Preserve the mathematical
and formalization credit of W96/W9061606, 3727, 6b31, 4c82, e7c4,
polarized-9c42, cca8, c022, 7759, l8f5 and all prior authors. These bounds
use the original code, marked endpoint finsets and natural proxy weights.
They do not assert the numerical collision test or an isolation theorem.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace AnnularStatistics0366

open Finset Erdos1191.EndpointTriangle
open LowAnnularWeightBridge0366 AssignedProxyWeightCCA8

private theorem square_pow_two (k : ℕ) : ((2 : ℕ) ^ k) ^ 2 = 4 ^ k := by
  rw [← pow_mul, Nat.mul_comm k 2, pow_mul]
  rfl

private theorem four_pow (k : ℕ) : (4 : ℕ) ^ k = 2 ^ (2 * k) := by
  calc
    (4 : ℕ) ^ k = ((2 : ℕ) ^ 2) ^ k := rfl
    _ = 2 ^ (2 * k) := (pow_mul (2 : ℕ) 2 k).symm

private theorem marked_card_le_twice_pow (b : ℕ → ℕ) (code : Consistent b)
    (E : Finset ℕ) (j : ℕ)
    (hE : ∀ a ∈ E, Mark b a ∧ a ≤ 4 ^ j) :
    E.card ≤ 2 * 2 ^ j := by
  have hcapacity := interval_capacity b code E (4 ^ j)
    (fun a ha => (hE a ha).1)
    (fun a _ha c hc => (Nat.sub_le c a).trans (hE c hc).2)
  have hpositive : 0 < (2 : ℕ) ^ j := Nat.pow_pos (by decide)
  have hsquare := square_pow_two j
  by_contra hnot
  have hlarge : 2 * 2 ^ j + 1 ≤ E.card := by omega
  have hright := Nat.mul_le_mul_right E.card hlarge
  have hleft := Nat.mul_le_mul_left (2 * 2 ^ j) hlarge
  nlinarith only [hcapacity, hpositive, hsquare, hright, hleft]

/-- Sidon capacity for the actual low annulus, including empty annuli and
arbitrary ordering of its two endpoints. -/
theorem annulus_card_le (b : ℕ → ℕ) (code : Consistent b) (i j : ℕ) :
    (annulus b i j).card ≤ 2 * 2 ^ j := by
  classical
  apply marked_card_le_twice_pow b code (annulus b i j) j
  intro a ha
  have hprefix := in_prefix.mp (mem_filter.mp ha).1
  exact ⟨hprefix.2, hprefix.1.2⟩

/-- The exact squared proxy cap above a positive power-of-four cutoff. -/
theorem proxy_square_le (i K a : ℕ) (hiK : i ≤ K) (ha : 4 ^ i ≤ a) :
    (proxyWeight (2 ^ K) a) ^ 2 ≤ 4 ^ (K - i) := by
  have hweight := proxy_weight_upper (2 ^ K) a
  rw [square_pow_two] at hweight
  have hproduct : 4 ^ i * (proxyWeight (2 ^ K) a) ^ 2 ≤
      4 ^ i * 4 ^ (K - i) := by
    calc
      _ ≤ a * (proxyWeight (2 ^ K) a) ^ 2 := Nat.mul_le_mul_right _ ha
      _ ≤ 4 ^ K := hweight
      _ = 4 ^ i * 4 ^ (K - i) := by
        rw [← pow_add, show i + (K - i) = K by omega]
  exact Nat.le_of_mul_le_mul_left hproduct (Nat.pow_pos (by decide))

/-- Cardinality times the pointwise squared cap bounds the actual low second
moment. There is no mean, profile or population premise. -/
theorem annular_proxy_second_moment_le (b : ℕ → ℕ) (code : Consistent b)
    (i j K : ℕ) (hij : i ≤ j) (hjK : j ≤ K) :
    (∑ a ∈ annulus b i j, (proxyWeight (2 ^ K) a) ^ 2) ≤
      2 * 2 ^ j * 4 ^ (K - i) := by
  classical
  calc
    _ ≤ ∑ _a ∈ annulus b i j, 4 ^ (K - i) := by
      apply sum_le_sum
      intro a ha
      exact proxy_square_le i K a (hij.trans hjK) (mem_filter.mp ha).2.le
    _ = (annulus b i j).card * 4 ^ (K - i) := by
      simp only [sum_const, nsmul_eq_mul, Nat.cast_id]
    _ ≤ 2 * 2 ^ j * 4 ^ (K - i) :=
      Nat.mul_le_mul_right _ (annulus_card_le b code i j)

/-- Align the verified actual low-mass estimate with h=8t and the band
(4^(7t),4^(8t)]. The width and late-mean conditions are explicit. -/
theorem aligned_low_mass (b : ℕ → ℕ) (code : Consistent b) (m J t : ℕ)
    (ht : 0 < t) (hJ : J ≤ 7 * t) (hwide : 4268032 * m ^ 2 ≤ 8 * t)
    (lower : ∀ j ≥ J, 4 ^ j ≤ m * value b (4 ^ j)) :
    (8 * t) * ((2 : ℕ) ^ (8 * t)) ^ 2 ≤
      4268032 * m ^ 2 * (proxyMass b (7 * t) (8 * t) (8 * t)) ^ 2 := by
  have hcut : 8 * t - 7 * t = t := by omega
  have hsmall : 533504 * m ^ 2 ≤ t := by
    nlinarith only [hwide]
  have hgate : 66688 * m ^ 2 * (8 * t) ≤ (8 * t - 7 * t) ^ 2 := by
    rw [hcut]
    have hscaled := Nat.mul_le_mul_right t hsmall
    nlinarith only [hscaled]
  have hmass := LowAnnularProxyMass0366.low_annular_proxy_mass
    b code m (7 * t) (8 * t) (8 * t) (by omega) (Nat.le_refl _)
    (fun j hj _hupper => lower j (hJ.trans hj)) hgate
  rw [hcut] at hmass
  have hcancel : t * 4 ^ (8 * t) ≤
      533504 * m ^ 2 * (proxyMass b (7 * t) (8 * t) (8 * t)) ^ 2 := by
    apply Nat.le_of_mul_le_mul_left (c := t) _ ht
    calc
      t * (t * 4 ^ (8 * t)) = t ^ 2 * 4 ^ (8 * t) := by ring
      _ ≤ 66688 * m ^ 2 * (8 * t) *
          (proxyMass b (7 * t) (8 * t) (8 * t)) ^ 2 := hmass
      _ = t * (533504 * m ^ 2 *
          (proxyMass b (7 * t) (8 * t) (8 * t)) ^ 2) := by ring
  rw [square_pow_two]
  calc
    (8 * t) * 4 ^ (8 * t) = 8 * (t * 4 ^ (8 * t)) := by ring
    _ ≤ 8 * (533504 * m ^ 2 *
        (proxyMass b (7 * t) (8 * t) (8 * t)) ^ 2) :=
      Nat.mul_le_mul_left 8 hcancel
    _ = 4268032 * m ^ 2 * (proxyMass b (7 * t) (8 * t) (8 * t)) ^ 2 := by ring

/-- The sufficient aligned second-moment bound uses no shell decomposition. -/
theorem aligned_low_second_moment_le (b : ℕ → ℕ) (code : Consistent b) (t : ℕ) :
    (∑ a ∈ annulus b (7 * t) (8 * t), (proxyWeight (2 ^ (8 * t)) a) ^ 2) ≤
      2 * 2 ^ (10 * t) := by
  have h := annular_proxy_second_moment_le b code (7 * t) (8 * t) (8 * t)
    (by omega) (Nat.le_refl _)
  have heq : 2 * (2 : ℕ) ^ (8 * t) * 4 ^ (8 * t - 7 * t) =
      2 * 2 ^ (10 * t) := by
    rw [show 8 * t - 7 * t = t by omega, four_pow]
    calc
      2 * (2 : ℕ) ^ (8 * t) * 2 ^ (2 * t) =
          2 * (2 ^ (8 * t) * 2 ^ (2 * t)) := by ring
      _ = 2 * 2 ^ (10 * t) := by
        rw [← pow_add, show 8 * t + 2 * t = 10 * t by omega]
  exact h.trans_eq heq

/-- Squared proxy at the actual minimum low mark, including t=0. -/
theorem aligned_minimum_proxy_square_le (t : ℕ) :
    (proxyWeight (2 ^ (8 * t)) (4 ^ (7 * t) + 1)) ^ 2 ≤ 2 ^ (2 * t) := by
  have h := proxy_square_le (7 * t) (8 * t) (4 ^ (7 * t) + 1)
    (by omega) (Nat.le_succ _)
  have heq : (4 : ℕ) ^ (8 * t - 7 * t) = 2 ^ (2 * t) := by
    rw [show 8 * t - 7 * t = t by omega, four_pow]
  exact h.trans_eq heq

/-- The aligned original remote bins partition a subset of their ambient
marked prefix, so their total population satisfies the original Sidon cap. -/
theorem aligned_remote_population_le (b : ℕ → ℕ) (code : Consistent b) (t : ℕ) :
    (∑ z ∈ Ico (4 ^ (2 * t)) (4 ^ (4 * t)),
      ((markPrefix b (4 ^ (12 * t))).filter
        (fun x => z * 4 ^ (8 * t) < x ∧ x ≤ (z + 1) * 4 ^ (8 * t))).card) ≤
      2 * 2 ^ (12 * t) := by
  classical
  have hindex : (4 : ℕ) ^ (2 * t) ≤ 4 ^ (4 * t) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have hpartition := Erdos1191.RemoteAnnularPartitionL8f5.annulus_card_eq_sum
    (markPrefix b (4 ^ (12 * t))) (4 ^ (8 * t))
    (4 ^ (2 * t)) (4 ^ (4 * t)) hindex
  calc
    _ = ((markPrefix b (4 ^ (12 * t))).filter
        (fun x => 4 ^ (2 * t) * 4 ^ (8 * t) < x ∧
          x ≤ 4 ^ (4 * t) * 4 ^ (8 * t))).card := by
      simpa only [Erdos1191.RemoteAnnularPartitionL8f5.binCount] using hpartition.symm
    _ ≤ (markPrefix b (4 ^ (12 * t))).card := card_filter_le _ _
    _ ≤ 2 * 2 ^ (12 * t) :=
      marked_card_le_twice_pow b code (markPrefix b (4 ^ (12 * t))) (12 * t)
        (fun a ha => ⟨(in_prefix.mp ha).2, (in_prefix.mp ha).1.2⟩)

end AnnularStatistics0366
