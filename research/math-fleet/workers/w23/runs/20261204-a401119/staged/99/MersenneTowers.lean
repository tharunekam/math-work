import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.TowerField
import FleetResearch.W23.A401119.TowerReciprocal
import FleetResearch.W23.A401119.TowerDirection
import Mathlib

namespace MathFleet.W23.A401119

section

open OMA.S_oeis_a401119

theorem mersenne_prime_half_fixed {m : ℕ} (hm : 3 ≤ m) (ho : Odd m) (hp : (2^m-1).Prime) :
    onlyOrdinaryReciprocalFixed (2*m) := by
  intro d hd hfix
  obtain ⟨hI,hc,hD⟩:=Finset.mem_filter.mp hd
  have hd0:=Nat.ne_of_gt (Finset.mem_Icc.mp hI).1
  have hdiv : m ∣ 2*m:=dvd_mul_left _ _
  obtain ⟨k,_,h⟩:=parity_self_orbit_square_power (by omega : 0 < 2*m) hc hfix
  obtain ⟨j,hj,hjmod⟩:=halve_odd_rotation_index (by omega : 0 < m) ho k
  have hper (i : ℕ) : Nat.ModEq (2^m-1) (2^i) (2^(i%m)) := by
    simpa only [Nat.ModEq,Nat.mul_one] using power_index_remainder m 1 i
  have he : Nat.ModEq (2^m-1) (2^k) (2^(2*j)) := by
    calc
      2^k ≡ 2^(k%m) [MOD 2^m-1] := hper k
      _ ≡ 2^((2*j)%m) [MOD 2^m-1] := by rw [hjmod]
      _ ≡ 2^(2*j) [MOD 2^m-1] := (hper (2*j)).symm
  have hs : Nat.ModEq (2^m-1) (d^2) ((2^j)^2) := by
    simpa only [pow_two d,←pow_mul,Nat.mul_comm j 2] using
      (h.of_dvd (subfield_mersenne_dvd hdiv)).trans he
  have hslope:=parity_prime_square_sign hp (by positivity : 0 < (2:ℕ)^j)
    (power_lt_modulus (by omega) hj) hs
  rcases hslope with hpos|hneg
  · have hh:=frobenius_subfield_obstruction (by omega : m≠0) (by omega : 2*m≠0) hdiv hd0 hpos
    have hq:=Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hm
    change 8 ≤ 2^m at hq
    omega
  · have hproj : orbit m (d%(2^m-1))=orbit m (2^m-2) := by
      rw [hneg]
      exact orbit_eq_of_mem (by omega) (inverse_rotation_realizes_complement (by omega) hj)
    obtain ⟨e,he,hn,hsq⟩:=parity_inverse_projection_normalized_square (by omega) hc hproj hfix
    obtain ⟨_,_,hu⟩:=Finset.mem_filter.mp (admissible_orbit_stable (by omega : 2 ≤ 2*m) d hd he)
    have hsg:=direction_normalized_modular_sign (by omega : 2 ≤ m) hn hsq hu.le
    exact (orbit_eq_of_mem (by omega) he).symm.trans
      (parity_normalized_sign_orbit (by omega) (mersenne_orbit_member_lt (by omega) he) hn hsg)

theorem mersenne_inverse_coprime {n d : ℕ} (hd : Nat.gcd d (2 ^ n - 1) = 1) :
    Nat.gcd (mersenneInverse n d) (2 ^ n - 1) = 1 := by
  apply (Nat.coprime_of_mul_modEq_one d ?_).gcd_eq_one
  simpa only [Nat.mul_comm (mersenneInverse n d) d] using mersenne_inverse_spec hd

theorem mersenne_inverse_involution {n d : ℕ} (hdlt : d < 2 ^ n - 1)
    (hd : Nat.gcd d (2 ^ n - 1) = 1) :
    mersenneInverse n (mersenneInverse n d) = d := by
  apply mersenne_inverse_eq_of_modEq hdlt
  simpa only [Nat.mul_comm (mersenneInverse n d) d] using mersenne_inverse_spec hd

theorem mersenne_inverse_image_orbit {n d : ℕ} (hn : 2 ≤ n) (hdlt : d < 2 ^ n - 1)
    (hd : Nat.gcd d (2 ^ n - 1) = 1) :
    (orbit n d).image (mersenneInverse n) = orbit n (mersenneInverse n d) := by
  ext e
  constructor
  · intro he
    rcases Finset.mem_image.mp he with ⟨x, hx, rfl⟩
    exact mersenne_inverse_mem_of_mem hn hd hx
  · intro he
    have hi := mersenne_inverse_coprime hd
    have hback := mersenne_inverse_mem_of_mem hn hi he
    rw [mersenne_inverse_involution hdlt hd] at hback
    have hecop := orbit_member_coprime (by omega : 0 < n) hi he
    exact Finset.mem_image.mpr ⟨mersenneInverse n e, hback,
      mersenne_inverse_involution (mersenne_orbit_member_lt hn he) hecop⟩

noncomputable def admissiblePowerOrbits (n : ℕ) : Finset (Finset ℕ) :=
  ((Finset.Icc 1 (2^n-2)).filter
    (fun d => Nat.gcd d (2^n-1)=1 ∧ diffUnif n d=4)).image (orbit n)

theorem inverse_exponent_gcd {n : ℕ} (hn : 2 ≤ n) :
    Nat.gcd (2 ^ n - 2) (2 ^ n - 1) = 1 := by
  have hfour : 4 ≤ 2 ^ n := by
    simpa using (Nat.pow_le_pow_right (by decide : 0 < 2) hn)
  have hsucc : 2 ^ n - 1 = (2 ^ n - 2) + 1 := by omega
  change Nat.Coprime (2 ^ n - 2) (2 ^ n - 1)
  rw [hsucc, Nat.coprime_self_add_right]
  exact Nat.coprime_one_right _

end

section

variable {K : Type*} [Field K]

theorem difference_scale (d : ℕ) (a x : K) :
    (a * x + a) ^ d + (a * x) ^ d =
      a ^ d * ((x + 1) ^ d + x ^ d) := by
  rw [show a * x + a = a * (x + 1) by ring]
  rw [mul_pow, mul_pow, mul_add]

def fiberScalingEquiv (d : ℕ) (a b : K) (ha : a ≠ 0) :
    differenceFiber d (1 : K) b ≃ differenceFiber d a (a ^ d * b) where
  toFun x := by
    refine ⟨a * (x : K), ?_⟩
    change (a * (x : K) + a) ^ d + (a * (x : K)) ^ d = a ^ d * b
    rw [difference_scale]
    exact congrArg (fun z : K => a ^ d * z) x.property
  invFun y := by
    refine ⟨a⁻¹ * (y : K), ?_⟩
    change (a⁻¹ * (y : K) + 1) ^ d + (a⁻¹ * (y : K)) ^ d = b
    have hs := difference_scale d a (a⁻¹ * (y : K))
    have hc : a * (a⁻¹ * (y : K)) = (y : K) := by
      simp [ha]
    rw [hc] at hs
    have hy : ((y : K) + a) ^ d + (y : K) ^ d = a ^ d * b := y.property
    exact mul_left_cancel₀ (pow_ne_zero d ha) (hs.symm.trans hy)
  left_inv := by
    intro x
    apply Subtype.ext
    change a⁻¹ * (a * (x : K)) = (x : K)
    simp [ha]
  right_inv := by
    intro y
    apply Subtype.ext
    change a * (a⁻¹ * (y : K)) = (y : K)
    simp [ha]

theorem ncard_differenceFiber_scale (d : ℕ) (a b : K) (ha : a ≠ 0) :
    (differenceFiber d a (a ^ d * b)).ncard =
      (differenceFiber d (1 : K) b).ncard := by
  exact (Set.ncard_congr' (fiberScalingEquiv d a b ha)).symm

theorem ncard_differenceFiber_normalize (d : ℕ) (a b : K) (ha : a ≠ 0) :
    (differenceFiber d a b).ncard =
      (differenceFiber d (1 : K) ((a ^ d)⁻¹ * b)).ncard := by
  have h := ncard_differenceFiber_scale d a ((a ^ d)⁻¹ * b) ha
  have hc : a ^ d * ((a ^ d)⁻¹ * b) = b := by
    simp [pow_ne_zero d ha]
  rw [hc] at h
  exact h

theorem diffUnif_eq_normalized (n d : ℕ) :
    OMA.S_oeis_a401119.diffUnif n d =
      sSup {m : ℕ | ∃ b : GaloisField 2 n,
        m = Set.ncard {x : GaloisField 2 n | (x + 1) ^ d + x ^ d = b}} := by
  unfold OMA.S_oeis_a401119.diffUnif
  apply congrArg sSup
  ext m
  constructor
  · rintro ⟨a, ha, b, rfl⟩
    exact ⟨(a ^ d)⁻¹ * b, ncard_differenceFiber_normalize d a b ha⟩
  · rintro ⟨b, rfl⟩
    exact ⟨1, one_ne_zero, b, rfl⟩

end

section

variable {K : Type*} [Field K] [CharP K 2]

theorem add_one_ne_zero_of_ne_one {x : K} (hx : x ≠ 1) :
    x + 1 ≠ 0 := by
  intro h
  exact hx (CharTwo.add_eq_zero.mp h)

theorem inverse_derivative_eq {x : K} (hx0 : x ≠ 0) (hx1 : x ≠ 1) :
    (x + 1)⁻¹ + x⁻¹ = (x * (x + 1))⁻¹ := by
  have hxplus : x + 1 ≠ 0 := add_one_ne_zero_of_ne_one hx1
  have hp : x * (x + 1) ≠ 0 := mul_ne_zero hx0 hxplus
  have hmul : ((x + 1)⁻¹ + x⁻¹) * (x * (x + 1)) = 1 := by
    calc
      _ = ((x + 1)⁻¹ * (x + 1)) * x + (x⁻¹ * x) * (x + 1) := by ring
      _ = x + (x + 1) := by rw [inv_mul_cancel₀ hxplus, inv_mul_cancel₀ hx0]; ring
      _ = 1 := by rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]
  calc
    (x + 1)⁻¹ + x⁻¹ =
        (((x + 1)⁻¹ + x⁻¹) * (x * (x + 1))) * (x * (x + 1))⁻¹ := by
      rw [mul_assoc, mul_inv_cancel₀ hp, mul_one]
    _ = (x * (x + 1))⁻¹ := by rw [hmul, one_mul]

theorem inverse_derivative_same_pair {x z : K}
    (hx0 : x ≠ 0) (hx1 : x ≠ 1) (hz0 : z ≠ 0) (hz1 : z ≠ 1)
    (h : (x + 1)⁻¹ + x⁻¹ = (z + 1)⁻¹ + z⁻¹) :
    x = z ∨ x = z + 1 := by
  rw [inverse_derivative_eq hx0 hx1, inverse_derivative_eq hz0 hz1] at h
  have hprod : x * (x + 1) = z * (z + 1) := by
    have hi := congrArg (fun y : K => y⁻¹) h
    simpa only [inv_inv] using hi
  have hfactor : (x - z) * (x + z + 1) = 0 := by
    calc
      _ = x * (x + 1) - z * (z + 1) := by ring
      _ = 0 := sub_eq_zero.mpr hprod
  rcases mul_eq_zero.mp hfactor with hleft | hright
  · exact Or.inl (sub_eq_zero.mp hleft)
  · apply Or.inr
    exact CharTwo.add_eq_zero.mp (by simpa only [add_assoc] using hright)

theorem inverse_fiber_ncard_le (b : K) :
    Set.ncard {x : K | (x + 1)⁻¹ + x⁻¹ = b} ≤ 4 := by
  classical
  by_cases hz : ∃ z : K, z ≠ 0 ∧ z ≠ 1 ∧ (z + 1)⁻¹ + z⁻¹ = b
  · obtain ⟨z, hz0, hz1, hzb⟩ := hz
    have hsub : {x : K | (x + 1)⁻¹ + x⁻¹ = b} ⊆ ({0, 1, z, z + 1} : Set K) := by
      intro x hx
      by_cases hx0 : x = 0
      · simp [hx0]
      by_cases hx1 : x = 1
      · simp [hx1]
      have hpair := inverse_derivative_same_pair hx0 hx1 hz0 hz1 (hx.trans hzb.symm)
      rcases hpair with rfl | rfl <;> simp
    have h0 := Set.ncard_insert_le (0 : K) ({1, z, z + 1} : Set K)
    have h1 := Set.ncard_insert_le (1 : K) ({z, z + 1} : Set K)
    have h2 := Set.ncard_insert_le z ({z + 1} : Set K)
    simp only [Set.ncard_singleton] at h2
    exact (Set.ncard_le_ncard hsub).trans (by omega)
  · have hsub : {x : K | (x + 1)⁻¹ + x⁻¹ = b} ⊆ ({0, 1} : Set K) := by
      intro x hx
      by_cases hx0 : x = 0
      · simp [hx0]
      by_cases hx1 : x = 1
      · simp [hx1]
      exact (hz ⟨x, hx0, hx1, hx⟩).elim
    calc
      _ ≤ ({0, 1} : Set K).ncard := Set.ncard_le_ncard hsub
      _ = 2 := Set.ncard_pair zero_ne_one
      _ ≤ 4 := by decide

end

section



theorem inverse_power {n : ℕ} (hn : 2 ≤ n) (x : GaloisField 2 n) :
    x ^ (2 ^ n - 2) = x⁻¹ := by
  classical
  let : Fintype (GaloisField 2 n) := Fintype.ofFinite _
  have hfour : 4 ≤ 2 ^ n := by
    simpa using (Nat.pow_le_pow_right (by decide : 0 < 2) hn)
  have hpos : 2 ^ n - 2 ≠ 0 := by omega
  by_cases hx : x = 0
  · rw [hx, zero_pow hpos, inv_zero]
  have hcard : Fintype.card (GaloisField 2 n) = 2 ^ n := by
    simpa only [Nat.card_eq_fintype_card] using
      (GaloisField.card 2 n (by omega : n ≠ 0))
  have hpow : x ^ (2 ^ n - 1) = 1 := by
    simpa only [hcard] using FiniteField.pow_card_sub_one_eq_one x hx
  have hsucc : (2 ^ n - 2) + 1 = 2 ^ n - 1 := by omega
  have hmul : x ^ (2 ^ n - 2) * x = 1 := by
    rw [← pow_succ, hsucc]
    exact hpow
  calc
    x ^ (2 ^ n - 2) = (x ^ (2 ^ n - 2) * x) * x⁻¹ := by
      rw [mul_assoc, mul_inv_cancel₀ hx, mul_one]
    _ = x⁻¹ := by rw [hmul, one_mul]

end

section

variable {K : Type*} [Field K] [CharP K 2]

theorem inverse_power_fiber_ncard_le {n : ℕ} (hn : 2 ≤ n) (b : GaloisField 2 n) :
    Set.ncard {x : GaloisField 2 n | (x + 1) ^ (2 ^ n - 2) + x ^ (2 ^ n - 2) = b} ≤ 4 := by
  simp_rw [inverse_power hn]
  exact inverse_fiber_ncard_le b

end

section



theorem three_dvd_mersenne_of_even {n : ℕ} (hn : Even n) :
    3 ∣ 2 ^ n - 1 := by
  apply Nat.dvd_of_mod_eq_zero
  have hmod : n % 2 = 0 := Nat.even_iff.mp hn
  have h := Nat.pow_sub_one_mod_pow_sub_one 2 2 n
  norm_num [hmod] at h
  exact h

end

section

variable {K : Type*} [Field K] [CharP K 2]

theorem exists_nontrivial_cube_root {n : ℕ} (hn : 2 ≤ n) (heven : Even n) :
    ∃ z : GaloisField 2 n, z ≠ 0 ∧ z ≠ 1 ∧ z ^ 3 = 1 := by
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hdiv : 3 ∣ Nat.card (GaloisField 2 n)ˣ := by
    rw [Nat.card_units, GaloisField.card 2 n (by omega : n ≠ 0)]
    exact three_dvd_mersenne_of_even heven
  obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card' (G := (GaloisField 2 n)ˣ) 3 hdiv
  refine ⟨(u : GaloisField 2 n), u.ne_zero, ?_, ?_⟩
  · intro h
    have hu1 : u = 1 := Units.ext h
    simp [hu1] at hu
  · have hu3 : u ^ 3 = 1 := by rw [← hu, pow_orderOf_eq_one]
    have h := congrArg (fun v : (GaloisField 2 n)ˣ => (v : GaloisField 2 n)) hu3
    simpa only [Units.val_pow_eq_pow_val, Units.val_one] using h

theorem inverse_fiber_one_ncard_eq_four_of_cube_root [Finite K] {z : K}
    (hz0 : z ≠ 0) (hz1 : z ≠ 1) (hz3 : z ^ 3 = 1) :
    Set.ncard {x : K | (x + 1)⁻¹ + x⁻¹ = 1} = 4 := by
  classical
  have hquad : z ^ 2 + z + 1 = 0 := by
    have hfactor : (z - 1) * (z ^ 2 + z + 1) = 0 := by
      calc
        _ = z ^ 3 - 1 := by ring
        _ = 0 := by rw [hz3, sub_self]
    exact (mul_eq_zero.mp hfactor).resolve_left (sub_ne_zero.mpr hz1)
  have hprod : z * (z + 1) = 1 := by
    calc
      _ = z ^ 2 + z := by ring
      _ = 1 := CharTwo.add_eq_zero.mp hquad
  have hDz : (z + 1)⁻¹ + z⁻¹ = 1 := by
    rw [inverse_derivative_eq hz0 hz1, hprod, inv_one]
  have hDplus : ((z + 1) + 1)⁻¹ + (z + 1)⁻¹ = 1 := by
    rw [CharTwo.add_cancel_right, add_comm]
    exact hDz
  have hzplus0 : z + 1 ≠ 0 := add_one_ne_zero_of_ne_one hz1
  have hzplus1 : z + 1 ≠ 1 := by
    intro h
    apply hz0
    exact add_right_cancel (h.trans (zero_add (1 : K)).symm)
  have hzplusz : z ≠ z + 1 := by
    intro h
    have hh : (0 : K) = 1 := add_left_cancel ((add_zero z).trans h)
    exact zero_ne_one hh
  have hcard : ({0, 1, z, z + 1} : Set K).ncard = 4 := by
    have h0 : (0 : K) ∉ ({1, z, z + 1} : Set K) := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨zero_ne_one, hz0.symm, hzplus0.symm⟩
    have h1 : (1 : K) ∉ ({z, z + 1} : Set K) := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨hz1.symm, hzplus1.symm⟩
    rw [Set.ncard_insert_of_notMem h0, Set.ncard_insert_of_notMem h1,
      Set.ncard_pair hzplusz]
  have hsub : ({0, 1, z, z + 1} : Set K) ⊆
      {x : K | (x + 1)⁻¹ + x⁻¹ = 1} := by
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · simp
    · simp [CharTwo.add_self_eq_zero]
    · exact hDz
    · exact hDplus
  apply le_antisymm (inverse_fiber_ncard_le 1)
  rw [← hcard]
  exact Set.ncard_le_ncard hsub

theorem inverse_power_fiber_one_ncard {n : ℕ} (hn : 2 ≤ n) (heven : Even n) :
    Set.ncard {x : GaloisField 2 n | (x + 1) ^ (2 ^ n - 2) + x ^ (2 ^ n - 2) = 1} = 4 := by
  simp_rw [inverse_power hn]
  obtain ⟨z, hz0, hz1, hz3⟩ := exists_nontrivial_cube_root hn heven
  exact inverse_fiber_one_ncard_eq_four_of_cube_root hz0 hz1 hz3

theorem diffUnif_inverse {n : ℕ} (hn : 2 ≤ n) (heven : Even n) :
    OMA.S_oeis_a401119.diffUnif n (2 ^ n - 2) = 4 := by
  rw [diffUnif_eq_normalized]
  apply le_antisymm
  · apply csSup_le
    · exact ⟨Set.ncard {x : GaloisField 2 n |
        (x + 1) ^ (2 ^ n - 2) + x ^ (2 ^ n - 2) = 0}, 0, rfl⟩
    · rintro m ⟨b, rfl⟩
      exact inverse_power_fiber_ncard_le hn b
  · apply le_csSup
    · refine ⟨4, ?_⟩
      rintro m ⟨b, rfl⟩
      exact inverse_power_fiber_ncard_le hn b
    · exact ⟨1, (inverse_power_fiber_one_ncard hn heven).symm⟩

end

section

open Classical
open OMA.S_oeis_a401119
open scoped BigOperators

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

end

section

open OMA.S_oeis_a401119

theorem mersenne_inverse_of_inverse_exponent {n : ℕ} (hn : 2 ≤ n) :
    mersenneInverse n (2 ^ n - 2) = 2 ^ n - 2 := by
  have hq : 4 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 0 < 2) hn
  apply mersenne_inverse_eq_of_modEq (by omega)
  have hprod : (2 ^ n - 2) * (2 ^ n - 2) = (2 ^ n - 3) * (2 ^ n - 1) + 1 := by
    have ha : 2 ^ n - 3 + 1 = 2 ^ n - 2 := by omega
    have hb : 2 ^ n - 3 + 2 = 2 ^ n - 1 := by omega
    rw [← ha, ← hb]
    ring
  rw [hprod]
  simp only [Nat.ModEq, Nat.add_mod, Nat.mul_mod, Nat.mod_self, Nat.mul_zero,
    Nat.zero_mod, zero_add, Nat.mod_mod]

theorem stable_involution_pair_card {α : Type*} [DecidableEq α] (s : Finset α) (f : α → α)
    (hst : ∀ x∈s, f x∈s) (hi : ∀ x∈s, f (f x)=x) :
    s.card = (s.filter (fun x => f x=x)).card +
      2 * ((s.filter (fun x => f x≠x)).image (fun x => ({x,f x} : Finset α))).card := by
  classical
  let F := s.filter (fun x => f x=x)
  let T := s.filter (fun x => f x≠x)
  let P : α → Finset α := fun x => {x,f x}
  have hpartner (x : α) (hx : x∈T) : f x∈T := by
    obtain ⟨hxs,hne⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨hst x hxs,by rw [hi x hxs]; exact Ne.symm hne⟩
  have hflip (x : α) (hx : x∈T) : P (f x)=P x := by
    have hh := hi x (Finset.mem_filter.mp hx).1
    dsimp [P]
    rw [hh,Finset.pair_comm]
  have hbased (x : α) (hx : x∈T) (z : α) (hz : z∈P x) : P z=P x := by
    obtain h | h := Finset.mem_insert.mp hz
    · rw [h]
    · rw [Finset.mem_singleton.mp h,hflip x hx]
  have hd : (↑(T.image P) : Set (Finset α)).PairwiseDisjoint id := by
    intro a ha b hb hab
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hb
    apply Finset.disjoint_left.mpr
    intro z hz1 hz2
    exact hab ((hbased x hx z hz1).symm.trans (hbased y hy z hz2))
  have hU : (T.image P).biUnion id=T := by
    ext z
    constructor
    · intro hz
      obtain ⟨p,hp,hz⟩ := Finset.mem_biUnion.mp hz
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hp
      obtain h | h := Finset.mem_insert.mp hz
      · rw [h]; exact hx
      · rw [Finset.mem_singleton.mp h]
        exact hpartner x hx
    · intro hz
      exact Finset.mem_biUnion.mpr ⟨P z,Finset.mem_image.mpr ⟨z,hz,rfl⟩,
        Finset.mem_insert_self _ _⟩
  have ht : T.card = 2*(T.image P).card := by
    calc
      T.card = ((T.image P).biUnion id).card := congrArg Finset.card hU.symm
      _ = ∑ p∈T.image P, p.card := Finset.card_biUnion hd
      _ = ∑ _p∈T.image P, 2 := by
        apply Finset.sum_congr rfl
        intro p hp
        obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hp
        exact Finset.card_pair (Ne.symm (Finset.mem_filter.mp hx).2)
      _ = 2*(T.image P).card := by simp [Nat.mul_comm]
  have hsum : F.card+T.card=s.card := Finset.card_filter_add_card_filter_not _
  change s.card=F.card+2*(T.image P).card
  omega

theorem odd_card_of_only_fixed_point {α : Type*} [DecidableEq α] (s : Finset α) (f : α → α)
    (hst : ∀ x∈s, f x∈s) (hi : ∀ x∈s, f (f x)=x) (u : α)
    (hu : u∈s) (hfix : f u=u) (honly : ∀ v∈s, f v=v → v=u) : Odd s.card := by
  classical
  have hF : s.filter (fun x => f x=x) = {u} := by
    ext x
    simp only [Finset.mem_filter,Finset.mem_singleton]
    constructor
    · rintro ⟨hx,hfx⟩
      exact honly x hx hfx
    · rintro rfl
      exact ⟨hu,hfix⟩
  have h := stable_involution_pair_card s f hst hi
  rw [hF,Finset.card_singleton] at h
  exact ⟨((s.filter (fun x => f x≠x)).image (fun x => ({x,f x} : Finset α))).card,by omega⟩

noncomputable def reciprocalPowerOrbit (n : ℕ) (S : Finset ℕ) : Finset ℕ := S.image (mersenneInverse n)

theorem mersenne_inverse_lt {n : ℕ} (hn : 2 ≤ n) (d : ℕ) :
    mersenneInverse n d < 2 ^ n - 1 := by
  have hm := mersenne_one_lt hn
  let : NeZero (2 ^ n - 1) := ⟨by omega⟩
  exact ZMod.val_lt _

theorem reciprocal_power_orbit_involution {n : ℕ} (hn : 2≤ n)
    (S : Finset ℕ) (hS : S∈admissiblePowerOrbits n) :
    reciprocalPowerOrbit n (reciprocalPowerOrbit n S)=S := by
  obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hS
  obtain ⟨hr,hc,_⟩ := Finset.mem_filter.mp hd
  have hb := Finset.mem_Icc.mp hr
  have ht : d<2^n-1 := by omega
  unfold reciprocalPowerOrbit
  rw [mersenne_inverse_image_orbit hn ht hc,
    mersenne_inverse_image_orbit hn (mersenne_inverse_lt hn d) (mersenne_inverse_coprime hc),
    mersenne_inverse_involution ht hc]

end

section

variable {K : Type*} [Field K]
variable [CharP K 2]

theorem differenceFiber_zero_eq_empty_of_injective (d : ℕ)
    (hinj : Function.Injective (fun x : K => x ^ d)) (a : K) (ha : a ≠ 0) :
    differenceFiber d a 0 = ∅ := by
  ext x
  constructor
  · intro hx
    have heq : (x + a) ^ d = x ^ d := CharTwo.add_eq_zero.mp hx
    have hxa : x + a = x := hinj heq
    have ha0 : a = 0 := add_left_cancel (hxa.trans (add_zero x).symm)
    exact (ha ha0).elim
  · intro hx
    exact hx.elim

def inversePowerFiberEquiv (d e : ℕ)
    (hinv : ∀ x : K, (x ^ d) ^ e = x)
    (hrev : ∀ x : K, (x ^ e) ^ d = x) (a b : K) :
    differenceFiber d a b ≃ differenceFiber e b a where
  toFun x := by
    refine ⟨(x : K) ^ d, ?_⟩
    change ((x : K) ^ d + b) ^ e + ((x : K) ^ d) ^ e = a
    have hs : (x : K) ^ d + b = ((x : K) + a) ^ d :=
      (add_comm _ _).trans (CharTwo.add_eq_iff_eq_add.mp x.property).symm
    rw [hs, hinv, hinv]
    rw [add_right_comm, CharTwo.add_self_eq_zero, zero_add]
  invFun y := by
    refine ⟨(y : K) ^ e, ?_⟩
    change ((y : K) ^ e + a) ^ d + ((y : K) ^ e) ^ d = b
    have hs : (y : K) ^ e + a = ((y : K) + b) ^ e :=
      (add_comm _ _).trans (CharTwo.add_eq_iff_eq_add.mp y.property).symm
    rw [hs, hrev, hrev]
    rw [add_right_comm, CharTwo.add_self_eq_zero, zero_add]
  left_inv := by
    intro x
    apply Subtype.ext
    exact hinv (x : K)
  right_inv := by
    intro y
    apply Subtype.ext
    exact hrev (y : K)

omit [CharP K 2] in
theorem power_injective_of_inverse (d e : ℕ)
    (hinv : ∀ x : K, (x ^ d) ^ e = x) :
    Function.Injective (fun x : K => x ^ d) := by
  intro x y h
  have hh := congrArg (fun z : K => z ^ e) h
  simpa only [hinv] using hh

theorem diffUnif_le_of_power_inverse (n d e : ℕ)
    (hinv : ∀ x : GaloisField 2 n, (x ^ d) ^ e = x)
    (hrev : ∀ x : GaloisField 2 n, (x ^ e) ^ d = x) :
    OMA.S_oeis_a401119.diffUnif n d ≤ OMA.S_oeis_a401119.diffUnif n e := by
  apply csSup_le
  · exact ⟨(differenceFiber d (1 : GaloisField 2 n) 0).ncard,
      1, one_ne_zero, 0, rfl⟩
  · rintro m ⟨a, ha, b, rfl⟩
    by_cases hb : b = 0
    · subst b
      change (differenceFiber d a 0).ncard ≤ _
      rw [differenceFiber_zero_eq_empty_of_injective d
        (power_injective_of_inverse d e hinv) a ha, Set.ncard_empty]
      exact Nat.zero_le _
    · calc
        (differenceFiber d a b).ncard = (differenceFiber e b a).ncard :=
          Set.ncard_congr' (inversePowerFiberEquiv d e hinv hrev a b)
        _ ≤ OMA.S_oeis_a401119.diffUnif n e :=
          ncard_differenceFiber_le_diffUnif n e b a hb

theorem diffUnif_eq_of_power_inverse (n d e : ℕ)
    (hinv : ∀ x : GaloisField 2 n, (x ^ d) ^ e = x)
    (hrev : ∀ x : GaloisField 2 n, (x ^ e) ^ d = x) :
    OMA.S_oeis_a401119.diffUnif n d = OMA.S_oeis_a401119.diffUnif n e :=
  le_antisymm (diffUnif_le_of_power_inverse n d e hinv hrev)
    (diffUnif_le_of_power_inverse n e d hrev hinv)

theorem power_comp_mod_inverse (n d e : ℕ) (hn : n ≠ 0)
    (hd : d ≠ 0) (he : e ≠ 0) (hde : (d * e) % (2 ^ n - 1) = 1)
    (x : GaloisField 2 n) :
    (x ^ d) ^ e = x := by
  calc
    (x ^ d) ^ e = x ^ (d * e) := (pow_mul x d e).symm
    _ = x ^ ((d * e) % (2 ^ n - 1)) :=
      galoisField_pow_mod n (d * e) hn (Nat.mul_ne_zero hd he) (by omega) x
    _ = x := by rw [hde, pow_one]

theorem diffUnif_eq_of_mod_inverse (n d e : ℕ) (hn : n ≠ 0)
    (hd : d ≠ 0) (he : e ≠ 0) (hde : (d * e) % (2 ^ n - 1) = 1) :
    OMA.S_oeis_a401119.diffUnif n d = OMA.S_oeis_a401119.diffUnif n e := by
  apply diffUnif_eq_of_power_inverse n d e
  · exact power_comp_mod_inverse n d e hn hd he hde
  · apply power_comp_mod_inverse n e d hn he hd
    simpa only [Nat.mul_comm e d] using hde

end

section

open OMA.S_oeis_a401119

theorem mersenne_inverse_pos {n d : ℕ} (hn : 2 ≤ n) (hd : Nat.gcd d (2 ^ n - 1) = 1) :
    0 < mersenneInverse n d := by
  have hm := mersenne_one_lt hn
  have hs := mersenne_inverse_spec hd
  change (d * mersenneInverse n d) % (2 ^ n - 1) = 1 % (2 ^ n - 1) at hs
  by_contra! h
  have hz : mersenneInverse n d = 0 := by omega
  rw [hz, Nat.mul_zero, Nat.zero_mod, Nat.mod_eq_of_lt hm] at hs
  omega

theorem reciprocal_power_orbit_stable {n : ℕ} (hn : 2≤ n)
    (S : Finset ℕ) (hS : S∈admissiblePowerOrbits n) :
    reciprocalPowerOrbit n S∈admissiblePowerOrbits n := by
  obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hS
  obtain ⟨hr,hc,hf⟩ := Finset.mem_filter.mp hd
  have hI := Finset.mem_Icc.mp hr
  have hlt : d<2^n-1 := by omega
  have hip := mersenne_inverse_pos hn hc
  have hit := mersenne_inverse_lt hn d
  have hiu := mersenne_inverse_coprime hc
  have hiE := mersenne_inverse_spec hc
  change (d*mersenneInverse n d)%(2^n-1)=1%(2^n-1) at hiE
  rw [Nat.mod_eq_of_lt (mersenne_one_lt hn)] at hiE
  have hinv := diffUnif_eq_of_mod_inverse n d (mersenneInverse n d) (by omega) (by omega)
    (by omega) hiE
  unfold reciprocalPowerOrbit
  rw [mersenne_inverse_image_orbit hn hlt hc]
  exact Finset.mem_image.mpr ⟨_,Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨hip,by omega⟩,hiu,hinv.symm.trans hf⟩,rfl⟩

theorem odd_a_of_only_inverse_fixed {n : ℕ} (hn : 2≤ n) (he : Even n)
    (honly : ∀ S∈admissiblePowerOrbits n, reciprocalPowerOrbit n S=S →
      S=orbit n (2^n-2)) : Odd (a n) := by
  apply odd_card_of_only_fixed_point (admissiblePowerOrbits n) (reciprocalPowerOrbit n)
    (reciprocal_power_orbit_stable hn) (reciprocal_power_orbit_involution hn)
    (orbit n (2^n-2)) (inverse_orbit_mem hn he) _ honly
  unfold reciprocalPowerOrbit
  rw [mersenne_inverse_image_orbit hn (by have h := mersenne_one_lt hn; omega)
    (inverse_exponent_gcd hn),mersenne_inverse_of_inverse_exponent hn]

theorem odd_a_of_elementwise_fixed_classification {n : ℕ} (hn : 2≤ n) (he : Even n)
    (hclass : ∀ d∈(Finset.Icc 1 (2^n-2)).filter
      (fun x => Nat.gcd x (2^n-1)=1 ∧ diffUnif n x=4),
      orbit n d=orbit n (mersenneInverse n d) → orbit n d=orbit n (2^n-2)) :
    Odd (a n) := by
  apply odd_a_of_only_inverse_fixed hn he
  intro S hS hs
  obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hS
  have ⟨hr,hc,_⟩ := Finset.mem_filter.mp hd
  have hI := Finset.mem_Icc.mp hr
  unfold reciprocalPowerOrbit at hs
  rw [mersenne_inverse_image_orbit hn (by omega) hc] at hs
  exact hclass d hd hs.symm

theorem four_le_diffUnif_of_coprime_even {n d : ℕ} (hn : 0 < n)
    (heven : Even n) (hd : d ≠ 0) (hcop : Nat.gcd d (2 ^ n - 1) = 1) :
    4 ≤ diffUnif n d := by
  have htwo : 2 ∣ n := even_iff_two_dvd.mp heven
  have hthree : 3 ∣ 2 ^ n - 1 := by
    have h := Nat.pow_sub_one_mod_pow_sub_one 2 2 n
    have hmod := Nat.even_iff.mp heven
    norm_num [hmod] at h
    exact Nat.dvd_of_mod_eq_zero h
  have hnot : ¬ 3 ∣ d := by
    intro h
    have hh := Nat.dvd_gcd h hthree
    rw [hcop] at hh
    norm_num at hh
  have hrem : d % 3 = 1 ∨ d % 3 = 2 := by
    have hlt := Nat.mod_lt d (by decide : 0 < 3)
    have hne : d % 3 ≠ 0 := fun hz => hnot (Nat.dvd_of_mod_eq_zero hz)
    omega
  rcases hrem with h | h
  · exact frobenius_subfield_obstruction (t := 2) (j := 0)
      (by decide) (by omega) htwo hd h
  · exact frobenius_subfield_obstruction (t := 2) (j := 1)
      (by decide) (by omega) htwo hd h

theorem diffUnif_four_iff_le_four_of_coprime_even {n d : ℕ} (hn : 0 < n)
    (heven : Even n) (hd : d ≠ 0) (hcop : Nat.gcd d (2 ^ n - 1) = 1) :
    diffUnif n d = 4 ↔ diffUnif n d ≤ 4 := by
  constructor
  · intro h
    exact h.le
  · intro h
    exact le_antisymm h (four_le_diffUnif_of_coprime_even hn heven hd hcop)

end

section

open OMA.S_oeis_a401119
open Classical

theorem subfield_unit_residue {t n d : ℕ} (ht : 2 ≤ t) (hdiv : t ∣ n)
    (hc : Nat.gcd d (2^n-1)=1) :
    d%(2^t-1) ∈ Finset.Icc 1 (2^t-2) ∧ Nat.gcd (d%(2^t-1)) (2^t-1)=1 := by
  have hu : Nat.gcd d (2^t-1) = 1 := by
    apply Nat.gcd_eq_one_iff.mpr
    intro a ha hb
    exact Nat.gcd_eq_one_iff.mp hc a ha (hb.trans (subfield_mersenne_dvd hdiv))
  have hr : Nat.gcd (d%(2^t-1)) (2^t-1)=1 := (Nat.mod_modEq d (2^t-1)).gcd_eq.trans hu
  have hq : 4 ≤ 2^t := Nat.pow_le_pow_right (by decide : 0 < 2) ht
  have hp : d%(2^t-1) ≠ 0 := by
    intro h
    rw [h, Nat.gcd_zero_left] at hr
    omega
  have hlt := Nat.mod_lt d (by omega : 0 < 2^t-1)
  exact ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,hr⟩

theorem even_subfield_preserves_four {t n d : ℕ} (ht : 2 ≤ t) (hn : 0< n) (he : Even t)
    (hdiv : t ∣ n) (hd : d ≠ 0) (hc : Nat.gcd d (2^n-1)=1) (hdu : diffUnif n d=4) :
    diffUnif t (d%(2^t-1))=4 := by
  obtain ⟨hr,hu⟩ := subfield_unit_residue ht hdiv hc
  have hp := Nat.ne_of_gt (Finset.mem_Icc.mp hr).1
  apply (diffUnif_four_iff_le_four_of_coprime_even (by omega : 0< t) he hp hu).mpr
  exact (diffUnif_subfield_mod_le (by omega : t ≠ 0) (by omega : n ≠ 0) hdiv d hd hp).trans hdu.le

theorem even_subfield_admissible_residue {t n d : ℕ} (ht : 2 ≤ t) (hn : 0< n)
    (he : Even t) (hdiv : t ∣ n)
    (hd : d ∈ (Finset.Icc 1 (2^n-2)).filter (fun j => Nat.gcd j (2^n-1)=1 ∧ diffUnif n j=4)) :
    d%(2^t-1) ∈ (Finset.Icc 1 (2^t-2)).filter
      (fun j => Nat.gcd j (2^t-1)=1 ∧ diffUnif t j=4) := by
  obtain ⟨hI,hc,hu⟩ := Finset.mem_filter.mp hd
  obtain ⟨hr,hcop⟩ := subfield_unit_residue ht hdiv hc
  exact Finset.mem_filter.mpr ⟨hr,hcop,even_subfield_preserves_four ht hn he hdiv
    (Nat.ne_of_gt (Finset.mem_Icc.mp hI).1) hc hu⟩

theorem frobenius_orbit_restrict {n t : ℕ} (hn : 0< n) (ht : 0< t) (hdiv : t ∣ n) (d : ℕ) :
    (orbit n d).image (fun x => x%(2^t-1)) = orbit t (d%(2^t-1)) := by
  rw [orbit_mod_base]
  have hm := subfield_mersenne_dvd hdiv
  have hle := Nat.le_of_dvd hn hdiv
  ext x
  constructor
  · intro hx
    rcases Finset.mem_image.mp hx with ⟨v,hv,rfl⟩
    rcases Finset.mem_image.mp hv with ⟨k,_,rfl⟩
    apply Finset.mem_image.mpr
    refine ⟨k%t,Finset.mem_range.mpr (Nat.mod_lt _ ht),?_⟩
    rw [Nat.mod_mod_of_dvd _ hm]
    exact (power_index_remainder t d k).symm
  · intro hx
    rcases Finset.mem_image.mp hx with ⟨k,hk,rfl⟩
    exact Finset.mem_image.mpr ⟨(2^k*d)%(2^n-1),
      Finset.mem_image.mpr ⟨k,Finset.mem_range.mpr ((Finset.mem_range.mp hk).trans_le hle),rfl⟩,
      Nat.mod_mod_of_dvd _ hm⟩

theorem parity_inverse_restricts {n t d : ℕ} (ht : 2≤ t) (hdiv : t∣n)
    (hd : Nat.gcd d (2^n-1)=1) :
    mersenneInverse n d % (2^t-1) = mersenneInverse t (d%(2^t-1)) := by
  symm
  apply mersenne_inverse_eq_of_modEq (Nat.mod_lt _ (by have h := mersenne_one_lt ht; omega))
  exact ((Nat.mod_modEq d (2^t-1)).mul (Nat.mod_modEq (mersenneInverse n d) (2^t-1))).trans
    ((mersenne_inverse_spec hd).of_dvd (subfield_mersenne_dvd hdiv))

theorem parity_self_orbit_restricts {n t d : ℕ} (ht : 2≤ t) (hn : 0< n) (hdiv : t∣n)
    (hd : Nat.gcd d (2^n-1)=1)
    (hself : orbit n d=orbit n (mersenneInverse n d)) :
    orbit t (d%(2^t-1)) = orbit t (mersenneInverse t (d%(2^t-1))) := by
  have h := congrArg (fun u : Finset ℕ => u.image (fun x => x%(2^t-1))) hself
  change (orbit n d).image (fun x => x%(2^t-1)) =
    (orbit n (mersenneInverse n d)).image (fun x => x%(2^t-1)) at h
  rw [frobenius_orbit_restrict hn (by omega : 0< t) hdiv d,
    frobenius_orbit_restrict hn (by omega : 0< t) hdiv (mersenneInverse n d),
    parity_inverse_restricts ht hdiv hd] at h
  exact h

end

section

open OMA.S_oeis_a401119

theorem onlyOrdinaryReciprocalFixed_double {m : ℕ} (hm : 2 ≤ m) (he : Even m)
    (hprior : onlyOrdinaryReciprocalFixed m)
    (hgeometry : ∀ e : ℕ, e≠0 → Nat.gcd e (2^(2*m)-1)=1 → e%(2^m-1)=2^m-2 →
      (Nat.ModEq (2^(2*m)-1) (e^2) 1 ∨ Nat.ModEq (2^(2*m)-1) (e^2) (2^m)) →
      diffUnif (2*m) e≤4 → e%(2^m+1)=1 ∨ e%(2^m+1)=2^m) :
    onlyOrdinaryReciprocalFixed (2*m) := by
  intro d hd hfix
  have hc := (Finset.mem_filter.mp hd).2.1
  have hdv : m ∣ 2*m := dvd_mul_left _ _
  have hsm := even_subfield_admissible_residue hm (by omega : 0<2*m) he hdv hd
  have hfs := parity_self_orbit_restricts hm (by omega : 0<2*m) hdv hc hfix
  have hproj := hprior _ hsm hfs
  obtain ⟨e,heorb,hebase,hesq⟩ := parity_inverse_projection_normalized_square hm hc hproj hfix
  obtain ⟨hR,hU,hD⟩ := Finset.mem_filter.mp
    (admissible_orbit_stable (by omega : 2≤2*m) d hd heorb)
  have hsg := hgeometry e (Nat.ne_of_gt (Finset.mem_Icc.mp hR).1) hU hebase hesq hD.le
  exact (orbit_eq_of_mem (by omega : 0<2*m) heorb).symm.trans
    (parity_normalized_sign_orbit hm (mersenne_orbit_member_lt (by omega) heorb) hebase hsg)

theorem parity_tower_from_even_base {b : ℕ} (hb : 2 ≤ b) (he : Even b)
    (hfix : onlyOrdinaryReciprocalFixed b) (k : ℕ) :
    onlyOrdinaryReciprocalFixed (2^k*b) ∧ Odd (a (2^k*b)) := by
  have hpos (t : ℕ) : 2 ≤ 2^t*b := by
    have hp : 0 < (2:ℕ)^t:=by positivity
    nlinarith
  have hev (t : ℕ) : Even (2^t*b) := he.mul_left _
  have hh (t : ℕ) : onlyOrdinaryReciprocalFixed (2^t*b) := by
    induction t with
    | zero => simpa only [pow_zero,one_mul] using hfix
    | succ t ih =>
      have hh:=onlyOrdinaryReciprocalFixed_double (hpos t) (hev t) ih
        (fun _ _ _ h₁ h₂ h₃ => direction_normalized_modular_sign (hpos t) h₁ h₂ h₃)
      simpa only [pow_succ, Nat.mul_comm (2^t) 2, Nat.mul_assoc] using hh
  exact ⟨hh k,odd_a_of_elementwise_fixed_classification (hpos k) (hev k) (hh k)⟩

theorem odd_on_mersenne_prime_tower {m : ℕ} (hm : 3 ≤ m) (ho : Odd m) (hp : (2^m-1).Prime)
    (k : ℕ) : onlyOrdinaryReciprocalFixed (2^k*(2*m)) ∧ Odd (a (2^k*(2*m))) :=
  parity_tower_from_even_base (by omega) ⟨m,by omega⟩ (mersenne_prime_half_fixed hm ho hp) k

end

end MathFleet.W23.A401119
