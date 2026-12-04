import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.FiberScaling
import FleetResearch.W23.A401119.Orbit
import Mathlib

namespace MathFleet.W23.A401119

section

/- The canonical target is oeis-a401119, attributed there to @max-otc.
This module proves only the inverse-exponent baseline, not the classification. -/

theorem three_dvd_mersenne_of_even {n : ℕ} (hn : Even n) :
    3 ∣ 2 ^ n - 1 := by
  apply Nat.dvd_of_mod_eq_zero
  have hmod : n % 2 = 0 := Nat.even_iff.mp hn
  have h := Nat.pow_sub_one_mod_pow_sub_one 2 2 n
  norm_num [hmod] at h
  exact h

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

theorem inverse_power_fiber_ncard_le {n : ℕ} (hn : 2 ≤ n) (b : GaloisField 2 n) :
    Set.ncard {x : GaloisField 2 n | (x + 1) ^ (2 ^ n - 2) + x ^ (2 ^ n - 2) = b} ≤ 4 := by
  simp_rw [inverse_power hn]
  exact inverse_fiber_ncard_le b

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

open OMA.S_oeis_a401119

theorem self_inverse_orbit_iff_square_power {n d : ℕ} (hn : 2≤n) (hd : d<2^n-1)
    (hc : Nat.gcd d (2^n-1)=1) :
    orbit n d = orbit n (mersenneInverse n d) ↔
      ∃ t<n, Nat.ModEq (2^n-1) (d*d) (2^t) := by
  let e := mersenneInverse n d
  have hi : Nat.ModEq (2^n-1) (d*e) 1 := mersenne_inverse_spec hc
  constructor
  · intro he
    have hs : d ∈ orbit n d := by
      apply Finset.mem_image.mpr
      refine ⟨0,Finset.mem_range.mpr (by omega),?_⟩
      simp only [pow_zero,one_mul,Nat.mod_eq_of_lt hd]
    rw [he] at hs
    obtain ⟨t,ht,htd⟩ := Finset.mem_image.mp hs
    have hshift : Nat.ModEq (2^n-1) (2^t*e) d := by
      change (2^t*e)%(2^n-1) = d%(2^n-1)
      rw [Nat.mod_eq_of_lt hd]
      exact htd
    have hh := hshift.symm.mul_left d
    rw [show d*(2^t*e)=2^t*(d*e) by ring] at hh
    have hmul := hi.mul_left (2^t)
    exact ⟨t, Finset.mem_range.mp ht, hh.trans (by simpa only [mul_one] using hmul)⟩
  · rintro ⟨t,ht,hs⟩
    have hh := hs.mul_right e
    rw [show d*d*e = d*(d*e) by ring] at hh
    have hmul := hi.mul_left d
    have hdmod : Nat.ModEq (2^n-1) (d*(d*e)) d := by simpa only [mul_one] using hmul
    have heq := hh.symm.trans hdmod
    change (2^t*e)%(2^n-1) = d%(2^n-1) at heq
    rw [Nat.mod_eq_of_lt hd] at heq
    exact orbit_eq_of_mem (by omega) (Finset.mem_image.mpr ⟨t, Finset.mem_range.mpr ht, heq⟩)

theorem self_inverse_shift_even {n d t : ℕ} (he : Even n)
    (h : Nat.ModEq (2^n-1) (d*d) (2^t)) : Even t := by
  rcases Nat.even_or_odd t with ht | ht
  · exact ht
  · have h3 := Nat.ModEq.of_dvd (three_dvd_mersenne_of_even he) h
    have hplus : 3 ∣ 2^t + 1 := by
      simpa only [one_pow] using ht.nat_add_dvd_pow_add_pow 2 1
    have hpow : 2^t % 3 = 2 := by omega
    change (d*d)%3=2^t%3 at h3
    rw [Nat.mul_mod,hpow] at h3
    have hr := Nat.mod_lt d (by decide : 0 < 3)
    rcases (by omega : d%3 = 0 ∨ d%3 = 1 ∨ d%3 = 2) with hr' | hr' | hr' <;>
      rw [hr'] at h3 <;> norm_num at h3

theorem self_inverse_orbit_has_square_one {n d : ℕ} (hn : 2≤n) (he : Even n)
    (hd : d<2^n-1) (hc : Nat.gcd d (2^n-1)=1)
    (hself : orbit n d = orbit n (mersenneInverse n d)) :
    ∃ c ∈ orbit n d, Nat.ModEq (2^n-1) (c*c) 1 := by
  obtain ⟨t,ht,htp⟩ := (self_inverse_orbit_iff_square_power hn hd hc).mp hself
  obtain ⟨j,hj⟩ := self_inverse_shift_even he htp
  let k := (n-j)%n
  let c := (2^k*d)%(2^n-1)
  have hk : k<n := Nat.mod_lt _ (by omega)
  have hmem : c ∈ orbit n d := Finset.mem_image.mpr ⟨k,Finset.mem_range.mpr hk,rfl⟩
  have hshift : Nat.ModEq (2^n-1) c (2^(n-j)*d) := by
    change ((2^k*d)%(2^n-1))%(2^n-1) = (2^(n-j)*d)%(2^n-1)
    rw [Nat.mod_mod]
    exact (power_index_remainder n d (n-j)).symm
  have hh := hshift.mul hshift
  rw [show (2^(n-j)*d)*(2^(n-j)*d) = (2^(n-j)*2^(n-j))*(d*d) by ring] at hh
  have hm := htp.mul_left (2^(n-j)*2^(n-j))
  have ht2 : (2^(n-j)*2^(n-j))*2^t = 2^n*2^n := by
    rw [← pow_add, ← pow_add, ← pow_add]
    congr 1
    omega
  rw [ht2] at hm
  have hfinal : Nat.ModEq (2^n-1) (2^n*2^n) 1 := by
    simpa only [one_mul] using (power_period n).mul (power_period n)
  exact ⟨c,hmem,hh.trans (hm.trans hfinal)⟩

theorem square_one_member_self_inverse_orbit {n d c : ℕ} (hn : 2≤n)
    (hc : Nat.gcd d (2^n-1)=1) (hm : c ∈ orbit n d) (hs : Nat.ModEq (2^n-1) (c*c) 1) :
    orbit n d = orbit n (mersenneInverse n d) := by
  have hlt := mersenne_orbit_member_lt hn hm
  have hinv : mersenneInverse n c = c := mersenne_inverse_eq_of_modEq hlt hs
  have hmem := mersenne_inverse_mem_of_mem hn hc hm
  rw [hinv] at hmem
  exact (orbit_eq_of_mem (by omega) hm).symm.trans (orbit_eq_of_mem (by omega) hmem)

end

end MathFleet.W23.A401119
