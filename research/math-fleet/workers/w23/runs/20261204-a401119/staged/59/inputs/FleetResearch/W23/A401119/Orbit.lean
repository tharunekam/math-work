import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.FiberScaling
import Mathlib

namespace MathFleet.W23.A401119

section

open OMA.S_oeis_a401119

theorem power_lt_modulus {n k : ℕ} (hn : 2 ≤ n) (hk : k < n) :
    2 ^ k < 2 ^ n - 1 := by
  have hfour : 4 ≤ 2 ^ n := by
    simpa using (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hn)
  by_cases hk0 : k = 0
  · subst k
    simp only [pow_zero]
    omega
  · have htwo : 2 ≤ 2 ^ k := by
      simpa using (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ))
        (show 1 ≤ k by omega))
    have hstep : 2 ^ (k + 1) ≤ 2 ^ n :=
      Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (by omega)
    rw [pow_succ] at hstep
    omega

theorem power_period (n : ℕ) :
    Nat.ModEq (2 ^ n - 1) (2 ^ n) 1 := by
  have hp : 0 < (2 : ℕ) ^ n := by positivity
  exact Nat.modEq_sub (by omega)

theorem power_index_remainder (n d k : ℕ) :
    (2 ^ k * d) % (2 ^ n - 1) =
      (2 ^ (k % n) * d) % (2 ^ n - 1) := by
  have hpow : Nat.ModEq (2 ^ n - 1) (2 ^ (n * (k / n))) 1 := by
    simpa only [pow_mul, one_pow] using (power_period n).pow (k / n)
  have hsplit : (2 : ℕ) ^ k = 2 ^ (k % n) * 2 ^ (n * (k / n)) := by
    rw [← pow_add, Nat.mod_add_div]
  have hbase : Nat.ModEq (2 ^ n - 1) (2 ^ k) (2 ^ (k % n)) := by
    rw [hsplit]
    simpa only [mul_one] using hpow.mul_left (2 ^ (k % n))
  exact hbase.mul_right d

theorem shift_comp (n d i j : ℕ) :
    (2 ^ i * ((2 ^ j * d) % (2 ^ n - 1))) % (2 ^ n - 1) =
      (2 ^ (i + j) * d) % (2 ^ n - 1) := by
  simp only [pow_add, Nat.mul_assoc, Nat.mul_mod, Nat.mod_mod]

theorem orbit_mod_base (n d : ℕ) :
    orbit n (d % (2 ^ n - 1)) = orbit n d := by
  simp only [orbit, Nat.mul_mod, Nat.mod_mod]

theorem orbit_subset_of_mem {n d e : ℕ} (hn : 0 < n)
    (he : e ∈ orbit n d) :
    orbit n e ⊆ orbit n d := by
  rcases Finset.mem_image.mp he with ⟨j, hj, rfl⟩
  intro x hx
  rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
  apply Finset.mem_image.mpr
  refine ⟨(k + j) % n, Finset.mem_range.mpr (Nat.mod_lt _ hn), ?_⟩
  exact (power_index_remainder n d (k + j)).symm.trans (shift_comp n d k j).symm

theorem orbit_eq_of_mem {n d e : ℕ} (hn : 0 < n)
    (he : e ∈ orbit n d) :
    orbit n e = orbit n d := by
  have hforward := orbit_subset_of_mem hn he
  apply Finset.Subset.antisymm hforward
  rcases Finset.mem_image.mp he with ⟨j, hj, rfl⟩
  have hjlt : j < n := Finset.mem_range.mp hj
  have hback : d % (2 ^ n - 1) ∈ orbit n ((2 ^ j * d) % (2 ^ n - 1)) := by
    apply Finset.mem_image.mpr
    refine ⟨(n - j) % n, Finset.mem_range.mpr (Nat.mod_lt _ hn), ?_⟩
    calc
      (2 ^ ((n - j) % n) * ((2 ^ j * d) % (2 ^ n - 1))) % (2 ^ n - 1) =
          (2 ^ (n - j) * ((2 ^ j * d) % (2 ^ n - 1))) % (2 ^ n - 1) :=
        (power_index_remainder n ((2 ^ j * d) % (2 ^ n - 1)) (n - j)).symm
      _ = (2 ^ ((n - j) + j) * d) % (2 ^ n - 1) :=
        shift_comp n d (n - j) j
      _ = (2 ^ n * d) % (2 ^ n - 1) := by
        rw [Nat.sub_add_cancel (Nat.le_of_lt hjlt)]
      _ = d % (2 ^ n - 1) := by
        simpa only [Nat.ModEq, one_mul] using (power_period n).mul_right d
  simpa only [orbit_mod_base] using orbit_subset_of_mem hn hback

theorem orbit_eq_or_disjoint {n d e : ℕ} (hn : 0 < n) :
    orbit n d = orbit n e ∨ Disjoint (orbit n d) (orbit n e) := by
  by_cases h : orbit n d = orbit n e
  · exact Or.inl h
  · right
    apply Finset.disjoint_left.mpr
    intro x hxd hxe
    exact h ((orbit_eq_of_mem hn hxd).symm.trans (orbit_eq_of_mem hn hxe))

theorem orbit_card {n d : ℕ} (hn : 2 ≤ n)
    (hd : Nat.gcd d (2 ^ n - 1) = 1) :
    (orbit n d).card = n := by
  have hcop : Nat.gcd (2 ^ n - 1) d = 1 := by
    simpa only [Nat.gcd_comm] using hd
  have hinj : Set.InjOn (fun k : ℕ => (2 ^ k * d) % (2 ^ n - 1))
      (↑(Finset.range n) : Set ℕ) := by
    intro i hi j hj hij
    have hmod : Nat.ModEq (2 ^ n - 1) (2 ^ i * d) (2 ^ j * d) := hij
    have hcancel := Nat.ModEq.cancel_right_of_coprime hcop hmod
    have heq : (2 : ℕ) ^ i = 2 ^ j :=
      hcancel.eq_of_lt_of_lt
        (power_lt_modulus hn (Finset.mem_range.mp hi))
        (power_lt_modulus hn (Finset.mem_range.mp hj))
    exact Nat.pow_right_injective (by decide : 2 ≤ (2 : ℕ)) heq
  simpa only [orbit, Finset.card_range] using
    (Finset.card_image_of_injOn hinj)

/- Arithmetic for preservation of the canonical admissible exponent domain. -/

theorem two_coprime_mersenne {n : ℕ} (hn : 0 < n) :
    Nat.Coprime 2 (2 ^ n - 1) := by
  apply Nat.coprime_of_mul_modEq_one (2 ^ (n - 1))
  rw [mul_comm, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ n)]
  exact power_period n

theorem orbit_member_coprime {n d e : ℕ} (hn : 0 < n)
    (hd : Nat.gcd d (2 ^ n - 1) = 1) (he : e ∈ orbit n d) :
    Nat.gcd e (2 ^ n - 1) = 1 := by
  obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp he
  have hprod : Nat.Coprime (2 ^ k * d) (2 ^ n - 1) :=
    Nat.coprime_mul_iff_left.mpr ⟨(two_coprime_mersenne hn).pow_left k, hd⟩
  exact (Nat.mod_modEq (2 ^ k * d) (2 ^ n - 1)).gcd_eq.trans hprod

theorem orbit_member_Icc {n d e : ℕ} (hn : 2 ≤ n)
    (hd : Nat.gcd d (2 ^ n - 1) = 1) (he : e ∈ orbit n d) :
    e ∈ Finset.Icc 1 (2 ^ n - 2) := by
  have hfour : 4 ≤ 2 ^ n := by
    simpa using (Nat.pow_le_pow_right (by decide : 0 < 2) hn)
  have hlt : e < 2 ^ n - 1 := by
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp he
    exact Nat.mod_lt _ (by omega)
  have hcop := orbit_member_coprime (by omega : 0 < n) hd he
  have hne : e ≠ 0 := by
    intro he0
    rw [he0, Nat.gcd_zero_left] at hcop
    omega
  exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩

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

end

end

section

open OMA.S_oeis_a401119
open Classical

theorem subfield_mersenne_dvd {t n : ℕ} (h : t ∣ n) : 2^t-1 ∣ 2^n-1 := by
  apply Nat.gcd_eq_left_iff_dvd.mp
  rw [Nat.pow_sub_one_gcd_pow_sub_one, Nat.gcd_eq_left_iff_dvd.mpr h]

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

theorem even_subfield_preserves_four {t n d : ℕ} (ht : 2 ≤ t) (hn : 0<n) (he : Even t)
    (hdiv : t ∣ n) (hd : d ≠ 0) (hc : Nat.gcd d (2^n-1)=1) (hdu : diffUnif n d=4) :
    diffUnif t (d%(2^t-1))=4 := by
  obtain ⟨hr,hu⟩ := subfield_unit_residue ht hdiv hc
  have hp := Nat.ne_of_gt (Finset.mem_Icc.mp hr).1
  apply (diffUnif_four_iff_le_four_of_coprime_even (by omega : 0<t) he hp hu).mpr
  exact (diffUnif_subfield_mod_le (by omega : t ≠ 0) (by omega : n ≠ 0) hdiv d hd hp).trans hdu.le

theorem even_subfield_admissible_residue {t n d : ℕ} (ht : 2 ≤ t) (hn : 0<n)
    (he : Even t) (hdiv : t ∣ n)
    (hd : d ∈ (Finset.Icc 1 (2^n-2)).filter (fun j => Nat.gcd j (2^n-1)=1 ∧ diffUnif n j=4)) :
    d%(2^t-1) ∈ (Finset.Icc 1 (2^t-2)).filter
      (fun j => Nat.gcd j (2^t-1)=1 ∧ diffUnif t j=4) := by
  obtain ⟨hI,hc,hu⟩ := Finset.mem_filter.mp hd
  obtain ⟨hr,hcop⟩ := subfield_unit_residue ht hdiv hc
  exact Finset.mem_filter.mpr ⟨hr,hcop,even_subfield_preserves_four ht hn he hdiv
    (Nat.ne_of_gt (Finset.mem_Icc.mp hI).1) hc hu⟩

theorem frobenius_orbit_restrict {n t : ℕ} (hn : 0<n) (ht : 0<t) (hdiv : t ∣ n) (d : ℕ) :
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

theorem even_subfield_admissible_orbit {t n : ℕ} (ht : 2≤t) (hn : 0<n)
    (he : Even t) (hdiv : t ∣ n) (u : Finset ℕ)
    (hu : u ∈ ((Finset.Icc 1 (2^n-2)).filter (fun j => Nat.gcd j (2^n-1)=1 ∧
      diffUnif n j=4)).image (orbit n)) :
    u.image (fun x => x%(2^t-1)) ∈ ((Finset.Icc 1 (2^t-2)).filter
      (fun j => Nat.gcd j (2^t-1)=1 ∧ diffUnif t j=4)).image (orbit t) := by
  rcases Finset.mem_image.mp hu with ⟨d,hd,rfl⟩
  exact Finset.mem_image.mpr ⟨d%(2^t-1),even_subfield_admissible_residue ht hn he hdiv hd,
    (frobenius_orbit_restrict hn (by omega) hdiv d).symm⟩

theorem unique_subfield_forces_inverse_orbit {t n d : ℕ} (ht : 2≤t) (hn : 0<n)
    (he : Even t) (hdiv : t ∣ n) (hone : a t=1)
    (hd : d ∈ (Finset.Icc 1 (2^n-2)).filter (fun j => Nat.gcd j (2^n-1)=1 ∧ diffUnif n j=4)) :
    orbit t (d%(2^t-1)) = orbit t (2^t-2) := by
  let S := ((Finset.Icc 1 (2^t-2)).filter
    (fun j => Nat.gcd j (2^t-1)=1 ∧ diffUnif t j=4)).image (orbit t)
  have hc : S.card=1 := hone
  have hi : orbit t (2^t-2) ∈ S := inverse_orbit_mem ht he
  have hj : orbit t (d%(2^t-1)) ∈ S := Finset.mem_image.mpr
    ⟨d%(2^t-1),even_subfield_admissible_residue ht hn he hdiv hd,rfl⟩
  by_contra hne
  have hsub : ({orbit t (d%(2^t-1)), orbit t (2^t-2)} : Finset (Finset ℕ)) ⊆ S := by
    intro u hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl
    · exact hj
    · exact hi
  have hh := Finset.card_le_card hsub
  rw [Finset.card_pair hne,hc] at hh
  omega

theorem unique_even_subfield_normal_form {t n d : ℕ} (ht : 2≤t) (hn : 0<n)
    (he : Even t) (hdiv : t ∣ n) (hone : a t=1)
    (hd : d ∈ (Finset.Icc 1 (2^n-2)).filter (fun j => Nat.gcd j (2^n-1)=1 ∧ diffUnif n j=4)) :
    ∃ e ∈ orbit n d, ∃ u : ℕ, e+1=(2^t-1)*u := by
  have him := (frobenius_orbit_restrict hn (by omega) hdiv d).trans
    (unique_subfield_forces_inverse_orbit ht hn he hdiv hone hd)
  have hq : 4 ≤ 2^t := Nat.pow_le_pow_right (by decide : 0<2) ht
  have hself : 2^t-2 ∈ orbit t (2^t-2) := by
    apply Finset.mem_image.mpr
    refine ⟨0,Finset.mem_range.mpr (by omega),?_⟩
    simp only [pow_zero,one_mul,Nat.mod_eq_of_lt (by omega : 2^t-2 < 2^t-1)]
  rw [← him] at hself
  obtain ⟨e,heorb,her⟩ := Finset.mem_image.mp hself
  refine ⟨e,heorb,e/(2^t-1)+1,?_⟩
  have hsum := Nat.mod_add_div e (2^t-1)
  change e%(2^t-1)=2^t-2 at her
  rw [mul_add,mul_one]
  omega

end

section

open OMA.S_oeis_a401119

variable {K : Type*} [Field K] [CharP K 2]

theorem kasami_thirteen_derivative_polynomial (x : K) :
    (x + 1) ^ 13 + x ^ 13 =
      (x ^ 2 + x) ^ 4 * (x ^ 2 + x) ^ 2 + (x ^ 2 + x) ^ 4 * (x ^ 2 + x) +
        (x ^ 2 + x) ^ 2 + (x ^ 2 + x) + 1 := by
  have hchar : (2 : K) = 0 := by
    rw [← one_add_one_eq_two]
    exact CharTwo.add_self_eq_zero 1
  linear_combination (x ^ 13 + 6 * x ^ 12 + 36 * x ^ 11 + 135 * x ^ 10 + 345 * x ^ 9 + 631 * x ^ 8 + 850 * x ^ 7 + 855 * x ^ 6 + 643 * x ^ 5 + 357 * x ^ 4 + 142 * x ^ 3 + 38 * x ^ 2 + 6 * x) * hchar

theorem kasami_six_fiber_certificate [Finite K] (b t : K)
    (hb : b ^ 4 + b ^ 3 + b ^ 2 + b + 1 = 0) (ht : t ^ 2 + t = b) :
    6 ≤ (differenceFiber 13 (1 : K) (b ^ 2)).ncard := by
  classical
  have hchar : (2 : K) = 0 := by
    rw [← one_add_one_eq_two]
    exact CharTwo.add_self_eq_zero 1
  have hneq {x y c : K} (h : (x - y) * c = 1) : x ≠ y := by
    intro he
    rw [he, sub_self, zero_mul] at h
    exact zero_ne_one h
  have hD0 : ((t) + 1) ^ 13 + (t) ^ 13 = b ^ 2 := by
    have hz : (t) ^ 2 + (t) = (b) := by
      linear_combination (1) * ht
    have hz4 : (b) ^ 4 = (b ^ 3 + b ^ 2 + b + 1) := by
      calc
        (b) ^ 4 = ((b) ^ 2) ^ 2 := by ring
        _ = (b ^ 2) ^ 2 := by rfl
        _ = (b ^ 3 + b ^ 2 + b + 1) := by
          linear_combination (1) * hb + (-b ^ 3 - b ^ 2 - b - 1) * hchar
    rw [kasami_thirteen_derivative_polynomial, hz, hz4]
    linear_combination (b + 1) * hb
  have hD1 : ((t + 1) + 1) ^ 13 + (t + 1) ^ 13 = b ^ 2 := by
    rw [CharTwo.add_cancel_right, add_comm]
    exact hD0
  have hD2 : ((t + b ^ 4) + 1) ^ 13 + (t + b ^ 4) ^ 13 = b ^ 2 := by
    have hz : (t + b ^ 4) ^ 2 + (t + b ^ 4) = (b ^ 2 + 1) := by
      linear_combination (1) * ht + (2 * t + b ^ 4 - b ^ 3 + 1) * hb + (-b ^ 3 * t - b ^ 2 * t - b * t - t - b ^ 2 - 1) * hchar
    have hz2 : (b ^ 2 + 1) ^ 2 = (b ^ 3 + b ^ 2 + b) := by
      linear_combination (1) * hb + (-b ^ 3 - b) * hchar
    have hz4 : (b ^ 2 + 1) ^ 4 = (b ^ 3 + 1) := by
      calc
        (b ^ 2 + 1) ^ 4 = ((b ^ 2 + 1) ^ 2) ^ 2 := by ring
        _ = (b ^ 3 + b ^ 2 + b) ^ 2 := by rw [hz2]
        _ = (b ^ 3 + 1) := by
          linear_combination (b ^ 2 + b + 1) * hb + (-b ^ 3 - b ^ 2 - b - 1) * hchar
    rw [kasami_thirteen_derivative_polynomial, hz, hz4, hz2]
    linear_combination (b ^ 2 + b - 1) * hb + (b ^ 3 + b ^ 2 + b + 2) * hchar
  have hD3 : ((t + b ^ 4 + 1) + 1) ^ 13 + (t + b ^ 4 + 1) ^ 13 = b ^ 2 := by
    rw [CharTwo.add_cancel_right, add_comm]
    exact hD2
  have hD4 : ((b ^ 2 * t + b ^ 3) + 1) ^ 13 + (b ^ 2 * t + b ^ 3) ^ 13 = b ^ 2 := by
    have hz : (b ^ 2 * t + b ^ 3) ^ 2 + (b ^ 2 * t + b ^ 3) = (b ^ 3 * t + b * t + t + b ^ 3 + b + 1) := by
      linear_combination (b ^ 4) * ht + (2 * b * t - 3 * t + b ^ 2 - 1) * hb + (b ^ 2 * t + t) * hchar
    have hz2 : (b ^ 3 * t + b * t + t + b ^ 3 + b + 1) ^ 2 = (b ^ 2 * t + b * t + t + b ^ 3 + 1) := by
      linear_combination (b ^ 6 + 2 * b ^ 4 + 2 * b ^ 3 + b ^ 2 + 2 * b + 1) * ht + (b ^ 2 * t - b * t + 2 * t + b ^ 3 + b + 2) * hb + (-b ^ 2 * t - t - b ^ 3 - 1) * hchar
    have hz4 : (b ^ 3 * t + b * t + t + b ^ 3 + b + 1) ^ 4 = (b ^ 3 * t + b * t + b ^ 3) := by
      calc
        (b ^ 3 * t + b * t + t + b ^ 3 + b + 1) ^ 4 = ((b ^ 3 * t + b * t + t + b ^ 3 + b + 1) ^ 2) ^ 2 := by ring
        _ = (b ^ 2 * t + b * t + t + b ^ 3 + 1) ^ 2 := by rw [hz2]
        _ = (b ^ 3 * t + b * t + b ^ 3) := by
          linear_combination (b ^ 4 + 2 * b ^ 3 + 3 * b ^ 2 + 2 * b + 1) * ht + (2 * b * t - t + b ^ 2 + 1) * hb + (-b ^ 3 * t - b ^ 2 * t - b * t + t + b ^ 3) * hchar
    rw [kasami_thirteen_derivative_polynomial, hz, hz4, hz2]
    linear_combination (b ^ 6 + b ^ 5 + 3 * b ^ 4 + 3 * b ^ 3 + 2 * b ^ 2 + 2 * b) * ht + (2 * b ^ 2 * t - 2 * b * t + 2 * t + b ^ 3 + 2 * b ^ 2 + 1) * hb + (-b ^ 2 * t + b * t + b ^ 3 - b ^ 2 + 1) * hchar
  have hD5 : ((b ^ 2 * t + b ^ 3 + 1) + 1) ^ 13 + (b ^ 2 * t + b ^ 3 + 1) ^ 13 = b ^ 2 := by
    rw [CharTwo.add_cancel_right, add_comm]
    exact hD4
  have h01 : (t) ≠ (t + 1) := by
    apply hneq (c := 1)
    linear_combination (-1) * hchar
  have h02 : (t) ≠ (t + b ^ 4) := by
    apply hneq (c := b)
    linear_combination (-b + 1) * hb + (-1) * hchar
  have h03 : (t) ≠ (t + b ^ 4 + 1) := by
    apply hneq (c := b ^ 3 + b + 1)
    linear_combination (-b ^ 3 + b ^ 2 - b) * hb + (-1) * hchar
  have h04 : (t) ≠ (b ^ 2 * t + b ^ 3) := by
    apply hneq (c := b ^ 3 * t + b * t + t + b ^ 3 + b)
    linear_combination (-b ^ 5 - b ^ 2 + b + 1) * ht + (-b ^ 2 * t + b * t - t - 2 * b ^ 2 + 2 * b - 1) * hb + (b ^ 2 * t + b ^ 2) * hchar
  have h05 : (t) ≠ (b ^ 2 * t + b ^ 3 + 1) := by
    apply hneq (c := b ^ 2 * t + b * t + t + 1)
    linear_combination (-b ^ 4 - b ^ 3 + b + 1) * ht + (-b * t + t - b) * hb + (-b ^ 2 * t - b * t - t + b ^ 2 + b - 1) * hchar
  have h12 : (t + 1) ≠ (t + b ^ 4) := by
    apply hneq (c := b ^ 3 + b + 1)
    linear_combination (-b ^ 3 + b ^ 2 - b) * hb + (b ^ 3 + b) * hchar
  have h13 : (t + 1) ≠ (t + b ^ 4 + 1) := by
    apply hneq (c := b)
    linear_combination (-b + 1) * hb + (-1) * hchar
  have h14 : (t + 1) ≠ (b ^ 2 * t + b ^ 3) := by
    apply hneq (c := b ^ 2 * t + b * t + t + 1)
    linear_combination (-b ^ 4 - b ^ 3 + b + 1) * ht + (-b * t + t - b) * hb + (b ^ 2 + b) * hchar
  have h15 : (t + 1) ≠ (b ^ 2 * t + b ^ 3 + 1) := by
    apply hneq (c := b ^ 3 * t + b * t + t + b ^ 3 + b)
    linear_combination (-b ^ 5 - b ^ 2 + b + 1) * ht + (-b ^ 2 * t + b * t - t - 2 * b ^ 2 + 2 * b - 1) * hb + (b ^ 2 * t + b ^ 2) * hchar
  have h23 : (t + b ^ 4) ≠ (t + b ^ 4 + 1) := by
    apply hneq (c := 1)
    linear_combination (-1) * hchar
  have h24 : (t + b ^ 4) ≠ (b ^ 2 * t + b ^ 3) := by
    apply hneq (c := b * t + b ^ 2 + b + 1)
    linear_combination (-b ^ 3 + b) * ht + (b * t - 3 * t + b ^ 2 - b - 1) * hb + (b ^ 3 * t + b ^ 2 * t + b * t + 2 * t + b ^ 2 + b) * hchar
  have h25 : (t + b ^ 4) ≠ (b ^ 2 * t + b ^ 3 + 1) := by
    apply hneq (c := b ^ 2 * t + b ^ 3 + 1)
    linear_combination (-b ^ 4 + b ^ 2) * ht + (b ^ 2 * t - 3 * b * t + 3 * t + b ^ 3 - 2 * b ^ 2 + 2) * hb + (-2 * b ^ 2 * t - t - b ^ 3 - b - 2) * hchar
  have h34 : (t + b ^ 4 + 1) ≠ (b ^ 2 * t + b ^ 3) := by
    apply hneq (c := b ^ 2 * t + b ^ 3 + 1)
    linear_combination (-b ^ 4 + b ^ 2) * ht + (b ^ 2 * t - 3 * b * t + 3 * t + b ^ 3 - 2 * b ^ 2 + 2) * hb + (-b ^ 2 * t - t - b - 1) * hchar
  have h35 : (t + b ^ 4 + 1) ≠ (b ^ 2 * t + b ^ 3 + 1) := by
    apply hneq (c := b * t + b ^ 2 + b + 1)
    linear_combination (-b ^ 3 + b) * ht + (b * t - 3 * t + b ^ 2 - b - 1) * hb + (b ^ 3 * t + b ^ 2 * t + b * t + 2 * t + b ^ 2 + b) * hchar
  have h45 : (b ^ 2 * t + b ^ 3) ≠ (b ^ 2 * t + b ^ 3 + 1) := by
    apply hneq (c := 1)
    linear_combination (-1) * hchar
  have hnot0 : (t) ∉ ({(t + 1), (t + b ^ 4), (t + b ^ 4 + 1), (b ^ 2 * t + b ^ 3), (b ^ 2 * t + b ^ 3 + 1)} : Set K) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨h01, h02, h03, h04, h05⟩
  have hnot1 : (t + 1) ∉ ({(t + b ^ 4), (t + b ^ 4 + 1), (b ^ 2 * t + b ^ 3), (b ^ 2 * t + b ^ 3 + 1)} : Set K) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨h12, h13, h14, h15⟩
  have hnot2 : (t + b ^ 4) ∉ ({(t + b ^ 4 + 1), (b ^ 2 * t + b ^ 3), (b ^ 2 * t + b ^ 3 + 1)} : Set K) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨h23, h24, h25⟩
  have hnot3 : (t + b ^ 4 + 1) ∉ ({(b ^ 2 * t + b ^ 3), (b ^ 2 * t + b ^ 3 + 1)} : Set K) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨h34, h35⟩
  have hsize : ({(t), (t + 1), (t + b ^ 4), (t + b ^ 4 + 1), (b ^ 2 * t + b ^ 3), (b ^ 2 * t + b ^ 3 + 1)} : Set K).ncard = 6 := by
    rw [Set.ncard_insert_of_notMem hnot0, Set.ncard_insert_of_notMem hnot1, Set.ncard_insert_of_notMem hnot2, Set.ncard_insert_of_notMem hnot3, Set.ncard_pair h45]
  have hsub : ({(t), (t + 1), (t + b ^ 4), (t + b ^ 4 + 1), (b ^ 2 * t + b ^ 3), (b ^ 2 * t + b ^ 3 + 1)} : Set K) ⊆ differenceFiber 13 1 (b ^ 2) := by
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hD0
    · exact hD1
    · exact hD2
    · exact hD3
    · exact hD4
    · exact hD5
  rw [← hsize]
  exact Set.ncard_le_ncard hsub

theorem exists_nontrivial_fifth_root_256 :
    ∃ b : GaloisField 2 8, b ≠ 1 ∧ b ^ 5 = 1 := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hdiv : 5 ∣ Nat.card (GaloisField 2 8)ˣ := by
    rw [Nat.card_units, GaloisField.card 2 8 (by decide : (8 : ℕ) ≠ 0)]
    decide
  obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card' (G := (GaloisField 2 8)ˣ) 5 hdiv
  refine ⟨(u : GaloisField 2 8), ?_, ?_⟩
  · intro h
    have h1 : u = 1 := Units.ext h
    simp [h1] at hu
  · have h5 : u ^ 5 = 1 := by rw [← hu, pow_orderOf_eq_one]
    have h := congrArg (fun v : (GaloisField 2 8)ˣ => (v : GaloisField 2 8)) h5
    simpa only [Units.val_pow_eq_pow_val, Units.val_one] using h

theorem six_le_diffUnif_eight_thirteen : 6 ≤ diffUnif 8 13 := by
  obtain ⟨b, hb1, hb5⟩ := exists_nontrivial_fifth_root_256
  have hb : b ^ 4 + b ^ 3 + b ^ 2 + b + 1 = 0 := by
    have h : (b - 1) * (b ^ 4 + b ^ 3 + b ^ 2 + b + 1) = 0 := by
      calc
        _ = b ^ 5 - 1 := by ring
        _ = 0 := by rw [hb5, sub_self]
    exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hb1)
  have hfixed : b ^ (2 ^ 4) = b := by
    calc
      _ = (b ^ 5) ^ 3 * b := by ring
      _ = b := by rw [hb5, one_pow, one_mul]
  obtain ⟨t, ht⟩ := (galoisField_artinSchreier_iff (n := 8) (by decide) b).mpr
    (asTraceSum_double_of_fixed (m := 4) hfixed)
  exact (kasami_six_fiber_certificate b t hb ht).trans
    (ncard_differenceFiber_le_diffUnif 8 13 1 (b ^ 2) one_ne_zero)

end

section

open OMA.S_oeis_a401119

noncomputable def mersenneInverse (n d : ℕ) : ℕ :=
  ((d : ZMod (2 ^ n - 1))⁻¹).val

theorem mersenne_one_lt {n : ℕ} (hn : 2 ≤ n) : 1 < 2 ^ n - 1 := by
  have hq : 4 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 0 < 2) hn
  omega

theorem mersenne_inverse_spec {n d : ℕ} (hd : Nat.gcd d (2 ^ n - 1) = 1) :
    Nat.ModEq (2 ^ n - 1) (d * mersenneInverse n d) 1 := by
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  rw [Nat.cast_mul, Nat.cast_one]
  exact ZMod.mul_val_inv hd

theorem mersenne_inverse_lt {n : ℕ} (hn : 2 ≤ n) (d : ℕ) :
    mersenneInverse n d < 2 ^ n - 1 := by
  have hm := mersenne_one_lt hn
  let : NeZero (2 ^ n - 1) := ⟨by omega⟩
  exact ZMod.val_lt _

theorem mersenne_inverse_pos {n d : ℕ} (hn : 2 ≤ n) (hd : Nat.gcd d (2 ^ n - 1) = 1) :
    0 < mersenneInverse n d := by
  have hm := mersenne_one_lt hn
  have hs := mersenne_inverse_spec hd
  change (d * mersenneInverse n d) % (2 ^ n - 1) = 1 % (2 ^ n - 1) at hs
  by_contra! h
  have hz : mersenneInverse n d = 0 := by omega
  rw [hz, Nat.mul_zero, Nat.zero_mod, Nat.mod_eq_of_lt hm] at hs
  omega

theorem mersenne_inverse_coprime {n d : ℕ} (hd : Nat.gcd d (2 ^ n - 1) = 1) :
    Nat.gcd (mersenneInverse n d) (2 ^ n - 1) = 1 := by
  apply (Nat.coprime_of_mul_modEq_one d ?_).gcd_eq_one
  simpa only [Nat.mul_comm (mersenneInverse n d) d] using mersenne_inverse_spec hd

theorem mersenne_inverse_eq_of_modEq {n d e : ℕ} (he : e < 2 ^ n - 1)
    (h : Nat.ModEq (2 ^ n - 1) (d * e) 1) : mersenneInverse n d = e := by
  have hcast : (d : ZMod (2 ^ n - 1)) * (e : ZMod (2 ^ n - 1)) = 1 := by
    simpa only [Nat.cast_mul, Nat.cast_one] using
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr h
  have hi := ZMod.inv_eq_of_mul_eq_one _ _ _ hcast
  exact (congrArg ZMod.val hi).trans (ZMod.val_natCast_of_lt he)

theorem mersenne_inverse_involution {n d : ℕ} (hdlt : d < 2 ^ n - 1)
    (hd : Nat.gcd d (2 ^ n - 1) = 1) :
    mersenneInverse n (mersenneInverse n d) = d := by
  apply mersenne_inverse_eq_of_modEq hdlt
  simpa only [Nat.mul_comm (mersenneInverse n d) d] using mersenne_inverse_spec hd

theorem mersenne_inverse_shift {n d t : ℕ} (hn : 2 ≤ n) (ht : t < n)
    (hd : Nat.gcd d (2 ^ n - 1) = 1) :
    mersenneInverse n ((2 ^ t * d) % (2 ^ n - 1)) =
      (2 ^ (n - t) * mersenneInverse n d) % (2 ^ n - 1) := by
  have hm := mersenne_one_lt hn
  apply mersenne_inverse_eq_of_modEq (Nat.mod_lt _ (by omega))
  have hs := (Nat.mod_modEq (2 ^ t * d) (2 ^ n - 1)).mul
    (Nat.mod_modEq (2 ^ (n - t) * mersenneInverse n d) (2 ^ n - 1))
  apply hs.trans
  have he : (2 ^ t * d) * (2 ^ (n - t) * mersenneInverse n d) =
      2 ^ n * (d * mersenneInverse n d) := by
    calc
      _ = 2 ^ (t + (n - t)) * (d * mersenneInverse n d) := by rw [pow_add]; ring
      _ = _ := by rw [show t + (n - t) = n by omega]
  rw [he]
  simpa only [one_mul] using (power_period n).mul (mersenne_inverse_spec hd)

theorem mersenne_inverse_mem_of_mem {n d e : ℕ} (hn : 2 ≤ n)
    (hd : Nat.gcd d (2 ^ n - 1) = 1) (he : e ∈ orbit n d) :
    mersenneInverse n e ∈ orbit n (mersenneInverse n d) := by
  rcases Finset.mem_image.mp he with ⟨t, ht, rfl⟩
  have htlt := Finset.mem_range.mp ht
  apply Finset.mem_image.mpr
  refine ⟨(n - t) % n, Finset.mem_range.mpr (Nat.mod_lt _ (by omega)), ?_⟩
  exact (power_index_remainder n (mersenneInverse n d) (n - t)).symm.trans
    (mersenne_inverse_shift hn htlt hd).symm

theorem mersenne_orbit_member_lt {n d e : ℕ} (hn : 2 ≤ n) (he : e ∈ orbit n d) :
    e < 2 ^ n - 1 := by
  rcases Finset.mem_image.mp he with ⟨t, _ht, rfl⟩
  have hm := mersenne_one_lt hn
  exact Nat.mod_lt _ (by omega)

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

theorem mersenne_inverse_orbit_eq_iff {n d e : ℕ} (hn : 2 ≤ n)
    (hdlt : d < 2 ^ n - 1) (hd : Nat.gcd d (2 ^ n - 1) = 1)
    (helt : e < 2 ^ n - 1) (he : Nat.gcd e (2 ^ n - 1) = 1) :
    orbit n (mersenneInverse n d) = orbit n (mersenneInverse n e) ↔ orbit n d = orbit n e := by
  constructor
  · intro hi
    have hh := congrArg (fun u : Finset ℕ => u.image (mersenneInverse n)) hi
    change (orbit n (mersenneInverse n d)).image (mersenneInverse n) =
      (orbit n (mersenneInverse n e)).image (mersenneInverse n) at hh
    rw [mersenne_inverse_image_orbit hn (mersenne_inverse_lt hn d) (mersenne_inverse_coprime hd),
      mersenne_inverse_image_orbit hn (mersenne_inverse_lt hn e) (mersenne_inverse_coprime he),
      mersenne_inverse_involution hdlt hd, mersenne_inverse_involution helt he] at hh
    exact hh
  · intro h
    rw [← mersenne_inverse_image_orbit hn hdlt hd, ← mersenne_inverse_image_orbit hn helt he, h]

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

end

end MathFleet.W23.A401119
