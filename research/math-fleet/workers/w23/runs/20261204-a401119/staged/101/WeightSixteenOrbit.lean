import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.WeightSixteenField
import Mathlib

namespace MathFleet.W23.A401119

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

open OMA.S_oeis_a401119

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
open Classical

theorem unique_subfield_forces_inverse_orbit {t n d : ℕ} (ht : 2≤ t) (hn : 0< n)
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

end

section

open OMA.S_oeis_a401119

theorem unique_subfield_forces_exact_projected_weight {t n d : ℕ} (ht : 2 ≤ t) (hn : 0 < n)
    (he : Even t) (hdiv : t ∣ n) (ha : a t=1) (hd : d∈densityCandidates n) :
    binaryWeight (d%(2^t-1))=t-1 := by
  have horb:=unique_subfield_forces_inverse_orbit ht hn he hdiv ha hd
  have hself : d%(2^t-1)∈orbit t (d%(2^t-1)) := by
    refine Finset.mem_image.mpr ⟨0,Finset.mem_range.mpr (by omega),?_⟩
    simp
  rw [horb] at hself
  have hp : 2 ≤ (2:ℕ)^t:=Nat.pow_le_pow_right (by decide) (show 1 ≤ t by omega)
  exact (binary_weight_of_orbit_mem ht (by omega : 2^t-2 < 2^t-1) hself).trans
    (inverse_binary_weight (by omega))

theorem unique_subfield_minimal_terms_distinct {t n a b : ℕ} (ht : 3 ≤ t) (hn : 0 < n)
    (he : Even t) (hdiv : t ∣ n) (hcount : OMA.S_oeis_a401119.a t=1)
    (L : List ℕ) (hL : L.length+3=t) (hd : 2^a+2^b+binaryTermSum L∈densityCandidates n) :
    a%t≠b%t := by
  intro h
  have hw:=unique_subfield_forces_exact_projected_weight (by omega) hn he hdiv hcount hd
  have hc:=binary_weight_strict_of_congruent_pair (by omega : 2 ≤ t) h L
  omega

end

section

variable {K : Type*} [Field K]
variable [CharP K 2]

theorem diffUnif_shift_mod (n d k : ℕ) (hn : n ≠ 0) (hd : d ≠ 0)
    (hr : (2 ^ k * d) % (2 ^ n - 1) ≠ 0) :
    OMA.S_oeis_a401119.diffUnif n ((2 ^ k * d) % (2 ^ n - 1)) =
      OMA.S_oeis_a401119.diffUnif n d := by
  calc
    OMA.S_oeis_a401119.diffUnif n ((2 ^ k * d) % (2 ^ n - 1)) =
        OMA.S_oeis_a401119.diffUnif n (2 ^ k * d) :=
      (diffUnif_mod n (2 ^ k * d) hn
        (Nat.mul_ne_zero (pow_ne_zero k (by decide)) hd) hr).symm
    _ = OMA.S_oeis_a401119.diffUnif n d := diffUnif_frobenius n d k

end

section

open OMA.S_oeis_a401119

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

end

section

open Classical
open OMA.S_oeis_a401119
open scoped BigOperators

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

end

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

end

section

open OMA.S_oeis_a401119
open OMA.S_oeis_a401119
open OMA.S_oeis_a401119

noncomputable def densityCandidateUnit {n : ℕ} (x : ↥(densityCandidates n)) :
    (ZMod (2^n-1))ˣ :=
  ZMod.unitOfCoprime x.val (Finset.mem_filter.mp x.property).2.1

theorem densityCandidateUnit_injective {n : ℕ} (hn : 2 ≤ n) :
    Function.Injective (densityCandidateUnit (n:=n)) := by
  intro x y h
  apply Subtype.ext
  have hq : 4 ≤ 2^n := Nat.pow_le_pow_right (by decide : 0 < 2) hn
  have hx := Finset.mem_Icc.mp (Finset.mem_filter.mp x.property).1
  have hy := Finset.mem_Icc.mp (Finset.mem_filter.mp y.property).1
  have hc := congrArg (fun u : (ZMod (2^n-1))ˣ => (u : ZMod (2^n-1))) h
  change (x.val : ZMod (2^n-1)) = (y.val : ZMod (2^n-1)) at hc
  have hh := (ZMod.natCast_eq_natCast_iff' _ _ _).mp hc
  simpa only [Nat.mod_eq_of_lt (show x.val < 2^n-1 by omega),
    Nat.mod_eq_of_lt (show y.val < 2^n-1 by omega)] using hh

theorem density_bound_of_group_projection {A B G H : Type*} [Group G] [Group H]
    [Fintype A] [Fintype B] [Fintype G] [Fintype H] (f : G →* H)
    (hf : Function.Surjective f) (u : A → G) (hu : Function.Injective u)
    (v : B → H) (p : A → B) (hp : ∀ x, f (u x) = v (p x)) :
    Fintype.card A * Fintype.card H ≤ Fintype.card B * Fintype.card G := by
  classical
  let lift : H → G := fun h => (hf h).choose
  have hl (h : H) : f (lift h) = h := (hf h).choose_spec
  let g : A × H → B × G := fun z => (p z.1, u z.1 * lift z.2)
  have hgi : Function.Injective g := by
    rintro ⟨x,h⟩ ⟨y,k⟩ he
    have hxy : p x = p y := congrArg Prod.fst he
    have hmul : u x * lift h = u y * lift k := congrArg Prod.snd he
    have ha := congrArg f hmul
    rw [map_mul,map_mul,hp x,hp y,hxy,hl h,hl k] at ha
    have hh : h = k := mul_left_cancel ha
    subst k
    have hx : x = y := hu (mul_right_cancel hmul)
    subst y
    rfl
  simpa only [Fintype.card_prod] using Fintype.card_le_of_injective g hgi

theorem admissible_density_subfield_bound {t n : ℕ} (ht : 2 ≤ t) (hn : 0< n)
    (he : Even t) (hdiv : t ∣ n) :
    (n * a n) * Nat.totient (2^t-1) ≤ (t * a t) * Nat.totient (2^n-1) := by
  classical
  let hn2 : 2 ≤ n := ht.trans (Nat.le_of_dvd hn hdiv)
  have qt : 4 ≤ 2^t := Nat.pow_le_pow_right (by decide : 0 < 2) ht
  have qn : 4 ≤ 2^n := Nat.pow_le_pow_right (by decide : 0 < 2) hn2
  let : NeZero (2^n-1) := ⟨by omega⟩
  let : NeZero (2^t-1) := ⟨by omega⟩
  let D := subfield_mersenne_dvd hdiv
  let f := ZMod.unitsMap D
  let p : ↥(densityCandidates n) → ↥(densityCandidates t) := fun x =>
    ⟨x.val % (2^t-1),even_subfield_admissible_residue ht hn he hdiv x.property⟩
  have hp (x : ↥(densityCandidates n)) : f (densityCandidateUnit x) = densityCandidateUnit (p x) := by
    apply Units.ext
    change ((ZMod.unitsMap D (densityCandidateUnit x) : (ZMod (2^t-1))ˣ) : ZMod (2^t-1)) =
      ((x.val % (2^t-1) : ℕ) : ZMod (2^t-1))
    rw [ZMod.unitsMap_val,ZMod.natCast_mod]
    change (ZMod.cast (x.val : ZMod (2^n-1)) : ZMod (2^t-1)) = (x.val : ZMod (2^t-1))
    exact ZMod.cast_natCast D _
  have h := density_bound_of_group_projection f (ZMod.unitsMap_surjective D)
    densityCandidateUnit (densityCandidateUnit_injective hn2) densityCandidateUnit p hp
  have cn (k : ℕ) (hk : 2≤ k) : Fintype.card ↥(densityCandidates k)=k*a k := by
    calc
      Fintype.card ↥(densityCandidates k) = (densityCandidates k).card := Fintype.card_coe _
      _ = k*a k := admissible_card_eq_mul_a hk
  simpa only [cn n hn2,cn t ht,ZMod.card_units_eq_totient] using h

end

section

open OMA.S_oeis_a401119

def packed16WitnessRows (i : Fin 6) (j : Fin 10) : ℕ × ℕ × List ℕ :=
  ![![(127,23462,[342,1662,1832]), (191,28883,[594,966,3826]), (223,10209,[2132,6460,6506]), (239,2978,[1460,1642,5186]), (247,38436,[3056,4362,4384]), (251,18819,[72,1122,7092]), (509,55317,[3082,4924,5894]), (637,60632,[1722,2236,4710]), (701,46158,[1006,1012,4428]), (733,63657,[634,1778,3598])],
    ![(749,10105,[1464,5592,6534]), (757,6089,[1454,2742,2880]), (761,33045,[212,588,4138]), (1019,16402,[392,1434,1842]), (1147,7095,[2052,2458,4316]), (1211,42362,[298,1818,2246]), (1243,5039,[1070,3900,4492]), (1259,37973,[364,2040,3626]), (1267,4867,[3618,3812,4660]), (1271,1,[0,1488,2050])],
    ![(1273,17426,[3044,3414,5398]), (1721,34555,[1062,4560,5694]), (1753,13263,[546,3328,6824]), (1769,51076,[1436,2028,6826]), (1781,12541,[60,1170,6436]), (2039,824,[1586,2662,7450]), (2167,47209,[1112,1114,1490]), (2231,569,[38,714,1094]), (2279,42146,[372,2796,6752]), (2287,64534,[3534,5528,5580])],
    ![(2291,37993,[3578,4850,7860]), (2293,35577,[92,1440,3460]), (2549,8705,[1144,3916,4476]), (2741,3342,[2370,6470,7728]), (2789,40377,[1122,2396,4862]), (2801,43511,[896,5724,9760]), (2803,24167,[3402,4670,4964]), (3059,36202,[2238,4820,6776]), (3283,64809,[988,3584,5470]), (3761,22491,[1832,4610,5342])],
    ![(3793,19475,[2730,3284,4450]), (3817,63986,[392,1722,1868]), (4079,54203,[1484,2808,4262]), (4717,29589,[4102,4288,4600]), (4781,38117,[1328,3902,8032]), (4829,62862,[3684,3852,6648]), (4843,28761,[3534,4984,7390]), (5227,50711,[1468,3726,3882]), (5323,38886,[1214,3276,4150]), (5609,33399,[596,2126,3148])],
    ![(5737,53000,[798,4380,4636]), (5861,65012,[3680,4538,5092]), (6343,57059,[1460,3210,6680]), (6359,40240,[6474,6758,7214]), (6373,20136,[442,3526,4818]), (6629,1424,[1026,4070,4084]), (6821,35886,[3632,6694,8606]), (6869,36885,[926,4396,9318]), (7897,43262,[2164,2486,2750]), (10933,26115,[1102,1110,6452])]] i j

end

section

variable {R : Type*} [CommRing R]

def packedX (w red a : ℕ) : ℕ :=
  ((a*2) ^^^ (if (a*2).testBit w then red else 0)) % 2^w

def packedMulAux (w red a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, b => (if b.testBit 0 then a else 0) ^^^ packedX w red (packedMulAux w red a k (b/2))

def packedMul (w red a b : ℕ) : ℕ := packedMulAux w red a w b % 2^w

def packedPow (w red a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k+1, d =>
    let p := packedPow w red a k (d/2)
    let sq := packedMul w red p p
    if d % 2 = 1 then packedMul w red sq a else sq

end

section

open OMA.S_oeis_a401119

def packedDifference (w red k d x : ℕ) : ℕ :=
  (packedPow w red (x ^^^ 1) k d) ^^^ (packedPow w red x k d)

def packedPairInputs (xs : List ℕ) : List ℕ := xs.flatMap (fun x => [x, x ^^^ 1])

def packedCollisionCheck (w red k d b : ℕ) (xs : List ℕ) : Bool :=
  decide (d < 2^k) && (((packedPairInputs xs).toFinset.card == 6) &&
    xs.all (fun x => decide (x < 2^w) && (decide ((x ^^^ 1) < 2^w) &&
      (packedDifference w red k d x == b))))

def packed16RowCheck (i : Fin 6) (j : Fin 10) : Bool :=
  let row := packed16WitnessRows i j
  packedCollisionCheck 16 45 16 row.1 row.2.1 row.2.2

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem packed16_frobenius_check : packedPow 16 45 2 17 65536 = 2 := by decide +kernel

def packed16OrderChecks : List (ℕ × ℕ) :=
  [(3,44234),(5,15375),(17,32631),(257,43632)]

end

end MathFleet.W23.A401119
