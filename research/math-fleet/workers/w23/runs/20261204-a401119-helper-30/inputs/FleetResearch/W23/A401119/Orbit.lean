import OMAStatements.S_oeis_a401119
import Mathlib

/-! Source-preserving bounded research integration for oeis-a401119 (@max-otc). Unit orbits and binary weights. -/

namespace MathFleet.W23.A401119

section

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

open OMA.S_oeis_a401119

theorem two_powers_lt_modulus_of_lt {n i j : ℕ} (hn : 3 ≤ n)
    (hij : i < j) (hjn : j < n) :
    2 ^ i + 2 ^ j < 2 ^ n - 1 := by
  have hi2 : i ≤ n - 2 := by omega
  have hj1 : j ≤ n - 1 := by omega
  have hlo : 2 ^ i ≤ 2 ^ (n - 2) :=
    Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hi2
  have hhi : 2 ^ j ≤ 2 ^ (n - 1) :=
    Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hj1
  have hstep : 2 ^ (n - 1) = 2 ^ (n - 2) * 2 := by
    have hs : n - 2 + 1 = n - 1 := by omega
    rw [← hs, pow_succ]
  have hfull : 2 ^ n = 2 ^ (n - 2) * 4 := by
    calc
      2 ^ n = 2 ^ ((n - 2) + 2) :=
        congrArg (fun t : ℕ => (2 : ℕ) ^ t) (by omega)
      _ = 2 ^ (n - 2) * 4 := by norm_num [pow_add]
  have htwo : 2 ≤ 2 ^ (n - 2) := by
    simpa using (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ))
      (show 1 ≤ n - 2 by omega))
  rw [hstep] at hhi
  omega

theorem two_powers_lt_modulus {n i j : ℕ} (hn : 3 ≤ n)
    (hin : i < n) (hjn : j < n) (hne : i ≠ j) :
    2 ^ i + 2 ^ j < 2 ^ n - 1 := by
  rcases lt_or_gt_of_ne hne with h | h
  · exact two_powers_lt_modulus_of_lt hn h hjn
  · rw [add_comm]
    exact two_powers_lt_modulus_of_lt hn h hin

theorem gold_exponent_lt_modulus {n k : ℕ} (hn : 3 ≤ n)
    (hk0 : 0 < k) (hkn : k < n) :
    2 ^ k + 1 < 2 ^ n - 1 := by
  simpa only [pow_zero, Nat.add_comm] using
    (two_powers_lt_modulus_of_lt hn hk0 hkn)

theorem gold_shifted_indices_ne {n k j : ℕ} (hn : 0 < n)
    (hk0 : 0 < k) (hkn : k < n) (hjn : j < n) :
    (j + k) % n ≠ j := by
  intro h
  have hmod : Nat.ModEq n (j + k) (j + 0) := by
    change (j + k) % n = (j + 0) % n
    simpa only [Nat.add_zero, Nat.mod_eq_of_lt hjn] using h
  have hkmod : Nat.ModEq n k 0 := Nat.ModEq.add_left_cancel' j hmod
  have hkzero : k = 0 := hkmod.eq_of_lt_of_lt hkn hn
  omega

theorem gold_rotation_residue {n k j : ℕ} (hn : 3 ≤ n)
    (hk0 : 0 < k) (hkn : k < n) (hjn : j < n) :
    (2 ^ j * (2 ^ k + 1)) % (2 ^ n - 1) =
      2 ^ ((j + k) % n) + 2 ^ j := by
  have hnpos : 0 < n := by omega
  have hr : (j + k) % n < n := Nat.mod_lt _ hnpos
  have hne : (j + k) % n ≠ j :=
    gold_shifted_indices_ne hnpos hk0 hkn hjn
  have hsum : 2 ^ ((j + k) % n) + 2 ^ j < 2 ^ n - 1 :=
    two_powers_lt_modulus hn hr hjn hne
  have hpow : Nat.ModEq (2 ^ n - 1) (2 ^ (j + k)) (2 ^ ((j + k) % n)) := by
    change 2 ^ (j + k) % (2 ^ n - 1) = 2 ^ ((j + k) % n) % (2 ^ n - 1)
    simpa only [Nat.mul_one] using power_index_remainder n 1 (j + k)
  calc
    (2 ^ j * (2 ^ k + 1)) % (2 ^ n - 1) =
        (2 ^ (j + k) + 2 ^ j) % (2 ^ n - 1) := by
      rw [Nat.mul_add, Nat.mul_one, pow_add]
    _ = (2 ^ ((j + k) % n) + 2 ^ j) % (2 ^ n - 1) :=
      hpow.add_right (2 ^ j)
    _ = 2 ^ ((j + k) % n) + 2 ^ j := Nat.mod_eq_of_lt hsum

theorem gold_rotation_cases {n k l j : ℕ} (hn : 3 ≤ n)
    (hk0 : 0 < k) (hkn : k < n) (hl0 : 0 < l)
    (hjn : j < n)
    (heq : (2 ^ j * (2 ^ k + 1)) % (2 ^ n - 1) = 2 ^ l + 1) :
    l = k ∨ l = n - k := by
  rw [gold_rotation_residue hn hk0 hkn hjn] at heq
  have hzero : (j + k) % n = 0 ∨ j = 0 := by
    by_cases hr0 : (j + k) % n = 0
    · exact Or.inl hr0
    · right
      by_contra hj0
      have hpmod : ∀ t : ℕ, t ≠ 0 → (2 ^ t) % 2 = 0 := by
        intro t ht
        exact Nat.mod_eq_zero_of_dvd (dvd_pow (dvd_refl 2) ht)
      have hr2 := hpmod ((j + k) % n) hr0
      have hj2 := hpmod j hj0
      have hl2 := hpmod l (by omega)
      have hpar := congrArg (fun t : ℕ => t % 2) heq
      change (2 ^ ((j + k) % n) + 2 ^ j) % 2 = (2 ^ l + 1) % 2 at hpar
      rw [Nat.add_mod (2 ^ ((j + k) % n)) (2 ^ j) 2,
        Nat.add_mod (2 ^ l) 1 2, hr2, hj2, hl2] at hpar
      omega
  rcases hzero with hr0 | hj0
  · have hp : (2 : ℕ) ^ j = 2 ^ l := by
      rw [hr0, pow_zero] at heq
      omega
    have hjl : j = l := Nat.pow_right_injective (by decide : 2 ≤ (2 : ℕ)) hp
    have hdiv : n ∣ j + k := Nat.dvd_of_mod_eq_zero hr0
    have hge : n ≤ j + k := Nat.le_of_dvd (by omega : 0 < j + k) hdiv
    have hmod : Nat.ModEq n (j + k) n := by
      change (j + k) % n = n % n
      simpa only [Nat.mod_self] using hr0
    have hle : j + k ≤ n := hmod.le_of_lt_add (by omega)
    right
    omega
  · subst j
    simp only [Nat.zero_add, Nat.mod_eq_of_lt hkn, pow_zero] at heq
    have hp : (2 : ℕ) ^ k = 2 ^ l := Nat.add_right_cancel heq
    left
    exact (Nat.pow_right_injective (by decide : 2 ≤ (2 : ℕ)) hp).symm

theorem gold_orbit_eq_iff {n k l : ℕ} (hn : 3 ≤ n)
    (hk0 : 0 < k) (hkn : k < n) (hl0 : 0 < l) (hln : l < n) :
    orbit n (2 ^ k + 1) = orbit n (2 ^ l + 1) ↔
      l = k ∨ l = n - k := by
  constructor
  · intro h
    have hbound : 2 ^ l + 1 < 2 ^ n - 1 :=
      gold_exponent_lt_modulus hn hl0 hln
    have hmem : 2 ^ l + 1 ∈ orbit n (2 ^ l + 1) := by
      apply Finset.mem_image.mpr
      refine ⟨0, Finset.mem_range.mpr (by omega), ?_⟩
      simp only [pow_zero, Nat.one_mul, Nat.mod_eq_of_lt hbound]
    rw [← h] at hmem
    obtain ⟨j, hj, hval⟩ := Finset.mem_image.mp hmem
    exact gold_rotation_cases hn hk0 hkn hl0 (Finset.mem_range.mp hj) hval
  · rintro (hl | hl)
    · subst l
      rfl
    · have hmem : 2 ^ l + 1 ∈ orbit n (2 ^ k + 1) := by
        apply Finset.mem_image.mpr
        refine ⟨l, Finset.mem_range.mpr hln, ?_⟩
        have hsum : l + k = n := by omega
        rw [gold_rotation_residue hn hk0 hkn hln, hsum, Nat.mod_self, pow_zero, Nat.add_comm]
      exact (orbit_eq_of_mem (by omega : 0 < n) hmem).symm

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

open OMA.S_oeis_a401119
open scoped BigOperators

def binaryWeight (d : ℕ) : ℕ := d.bitIndices.length

theorem binary_weight_double (d : ℕ) : binaryWeight (2 * d) = binaryWeight d := by
  simp only [binaryWeight, Nat.bitIndices_two_mul, List.length_map]

theorem binary_weight_odd (d : ℕ) : binaryWeight (2 * d + 1) = binaryWeight d + 1 := by
  simp only [binaryWeight, Nat.bitIndices_two_mul_add_one, List.length_cons, List.length_map]

theorem binary_weight_shift (k d : ℕ) : binaryWeight (2 ^ k * d) = binaryWeight d := by
  simp only [binaryWeight, Nat.bitIndices_two_pow_mul, List.length_map]

theorem binary_weight_high_bit {k x : ℕ} (hx : x < 2 ^ k) :
    binaryWeight (2 ^ k + x) = binaryWeight x + 1 := by
  have hnot : k ∉ x.bitIndices.toFinset := by
    intro h
    exact (Nat.not_le_of_lt hx) (Nat.two_pow_le_of_mem_bitIndices (List.mem_toFinset.mp h))
  have hsum : (∑ i ∈ insert k x.bitIndices.toFinset, 2 ^ i) = 2 ^ k + x := by
    rw [Finset.sum_insert hnot, Finset.sum_toFinset_bitIndices_two_pow]
  have hbits : (2 ^ k + x).bitIndices.toFinset = insert k x.bitIndices.toFinset := by
    rw [← hsum, Finset.toFinset_bitIndices_sum_two_pow]
  have hc := congrArg Finset.card hbits
  rw [Finset.card_insert_of_notMem hnot,
    List.toFinset_card_of_nodup Nat.bitIndices_nodup,
    List.toFinset_card_of_nodup Nat.bitIndices_nodup] at hc
  exact hc

theorem binary_weight_double_mod {n d : ℕ} (hn : 2 ≤ n) (hd : d < 2 ^ n - 1) :
    binaryWeight ((2 * d) % (2 ^ n - 1)) = binaryWeight d := by
  have hq : 2 ^ n = 2 * 2 ^ (n - 1) := by
    calc
      2 ^ n = 2 ^ ((n - 1) + 1) := by rw [Nat.sub_add_cancel (by omega : 1 ≤ n)]
      _ = 2 * 2 ^ (n - 1) := by rw [pow_succ, Nat.mul_comm]
  by_cases hlo : d < 2 ^ (n - 1)
  · rw [Nat.mod_eq_of_lt (by omega : 2 * d < 2 ^ n - 1), binary_weight_double]
  · let x := d - 2 ^ (n - 1)
    have hdx : 2 ^ (n - 1) + x = d := by dsimp [x]; omega
    have hx : x < 2 ^ (n - 1) := by omega
    have hmul : 2 * d = (2 ^ n - 1) + (2 * x + 1) := by omega
    have hrem : 2 * x + 1 < 2 ^ n - 1 := by omega
    rw [hmul, Nat.add_mod_left, Nat.mod_eq_of_lt hrem, binary_weight_odd,
      ← hdx, binary_weight_high_bit hx]

theorem binary_weight_power_shift_mod {n d : ℕ} (hn : 2 ≤ n) (hd : d < 2 ^ n - 1) (t : ℕ) :
    binaryWeight ((2 ^ t * d) % (2 ^ n - 1)) = binaryWeight d := by
  induction t with
  | zero => simp only [pow_zero, one_mul, Nat.mod_eq_of_lt hd]
  | succ t ih =>
    have hm : 0 < 2 ^ n - 1 := by omega
    have hshift : (2 * ((2 ^ t * d) % (2 ^ n - 1))) % (2 ^ n - 1) =
        (2 ^ (t + 1) * d) % (2 ^ n - 1) := by
      simpa only [pow_one, Nat.add_comm 1 t] using shift_comp n d 1 t
    rw [← hshift, binary_weight_double_mod hn (Nat.mod_lt _ hm), ih]

theorem binary_weight_of_orbit_mem {n d e : ℕ} (hn : 2 ≤ n) (hd : d < 2 ^ n - 1)
    (he : e ∈ orbit n d) : binaryWeight e = binaryWeight d := by
  rcases Finset.mem_image.mp he with ⟨t, _ht, rfl⟩
  exact binary_weight_power_shift_mod hn hd t

theorem binary_weight_mersenne (k : ℕ) : binaryWeight (2 ^ k - 1) = k := by
  induction k with
  | zero => simp [binaryWeight]
  | succ k ih =>
    have hp : 0 < 2 ^ k := pow_pos (by decide : 0 < 2) k
    have h : 2 ^ (k + 1) - 1 = 2 * (2 ^ k - 1) + 1 := by rw [pow_succ]; omega
    rw [h, binary_weight_odd, ih]

theorem binary_weight_shift_add_one {k : ℕ} (hk : 0 < k) (d : ℕ) :
    binaryWeight (2 ^ k * d + 1) = binaryWeight d + 1 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  have h : 2 ^ (j + 1) * d + 1 = 2 * (2 ^ j * d) + 1 := by rw [pow_succ]; ring
  rw [h, binary_weight_odd, binary_weight_shift]

theorem binary_weight_kasami {k : ℕ} (hk : 0 < k) :
    binaryWeight (2 ^ (2 * k) - 2 ^ k + 1) = k + 1 := by
  have h : 2 ^ k * (2 ^ k - 1) = 2 ^ (2 * k) - 2 ^ k := by
    rw [Nat.mul_sub_left_distrib, Nat.mul_one, show 2 * k = k + k by omega, pow_add]
  rw [← h, binary_weight_shift_add_one hk, binary_weight_mersenne]

theorem binary_weight_gold {k : ℕ} (hk : 0 < k) :
    binaryWeight (2 ^ k + 1) = 2 := by
  have h := binary_weight_shift_add_one hk 1
  simpa only [Nat.mul_one, binaryWeight, Nat.bitIndices_one, List.length_singleton] using h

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

end

section

open OMA.S_oeis_a401119

theorem gold_product_reduction (n k l : ℕ) :
    Nat.ModEq (2 ^ n - 1) ((2 ^ k + 1) * (2 ^ l + 1))
      (1 + 2 ^ k + 2 ^ l + 2 ^ ((k + l) % n)) := by
  have hpow : Nat.ModEq (2 ^ n - 1) (2 ^ (k + l)) (2 ^ ((k + l) % n)) := by
    simpa only [Nat.ModEq, mul_one] using power_index_remainder n 1 (k + l)
  rw [show (2 ^ k + 1) * (2 ^ l + 1) = 1 + 2 ^ k + 2 ^ l + 2 ^ (k + l) by
    rw [pow_add]
    ring]
  exact hpow.add_left (1 + 2 ^ k + 2 ^ l)

theorem gold_product_reduction_lt {n k l : ℕ} (hn : 4 ≤ n) (hne : 2 ∣ n)
    (hk : k < n) (hke : 2 ∣ k) (hl : l < n) (hle : 2 ∣ l) :
    1 + 2 ^ k + 2 ^ l + 2 ^ ((k + l) % n) < 2 ^ n - 1 := by
  have hn0 : 0 < n := by omega
  have hrem : 2 ∣ (k + l) % n := (Nat.dvd_mod_iff hne).mpr (dvd_add hke hle)
  have hmax (j : ℕ) (hj : j < n) (he : 2 ∣ j) : 2 ^ j ≤ 2 ^ (n - 2) := by
    apply Nat.pow_le_pow_right (by decide : 0 < 2)
    omega
  have hpk := hmax k hk hke
  have hpl := hmax l hl hle
  have hpr := hmax ((k + l) % n) (Nat.mod_lt _ hn0) hrem
  have hq : 2 ^ n = 2 ^ (n - 2) * 4 := by
    calc
      2 ^ n = 2 ^ ((n - 2) + 2) := by rw [Nat.sub_add_cancel (by omega : 2 ≤ n)]
      _ = 2 ^ (n - 2) * 4 := by norm_num [pow_add]
  have hp : 4 ≤ 2 ^ (n - 2) :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ n - 2)
  omega

theorem gold_product_not_power {n k l : ℕ} (hn : 4 ≤ n) (hne : 2 ∣ n)
    (hk0 : 0 < k) (hk : k < n) (hke : 2 ∣ k)
    (hl0 : 0 < l) (hl : l < n) (hle : 2 ∣ l) (t : ℕ) :
    ¬ Nat.ModEq (2 ^ n - 1) ((2 ^ k + 1) * (2 ^ l + 1)) (2 ^ t) := by
  intro h
  have hn0 : 0 < n := by omega
  have hpow : Nat.ModEq (2 ^ n - 1) (2 ^ t) (2 ^ (t % n)) := by
    simpa only [Nat.ModEq, mul_one] using power_index_remainder n 1 t
  have heq := ((gold_product_reduction n k l).symm.trans (h.trans hpow)).eq_of_lt_of_lt
    (gold_product_reduction_lt hn hne hk hke hl hle)
    (power_lt_modulus (by omega : 2 ≤ n) (Nat.mod_lt t hn0))
  have hbig : 2 < 2 ^ (t % n) := by
    rw [← heq]
    have hp : 0 < 2 ^ k := pow_pos (by decide : 0 < 2) k
    have hq : 0 < 2 ^ l := pow_pos (by decide : 0 < 2) l
    have hr : 0 < 2 ^ ((k + l) % n) := pow_pos (by decide : 0 < 2) _
    omega
  have ht2 : 2 ≤ t % n := by
    by_contra! hsmall
    have hle2 : 2 ^ (t % n) ≤ 2 := Nat.pow_le_pow_right
      (by decide : 0 < 2) (by omega : t % n ≤ 1)
    omega
  have hdiv : 4 ∣ 1 + 2 ^ k + 2 ^ l + 2 ^ ((k + l) % n) := by
    rw [heq]
    exact pow_dvd_pow (2 : ℕ) ht2
  have hk4 : 4 ∣ 2 ^ k := pow_dvd_pow (2 : ℕ) (by omega : 2 ≤ k)
  have hl4 : 4 ∣ 2 ^ l := pow_dvd_pow (2 : ℕ) (by omega : 2 ≤ l)
  by_cases hr0 : (k + l) % n = 0
  · rw [hr0, pow_zero] at hdiv
    omega
  · have hre : 2 ∣ (k + l) % n := (Nat.dvd_mod_iff hne).mpr (dvd_add hke hle)
    have hr4 : 4 ∣ 2 ^ ((k + l) % n) :=
      pow_dvd_pow (2 : ℕ) (by omega : 2 ≤ (k + l) % n)
    omega

theorem gold_not_mem_inverse_gold_orbit {n k l e : ℕ} (hn : 4 ≤ n) (hne : 2 ∣ n)
    (hk0 : 0 < k) (hk : k < n) (hke : 2 ∣ k)
    (hl0 : 0 < l) (hl : l < n) (hle : 2 ∣ l)
    (hinv : Nat.ModEq (2 ^ n - 1) ((2 ^ k + 1) * e) 1) :
    2 ^ l + 1 ∉ orbit n e := by
  intro hf
  rcases Finset.mem_image.mp hf with ⟨t, _ht, he⟩
  have hshift : Nat.ModEq (2 ^ n - 1) (2 ^ t * e) (2 ^ l + 1) := by
    change (2 ^ t * e) % (2 ^ n - 1) = (2 ^ l + 1) % (2 ^ n - 1)
    rw [← he, Nat.mod_mod]
  have hprod := hshift.symm.mul_left (2 ^ k + 1)
  rw [show (2 ^ k + 1) * (2 ^ t * e) = 2 ^ t * ((2 ^ k + 1) * e) by ring] at hprod
  apply gold_product_not_power hn hne hk0 hk hke hl0 hl hle t
  exact hprod.trans (by simpa only [mul_one] using hinv.mul_left (2 ^ t))

end

end MathFleet.W23.A401119
