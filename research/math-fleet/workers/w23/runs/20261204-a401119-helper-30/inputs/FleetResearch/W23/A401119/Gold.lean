import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.FiberScaling
import FleetResearch.W23.A401119.Orbit
import FleetResearch.W23.A401119.Inverse
import Mathlib

/-! Source-preserving bounded research integration for oeis-a401119 (@max-otc). Counting the five explicit orbit families. -/

namespace MathFleet.W23.A401119

section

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

end

section

open OMA.S_oeis_a401119

theorem gold_power_preimage {n k : ℕ} (hn : 2 ≤ n) (hg : Nat.gcd n k = 2)
    (ho : Odd (n/2)) :
    ∃ root : GaloisField 2 n → GaloisField 2 n, ∀ x, (root x)^(2^k+1) = x := by
  let d := 2^k+1
  let e := mersenneInverse n d
  have hc : Nat.gcd d (2^n-1) = 1 := gold_exponent_gcd hg ho
  have hpos : 0 < e := mersenne_inverse_pos hn hc
  have hmod := mersenne_inverse_spec hc
  change (d*e)%(2^n-1) = 1%(2^n-1) at hmod
  rw [Nat.mod_eq_of_lt (mersenne_one_lt hn)] at hmod
  refine ⟨fun x => x^e, ?_⟩
  intro x
  exact power_comp_mod_inverse n e d (by omega) (Nat.ne_of_gt hpos)
    (Nat.succ_ne_zero (2^k)) (by rw [Nat.mul_comm e d]; exact hmod) x

theorem kasami_graph_image {K : Type*} [Field K] (k : ℕ) (u : K) :
    (u^(2^k+1))^kasamiExponent k = u^((2^k)^3+1) := by
  rw [← pow_mul, kasami_cube_factor]

theorem kasami_normalized_fiber_of_pair_sums {n k : ℕ} (hn : 2 ≤ n)
    (hg : Nat.gcd n k = 2) (ho : Odd (n/2))
    (hrigid : ∀ u v w z : GaloisField 2 n,
      u^(2^k+1) + v^(2^k+1) = w^(2^k+1) + z^(2^k+1) →
      u^((2^k)^3+1) + v^((2^k)^3+1) = w^((2^k)^3+1) + z^((2^k)^3+1) →
      u+v=w+z) (b : GaloisField 2 n) :
    (differenceFiber (kasamiExponent k) 1 b).ncard ≤ 4 := by
  classical
  obtain ⟨root, hroot⟩ := gold_power_preimage hn hg ho
  have hinj : Function.Injective root := by
    intro x y hxy
    calc
      x = (root x)^(2^k+1) := (hroot x).symm
      _ = (root y)^(2^k+1) := congrArg (fun u : GaloisField 2 n => u^(2^k+1)) hxy
      _ = y := hroot y
  have hdom (x : GaloisField 2 n) :
      (root x)^(2^k+1)+(root (x+1))^(2^k+1)=1 := by
    rw [hroot, hroot, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
  have himg (x : GaloisField 2 n) (hx : x ∈ differenceFiber (kasamiExponent k) 1 b) :
      (root x)^((2^k)^3+1)+(root (x+1))^((2^k)^3+1)=b := by
    rw [← kasami_graph_image, ← kasami_graph_image, hroot, hroot, add_comm]
    exact hx
  by_cases hA : ∃ z : GaloisField 2 n, z ∈ differenceFiber (kasamiExponent k) 1 b
  · obtain ⟨z, hz⟩ := hA
    let r := root z + root (z+1)
    have hr : r ≠ 0 := by
      intro hz0
      have he : root z = root (z+1) := CharTwo.add_eq_zero.mp hz0
      have hh := (hdom z)
      rw [← he, CharTwo.add_self_eq_zero] at hh
      exact zero_ne_one hh
    have hle : (differenceFiber (kasamiExponent k) 1 b).ncard ≤
        (differenceFiber (2^k+1) r (1 : GaloisField 2 n)).ncard := by
      apply Set.ncard_le_ncard_of_injOn root
      · intro x hx
        have hpair : root x + root (x+1) = r :=
          hrigid _ _ _ _ ((hdom x).trans (hdom z).symm) ((himg x hx).trans (himg z hz).symm)
        have hv : root x + r = root (x+1) := by
          rw [← hpair, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
        change (root x + r)^(2^k+1) + (root x)^(2^k+1) = 1
        rw [hv, add_comm]
        exact hdom x
      · exact hinj.injOn
    exact hle.trans ((ncard_differenceFiber_le_diffUnif n (2^k+1) r 1 hr).trans
      (diffUnif_gold_of_gcd_two hn hg).le)
  · have he : differenceFiber (kasamiExponent k) 1 b = ∅ := by
      ext u
      change u ∈ differenceFiber (kasamiExponent k) 1 b ↔ False
      exact ⟨fun hu => hA ⟨u,hu⟩, False.elim⟩
    rw [he, Set.ncard_empty]
    exact Nat.zero_le _

theorem diffUnif_kasami_of_pair_sums {n k : ℕ} (hn : 2 ≤ n) (hg : Nat.gcd n k = 2)
    (ho : Odd (n/2))
    (hrigid : ∀ u v w z : GaloisField 2 n,
      u^(2^k+1) + v^(2^k+1) = w^(2^k+1) + z^(2^k+1) →
      u^((2^k)^3+1) + v^((2^k)^3+1) = w^((2^k)^3+1) + z^((2^k)^3+1) →
      u+v=w+z) : diffUnif n (kasamiExponent k) = 4 := by
  apply le_antisymm _ (four_le_diffUnif_kasami hn hg)
  rw [diffUnif_eq_normalized]
  apply csSup_le
  · exact ⟨(differenceFiber (kasamiExponent k) (1 : GaloisField 2 n) 0).ncard, 0, rfl⟩
  · rintro m ⟨b, rfl⟩
    exact kasami_normalized_fiber_of_pair_sums hn hg ho hrigid b

end

section

open OMA.S_oeis_a401119
open Classical

theorem diffUnif_kasami_of_gcd_two {n k : ℕ} (hn : 2 ≤ n) (hg : Nat.gcd n k = 2)
    (ho : Odd (n/2)) : diffUnif n (kasamiExponent k) = 4 :=
  diffUnif_kasami_of_pair_sums hn hg ho (kasami_pair_sum_rigidity hn hg ho)

theorem diffUnif_inverse_kasami_of_gcd_two {n k : ℕ} (hn : 2 ≤ n) (hg : Nat.gcd n k = 2)
    (ho : Odd (n/2)) : diffUnif n (mersenneInverse n (kasamiExponent k)) = 4 := by
  let d := kasamiExponent k
  let e := mersenneInverse n d
  have hc : Nat.gcd d (2^n-1) = 1 := kasami_exponent_gcd hn hg ho
  have hp : 0 < e := mersenne_inverse_pos hn hc
  have hm := mersenne_inverse_spec hc
  change (d*e)%(2^n-1) = 1%(2^n-1) at hm
  rw [Nat.mod_eq_of_lt (mersenne_one_lt hn)] at hm
  exact (diffUnif_eq_of_mod_inverse n d e (by omega) (Nat.ne_of_gt (kasami_exponent_positive k))
    (Nat.ne_of_gt hp) hm).symm.trans (diffUnif_kasami_of_gcd_two hn hg ho)

theorem kasami_family_subset_admissible {n : ℕ} (hn : 2 ≤ n) (ho : Odd (n/2)) :
    kasamiOrbitFamily n ⊆ ((Finset.Icc 1 (2^n-2)).filter
      (fun d => Nat.gcd d (2^n-1)=1 ∧ diffUnif n d=4)).image (orbit n) := by
  intro u hu
  rcases Finset.mem_image.mp hu with ⟨k,hk,rfl⟩
  have hg := (mem_goldIndices.mp hk).2
  obtain ⟨hdr,hcop⟩ := kasami_reduced_exponent_domain hn hg ho
  have hpos := (Finset.mem_Icc.mp hdr).1
  have h := diffUnif_mod n (kasamiExponent k) (by omega) (Nat.ne_of_gt (kasami_exponent_positive k))
    (Nat.ne_of_gt hpos)
  exact Finset.mem_image.mpr ⟨kasamiExponent k % (2^n-1),
    Finset.mem_filter.mpr ⟨hdr,hcop,h.symm.trans (diffUnif_kasami_of_gcd_two hn hg ho)⟩,
    orbit_mod_base n (kasamiExponent k)⟩

theorem inverse_kasami_orbit_mem {n k : ℕ} (hn : 2 ≤ n) (hg : Nat.gcd n k = 2) (ho : Odd (n/2)) :
    orbit n (mersenneInverse n (kasamiExponent k)) ∈ ((Finset.Icc 1 (2^n-2)).filter
      (fun d => Nat.gcd d (2^n-1)=1 ∧ diffUnif n d=4)).image (orbit n) := by
  let d := kasamiExponent k
  let e := mersenneInverse n d
  have hc : Nat.gcd d (2^n-1) = 1 := kasami_exponent_gcd hn hg ho
  have hpos : 0 < e := mersenne_inverse_pos hn hc
  have hlt : e < 2^n-1 := mersenne_inverse_lt hn d
  have hq : 4 ≤ 2^n := Nat.pow_le_pow_right (by decide : 0 < 2) hn
  exact Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
    mersenne_inverse_coprime hc, diffUnif_inverse_kasami_of_gcd_two hn hg ho⟩,rfl⟩

end

section

open OMA.S_oeis_a401119
open Classical

noncomputable def inverseGoldOrbitFamily (n : ℕ) : Finset (Finset ℕ) :=
  (goldOrbitFamily n).image (fun u => u.image (mersenneInverse n))

theorem gold_index_unit_bounds {n k : ℕ} (hn : 6 ≤ n) (hodd : Odd (n / 2))
    (hk : k ∈ goldIndices n) :
    0 < 2 ^ k + 1 ∧ 2 ^ k + 1 < 2 ^ n - 1 ∧ Nat.gcd (2 ^ k + 1) (2 ^ n - 1) = 1 := by
  obtain ⟨hkn, hg⟩ := mem_goldIndices.mp hk
  have him := Finset.mem_Icc.mp (gold_exponent_mem_Icc (by omega : 3 ≤ n) hkn)
  have hq : 4 ≤ 2 ^ n :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ n)
  exact ⟨by omega, by omega, gold_exponent_gcd hg hodd⟩

theorem mem_inverseGoldOrbitFamily {n : ℕ} {u : Finset ℕ} (hn : 6 ≤ n) (hodd : Odd (n / 2)) :
    u ∈ inverseGoldOrbitFamily n ↔
      ∃ k ∈ goldIndices n, orbit n (mersenneInverse n (2 ^ k + 1)) = u := by
  constructor
  · intro h
    rcases Finset.mem_image.mp h with ⟨v, hv, rfl⟩
    rcases Finset.mem_image.mp hv with ⟨k, hk, rfl⟩
    obtain ⟨_, hlt, hcop⟩ := gold_index_unit_bounds hn hodd hk
    exact ⟨k, hk, (mersenne_inverse_image_orbit (by omega) hlt hcop).symm⟩
  · rintro ⟨k, hk, rfl⟩
    obtain ⟨_, hlt, hcop⟩ := gold_index_unit_bounds hn hodd hk
    exact Finset.mem_image.mpr ⟨orbit n (2 ^ k + 1),
      Finset.mem_image.mpr ⟨k, hk, rfl⟩, mersenne_inverse_image_orbit (by omega) hlt hcop⟩

theorem inverse_gold_family_card {n : ℕ} (hn : 6 ≤ n) (heven : Even n) (hodd : Odd (n / 2)) :
    (inverseGoldOrbitFamily n).card = Nat.totient (n / 2) / 2 := by
  calc
    (inverseGoldOrbitFamily n).card = (goldOrbitFamily n).card := by
      apply Finset.card_image_of_injOn
      intro u hu v hv heq
      rcases Finset.mem_image.mp hu with ⟨k, hk, rfl⟩
      rcases Finset.mem_image.mp hv with ⟨l, hl, rfl⟩
      obtain ⟨_, hklt, hkcop⟩ := gold_index_unit_bounds hn hodd hk
      obtain ⟨_, hllt, hlcop⟩ := gold_index_unit_bounds hn hodd hl
      change (orbit n (2 ^ k + 1)).image (mersenneInverse n) =
        (orbit n (2 ^ l + 1)).image (mersenneInverse n) at heq
      rw [mersenne_inverse_image_orbit (by omega) hklt hkcop,
        mersenne_inverse_image_orbit (by omega) hllt hlcop] at heq
      exact (mersenne_inverse_orbit_eq_iff (by omega) hklt hkcop hllt hlcop).mp heq
    _ = Nat.totient (n / 2) / 2 := gold_orbit_family_card hn heven

theorem gold_inverse_gold_disjoint {n : ℕ} (hn : 6 ≤ n) (heven : Even n) (hodd : Odd (n / 2)) :
    Disjoint (goldOrbitFamily n) (inverseGoldOrbitFamily n) := by
  apply Finset.disjoint_left.mpr
  intro u hgold hinv
  rcases Finset.mem_image.mp hgold with ⟨l, hl, rfl⟩
  rcases (mem_inverseGoldOrbitFamily hn hodd).mp hinv with ⟨k, hk, he⟩
  obtain ⟨_, hllt, _⟩ := gold_index_unit_bounds hn hodd hl
  obtain ⟨_, _, hkcop⟩ := gold_index_unit_bounds hn hodd hk
  have hself : 2 ^ l + 1 ∈ orbit n (2 ^ l + 1) := by
    apply Finset.mem_image.mpr
    refine ⟨0, Finset.mem_range.mpr (by omega), ?_⟩
    simp only [pow_zero, one_mul, Nat.mod_eq_of_lt hllt]
  rw [← he] at hself
  obtain ⟨hkn, hkg⟩ := mem_goldIndices.mp hk
  obtain ⟨hln, hlg⟩ := mem_goldIndices.mp hl
  have hke : 2 ∣ k := hkg ▸ Nat.gcd_dvd_right n k
  have hle : 2 ∣ l := hlg ▸ Nat.gcd_dvd_right n l
  exact gold_not_mem_inverse_gold_orbit (by omega) (even_iff_two_dvd.mp heven)
    (gold_index_pos (by omega) hk) hkn hke (gold_index_pos (by omega) hl) hln hle
    (mersenne_inverse_spec hkcop) hself

theorem inverse_orbit_not_mem_inverse_gold_family {n : ℕ} (hn : 6 ≤ n) (hodd : Odd (n / 2)) :
    orbit n (2 ^ n - 2) ∉ inverseGoldOrbitFamily n := by
  intro h
  rcases (mem_inverseGoldOrbitFamily hn hodd).mp h with ⟨k, hk, he⟩
  obtain ⟨_, hlt, hcop⟩ := gold_index_unit_bounds hn hodd hk
  have htwo : 2 ≤ n := by omega
  have hq : 4 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 0 < 2) htwo
  have hh := he.trans (congrArg (orbit n) (mersenne_inverse_of_inverse_exponent htwo).symm)
  have heq := (mersenne_inverse_orbit_eq_iff htwo hlt hcop (by omega)
    (inverse_exponent_gcd htwo)).mp hh
  exact gold_orbit_ne_inverse hn (gold_index_pos (by omega) hk) (mem_goldIndices.mp hk).1 heq

theorem inverse_gold_family_subset_admissible {n : ℕ} (hn : 6 ≤ n) (hodd : Odd (n / 2)) :
    inverseGoldOrbitFamily n ⊆ ((Finset.Icc 1 (2 ^ n - 2)).filter
      (fun d => Nat.gcd d (2 ^ n - 1) = 1 ∧ diffUnif n d = 4)).image (orbit n) := by
  intro u hu
  rcases (mem_inverseGoldOrbitFamily hn hodd).mp hu with ⟨k, hk, rfl⟩
  have htwo : 2 ≤ n := by omega
  obtain ⟨hkpos, _, hkcop⟩ := gold_index_unit_bounds hn hodd hk
  have hpos := mersenne_inverse_pos htwo hkcop
  have hlt := mersenne_inverse_lt htwo (2 ^ k + 1)
  have hq : 4 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 0 < 2) htwo
  have hprod := mersenne_inverse_spec hkcop
  change ((2 ^ k + 1) * mersenneInverse n (2 ^ k + 1)) % (2 ^ n - 1) = 1 % (2 ^ n - 1) at hprod
  rw [Nat.mod_eq_of_lt (mersenne_one_lt htwo)] at hprod
  have hdu := diffUnif_eq_of_mod_inverse n (2 ^ k + 1) (mersenneInverse n (2 ^ k + 1))
    (by omega) (by omega) (by omega) hprod
  have hfour := diffUnif_gold_of_gcd_two htwo (mem_goldIndices.mp hk).2
  exact Finset.mem_image.mpr ⟨mersenneInverse n (2 ^ k + 1),
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
      mersenne_inverse_coprime hkcop, hdu.symm.trans hfour⟩, rfl⟩

theorem gold_and_inverse_gold_lower_bound {n : ℕ} (hn : 6 ≤ n) (heven : Even n)
    (hodd : Odd (n / 2)) : Nat.totient (n / 2) + 1 ≤ a n := by
  let s := ((Finset.Icc 1 (2 ^ n - 2)).filter
    (fun d => Nat.gcd d (2 ^ n - 1) = 1 ∧ diffUnif n d = 4)).image (orbit n)
  have htwo : 2 ≤ n := by omega
  have hinv : orbit n (2 ^ n - 2) ∈ s := by
    apply Finset.mem_image.mpr
    refine ⟨2 ^ n - 2, Finset.mem_filter.mpr ⟨?_, inverse_exponent_gcd htwo,
      diffUnif_inverse htwo heven⟩, rfl⟩
    have hq : 4 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 0 < 2) htwo
    exact Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
  have hsub : insert (orbit n (2 ^ n - 2)) (goldOrbitFamily n ∪ inverseGoldOrbitFamily n) ⊆ s := by
    apply Finset.insert_subset_iff.mpr
    refine ⟨hinv, ?_⟩
    intro u hu
    rcases Finset.mem_union.mp hu with hg | hi
    · exact gold_family_subset_admissible (by omega) hodd hg
    · exact inverse_gold_family_subset_admissible hn hodd hi
  have hnot : orbit n (2 ^ n - 2) ∉ goldOrbitFamily n ∪ inverseGoldOrbitFamily n := by
    intro h
    rcases Finset.mem_union.mp h with hg | hi
    · exact inverse_orbit_not_mem_gold_family hn hg
    · exact inverse_orbit_not_mem_inverse_gold_family hn hodd hi
  have hc := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hnot, Finset.card_union_of_disjoint
    (gold_inverse_gold_disjoint hn heven hodd), gold_orbit_family_card hn heven,
    inverse_gold_family_card hn heven hodd] at hc
  change Nat.totient (n / 2) + 1 ≤ s.card
  obtain ⟨w, hw⟩ := Nat.totient_even (by omega : 2 < n / 2)
  omega

theorem gold_and_inverse_gold_lower_bound_of_mod_four {n : ℕ} (hn : 6 ≤ n) (hmod : n % 4 = 2) :
    Nat.totient (n / 2) + 1 ≤ a n := by
  apply gold_and_inverse_gold_lower_bound hn
  · exact Nat.even_iff.mpr (by omega)
  · rw [Nat.odd_iff]
    omega

end

section

open OMA.S_oeis_a401119

theorem kasami_gold_product_not_power {n k l : ℕ} (hn : 10 ≤ n)
    (hk : k ∈ goldIndices n) (hl : l ∈ goldIndices n) (t : ℕ) :
    ¬ Nat.ModEq (2 ^ n - 1) (kasamiExponent k * (2 ^ l + 1)) (2 ^ t) := by
  obtain ⟨hkn, hkg⟩ := mem_goldIndices.mp hk
  obtain ⟨hln, hlg⟩ := mem_goldIndices.mp hl
  have hn2 : 2 ∣ n := hkg ▸ Nat.gcd_dvd_left n k
  have hk2 : 2 ∣ k := hkg ▸ Nat.gcd_dvd_right n k
  have hl2 : 2 ∣ l := hlg ▸ Nat.gcd_dvd_right n l
  have hnr : 2 * (n / 2) = n := Nat.mul_div_cancel' hn2
  have hkr : 2 * (k / 2) = k := Nat.mul_div_cancel' hk2
  have hlr : 2 * (l / 2) = l := Nat.mul_div_cancel' hl2
  have hkp := gold_index_pos (by omega : 3 ≤ n) hk
  have hlp := gold_index_pos (by omega : 3 ≤ n) hl
  have hc : Nat.Coprime (k / 2) (n / 2) := by
    have hg := Nat.coprime_div_gcd_div_gcd (m := n) (n := k) (by rw [hkg]; decide)
    simpa only [hkg] using hg.symm
  have hf (i : ℕ) : (2 : ℕ) ^ (2 * i) = 4 ^ i := by norm_num [pow_mul]
  have hpn : (2 : ℕ) ^ n = 4 ^ (n / 2) :=
    (congrArg (fun i : ℕ => 2 ^ i) hnr.symm).trans (hf _)
  have hpk : (2 : ℕ) ^ k = 4 ^ (k / 2) :=
    (congrArg (fun i : ℕ => 2 ^ i) hkr.symm).trans (hf _)
  have hpl : (2 : ℕ) ^ l = 4 ^ (l / 2) :=
    (congrArg (fun i : ℕ => 2 ^ i) hlr.symm).trans (hf _)
  have hp2 : (2 : ℕ) ^ (2 * k) = 4 ^ (2 * (k / 2)) :=
    (hf k).trans (congrArg (fun i : ℕ => 4 ^ i) hkr.symm)
  unfold kasamiExponent
  rw [hpn, hpl, hpk, hp2]
  exact kasami_gold_product_not_four_power (by omega) (by omega) (by omega) hc
    (by omega) (by omega) t

theorem product_modEq_power_of_orbit_eq_inverse {n d e : ℕ} (hn : 0 < n)
    (he : Nat.gcd e (2 ^ n - 1) = 1) (h : orbit n d = orbit n (mersenneInverse n e)) :
    ∃ t : ℕ, Nat.ModEq (2 ^ n - 1) (d * e) (2 ^ t) := by
  have hself : d % (2 ^ n - 1) ∈ orbit n d := by
    apply Finset.mem_image.mpr
    refine ⟨0, Finset.mem_range.mpr hn, ?_⟩
    simp only [pow_zero, one_mul]
  rw [h] at hself
  rcases Finset.mem_image.mp hself with ⟨t, _ht, hshift⟩
  have hmod : Nat.ModEq (2 ^ n - 1) (2 ^ t * mersenneInverse n e) d := hshift
  have hm := hmod.symm.mul_right e
  rw [show 2 ^ t * mersenneInverse n e * e = 2 ^ t * (e * mersenneInverse n e) by ring] at hm
  exact ⟨t, hm.trans (by simpa only [mul_one] using (mersenne_inverse_spec he).mul_left (2 ^ t))⟩

theorem kasami_gold_inverse_pair_ne {n k l : ℕ} (hn : 10 ≤ n)
    (hk : k ∈ goldIndices n) (hl : l ∈ goldIndices n) (hodd : Odd (n / 2)) :
    orbit n (kasamiExponent k) ≠ orbit n (mersenneInverse n (2 ^ l + 1)) := by
  intro h
  have hlcop := gold_exponent_gcd (mem_goldIndices.mp hl).2 hodd
  rcases product_modEq_power_of_orbit_eq_inverse (by omega) hlcop h with ⟨t, ht⟩
  exact kasami_gold_product_not_power hn hk hl t ht

theorem gold_kasami_inverse_pair_ne {n k l : ℕ} (hn : 10 ≤ n)
    (hk : k ∈ goldIndices n) (hl : l ∈ goldIndices n) (hodd : Odd (n / 2)) :
    orbit n (2 ^ l + 1) ≠ orbit n (mersenneInverse n (kasamiExponent k)) := by
  intro h
  have hkcop := kasami_exponent_gcd (by omega) (mem_goldIndices.mp hk).2 hodd
  rcases product_modEq_power_of_orbit_eq_inverse (by omega) hkcop h with ⟨t, ht⟩
  exact kasami_gold_product_not_power hn hk hl t (by simpa only [Nat.mul_comm (2 ^ l + 1)] using ht)

theorem kasami_inverse_gold_orbit_disjoint {n : ℕ} (hn : 10 ≤ n) (hodd : Odd (n / 2)) :
    Disjoint (kasamiOrbitFamily n) (inverseGoldOrbitFamily n) := by
  apply Finset.disjoint_left.mpr
  intro u hkas hgold
  rcases Finset.mem_image.mp hkas with ⟨k, hk, rfl⟩
  rcases (mem_inverseGoldOrbitFamily (by omega) hodd).mp hgold with ⟨l, hl, he⟩
  exact kasami_gold_inverse_pair_ne hn hk hl hodd he.symm

end

section

open OMA.S_oeis_a401119

theorem kasami_exponent_base_four (a : ℕ) :
    kasamiExponent (2 * a) = 4 ^ (2 * a) - 4 ^ a + 1 := by
  unfold kasamiExponent
  rw [pow_mul (2 : ℕ) 2 (2 * a), pow_mul (2 : ℕ) 2 a]
  norm_num

theorem kasami_standard_product_not_power {n k l : ℕ} (hn : 14 ≤ n)
    (hk : Nat.gcd n k = 2) (hl : Nat.gcd n l = 2) (t : ℕ) :
    ¬ Nat.ModEq (2 ^ n - 1) (kasamiExponent k * kasamiExponent l) (2 ^ t) := by
  have hn2 : 2 ∣ n := hk ▸ Nat.gcd_dvd_left n k
  have hk2 : 2 ∣ k := hk ▸ Nat.gcd_dvd_right n k
  have hl2 : 2 ∣ l := hl ▸ Nat.gcd_dvd_right n l
  obtain ⟨m, rfl⟩ := hn2
  obtain ⟨a, rfl⟩ := hk2
  obtain ⟨b, rfl⟩ := hl2
  have hca : Nat.Coprime a m := by
    rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm]
    rw [Nat.gcd_mul_left] at hk
    omega
  have hcb : Nat.Coprime b m := by
    rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm]
    rw [Nat.gcd_mul_left] at hl
    omega
  rw [kasami_exponent_base_four, kasami_exponent_base_four,
    show (2 : ℕ) ^ (2 * m) = 4 ^ m from pow_mul 2 2 m]
  exact kasami_product_not_two_power (by omega) hca hcb t

theorem kasami_inverse_kasami_pair_ne {n k l : ℕ} (hn : 14 ≤ n)
    (hk : k ∈ goldIndices n) (hl : l ∈ goldIndices n) (hodd : Odd (n / 2)) :
    orbit n (kasamiExponent k) ≠ orbit n (mersenneInverse n (kasamiExponent l)) := by
  intro he
  have hc := kasami_exponent_gcd (by omega) (mem_goldIndices.mp hl).2 hodd
  obtain ⟨t, ht⟩ := product_modEq_power_of_orbit_eq_inverse (by omega) hc he
  exact kasami_standard_product_not_power hn (mem_goldIndices.mp hk).2 (mem_goldIndices.mp hl).2 t ht

end

section

open OMA.S_oeis_a401119
open Classical

theorem mersenne_inverse_mod_base (n d : ℕ) :
    mersenneInverse n (d % (2 ^ n - 1)) = mersenneInverse n d := by
  have he : ((d % (2 ^ n - 1) : ℕ) : ZMod (2 ^ n - 1)) = (d : ZMod (2 ^ n - 1)) :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mpr (Nat.mod_modEq _ _)
  exact congrArg (fun z : ZMod (2 ^ n - 1) => (z⁻¹).val) he

theorem mersenne_inverse_image_orbit_unit {n d : ℕ} (hn : 2 ≤ n) (hd : Nat.gcd d (2 ^ n - 1) = 1) :
    (orbit n d).image (mersenneInverse n) = orbit n (mersenneInverse n d) := by
  have hm := mersenne_one_lt hn
  have hc := (Nat.mod_modEq d (2 ^ n - 1)).gcd_eq.trans hd
  have hh := mersenne_inverse_image_orbit hn (Nat.mod_lt d (by omega : 0 < 2 ^ n - 1)) hc
  simpa only [orbit_mod_base, mersenne_inverse_mod_base] using hh

theorem mersenne_inverse_orbit_eq_iff_unit {n d e : ℕ} (hn : 2 ≤ n)
    (hd : Nat.gcd d (2 ^ n - 1) = 1) (he : Nat.gcd e (2 ^ n - 1) = 1) :
    orbit n (mersenneInverse n d) = orbit n (mersenneInverse n e) ↔ orbit n d = orbit n e := by
  have hm := mersenne_one_lt hn
  have hpos : 0 < 2 ^ n - 1 := by omega
  have hdmod := (Nat.mod_modEq d (2 ^ n - 1)).gcd_eq.trans hd
  have hemod := (Nat.mod_modEq e (2 ^ n - 1)).gcd_eq.trans he
  have hh := mersenne_inverse_orbit_eq_iff hn (Nat.mod_lt d hpos) hdmod (Nat.mod_lt e hpos) hemod
  simpa only [orbit_mod_base, mersenne_inverse_mod_base] using hh

noncomputable def inverseKasamiOrbitFamily (n : ℕ) : Finset (Finset ℕ) :=
  (kasamiOrbitFamily n).image (fun u => u.image (mersenneInverse n))

theorem mem_inverseKasamiOrbitFamily {n : ℕ} {u : Finset ℕ} (hn : 6 ≤ n) (hodd : Odd (n / 2)) :
    u ∈ inverseKasamiOrbitFamily n ↔
      ∃ k ∈ goldIndices n, orbit n (mersenneInverse n (kasamiExponent k)) = u := by
  constructor
  · intro h
    rcases Finset.mem_image.mp h with ⟨v, hv, rfl⟩
    rcases Finset.mem_image.mp hv with ⟨k, hk, rfl⟩
    have hcop := kasami_exponent_gcd (by omega : 2 ≤ n) (mem_goldIndices.mp hk).2 hodd
    exact ⟨k, hk, (mersenne_inverse_image_orbit_unit (by omega) hcop).symm⟩
  · rintro ⟨k, hk, rfl⟩
    have hcop := kasami_exponent_gcd (by omega : 2 ≤ n) (mem_goldIndices.mp hk).2 hodd
    exact Finset.mem_image.mpr ⟨orbit n (kasamiExponent k),
      Finset.mem_image.mpr ⟨k, hk, rfl⟩, mersenne_inverse_image_orbit_unit (by omega) hcop⟩

theorem inverse_kasami_family_card {n : ℕ} (hn : 6 ≤ n) (heven : Even n) (hodd : Odd (n / 2)) :
    (inverseKasamiOrbitFamily n).card = Nat.totient (n / 2) / 2 := by
  calc
    (inverseKasamiOrbitFamily n).card = (kasamiOrbitFamily n).card := by
      apply Finset.card_image_of_injOn
      intro u hu v hv heq
      rcases Finset.mem_image.mp hu with ⟨k, hk, rfl⟩
      rcases Finset.mem_image.mp hv with ⟨l, hl, rfl⟩
      have htwo : 2 ≤ n := by omega
      have hkc := kasami_exponent_gcd htwo (mem_goldIndices.mp hk).2 hodd
      have hlc := kasami_exponent_gcd htwo (mem_goldIndices.mp hl).2 hodd
      change (orbit n (kasamiExponent k)).image (mersenneInverse n) =
        (orbit n (kasamiExponent l)).image (mersenneInverse n) at heq
      rw [mersenne_inverse_image_orbit_unit htwo hkc, mersenne_inverse_image_orbit_unit htwo hlc] at heq
      exact (mersenne_inverse_orbit_eq_iff_unit htwo hkc hlc).mp heq
    _ = Nat.totient (n / 2) / 2 := kasami_orbit_family_card hn heven

theorem inverse_kasami_family_subset_admissible {n : ℕ} (hn : 6 ≤ n) (hodd : Odd (n / 2)) :
    inverseKasamiOrbitFamily n ⊆ ((Finset.Icc 1 (2 ^ n - 2)).filter
      (fun d => Nat.gcd d (2 ^ n - 1) = 1 ∧ diffUnif n d = 4)).image (orbit n) := by
  intro u hu
  rcases (mem_inverseKasamiOrbitFamily hn hodd).mp hu with ⟨k, hk, rfl⟩
  exact inverse_kasami_orbit_mem (by omega) (mem_goldIndices.mp hk).2 hodd

theorem inverse_orbit_not_mem_inverse_kasami_family {n : ℕ} (hn : 6 ≤ n) (hodd : Odd (n / 2)) :
    orbit n (2 ^ n - 2) ∉ inverseKasamiOrbitFamily n := by
  intro h
  rcases (mem_inverseKasamiOrbitFamily hn hodd).mp h with ⟨k, hk, he⟩
  have htwo : 2 ≤ n := by omega
  have hcop := kasami_exponent_gcd htwo (mem_goldIndices.mp hk).2 hodd
  have hh := he.trans (congrArg (orbit n) (mersenne_inverse_of_inverse_exponent htwo).symm)
  have hbase := (mersenne_inverse_orbit_eq_iff_unit htwo hcop (inverse_exponent_gcd htwo)).mp hh
  exact inverse_orbit_not_mem_kasami_family hn (Finset.mem_image.mpr ⟨k, hk, hbase⟩)

theorem gold_inverse_kasami_family_disjoint {n : ℕ} (hn : 10 ≤ n) (hodd : Odd (n / 2)) :
    Disjoint (goldOrbitFamily n) (inverseKasamiOrbitFamily n) := by
  apply Finset.disjoint_left.mpr
  intro u hg hi
  rcases Finset.mem_image.mp hg with ⟨l, hl, rfl⟩
  rcases (mem_inverseKasamiOrbitFamily (by omega) hodd).mp hi with ⟨k, hk, he⟩
  exact gold_kasami_inverse_pair_ne hn hk hl hodd he.symm

theorem inverse_gold_inverse_kasami_disjoint {n : ℕ} (hn : 6 ≤ n) (hodd : Odd (n / 2)) :
    Disjoint (inverseGoldOrbitFamily n) (inverseKasamiOrbitFamily n) := by
  apply Finset.disjoint_left.mpr
  intro u hg hi
  rcases (mem_inverseGoldOrbitFamily hn hodd).mp hg with ⟨l, hl, he⟩
  rcases (mem_inverseKasamiOrbitFamily hn hodd).mp hi with ⟨k, hk, hf⟩
  have htwo : 2 ≤ n := by omega
  have hlc := gold_exponent_gcd (mem_goldIndices.mp hl).2 hodd
  have hkc := kasami_exponent_gcd htwo (mem_goldIndices.mp hk).2 hodd
  have hbase := (mersenne_inverse_orbit_eq_iff_unit htwo hlc hkc).mp (he.trans hf.symm)
  apply Finset.disjoint_left.mp (kasami_gold_orbit_disjoint hn)
    (Finset.mem_image.mpr ⟨k, hk, rfl⟩)
  exact Finset.mem_image.mpr ⟨l, hl, hbase⟩

theorem kasami_inverse_kasami_disjoint {n : ℕ} (hn : 14 ≤ n) (hodd : Odd (n / 2)) :
    Disjoint (kasamiOrbitFamily n) (inverseKasamiOrbitFamily n) := by
  apply Finset.disjoint_left.mpr
  intro u hkas hi
  rcases Finset.mem_image.mp hkas with ⟨k, hk, rfl⟩
  rcases (mem_inverseKasamiOrbitFamily (by omega) hodd).mp hi with ⟨l, hl, he⟩
  exact kasami_inverse_kasami_pair_ne hn hk hl hodd he.symm

theorem gold_pair_kasami_pair_disjoint {n : ℕ} (hn : 14 ≤ n) (hodd : Odd (n / 2)) :
    Disjoint (goldOrbitFamily n ∪ inverseGoldOrbitFamily n)
      (kasamiOrbitFamily n ∪ inverseKasamiOrbitFamily n) := by
  apply Finset.disjoint_left.mpr
  intro u hg hk
  rcases Finset.mem_union.mp hg with hg | hg <;> rcases Finset.mem_union.mp hk with hk | hk
  · exact Finset.disjoint_left.mp (kasami_gold_orbit_disjoint (by omega : 6 ≤ n)) hk hg
  · exact Finset.disjoint_left.mp (gold_inverse_kasami_family_disjoint (by omega) hodd) hg hk
  · exact Finset.disjoint_left.mp (kasami_inverse_gold_orbit_disjoint (by omega) hodd) hk hg
  · exact Finset.disjoint_left.mp (inverse_gold_inverse_kasami_disjoint (by omega) hodd) hg hk

noncomputable def explicitOrbitFamily (n : ℕ) : Finset (Finset ℕ) :=
  insert (orbit n (2 ^ n - 2))
    ((goldOrbitFamily n ∪ inverseGoldOrbitFamily n) ∪ (kasamiOrbitFamily n ∪ inverseKasamiOrbitFamily n))

theorem explicit_orbit_family_card {n : ℕ} (hn : 14 ≤ n) (heven : Even n) (hodd : Odd (n / 2)) :
    (explicitOrbitFamily n).card = 2 * Nat.totient (n / 2) + 1 := by
  have hsix : 6 ≤ n := by omega
  have hnot : orbit n (2 ^ n - 2) ∉
      ((goldOrbitFamily n ∪ inverseGoldOrbitFamily n) ∪ (kasamiOrbitFamily n ∪ inverseKasamiOrbitFamily n)) := by
    intro h
    rcases Finset.mem_union.mp h with hg | hk
    · rcases Finset.mem_union.mp hg with hg | hi
      · exact inverse_orbit_not_mem_gold_family hsix hg
      · exact inverse_orbit_not_mem_inverse_gold_family hsix hodd hi
    · rcases Finset.mem_union.mp hk with hk | hi
      · exact inverse_orbit_not_mem_kasami_family hsix hk
      · exact inverse_orbit_not_mem_inverse_kasami_family hsix hodd hi
  rw [explicitOrbitFamily, Finset.card_insert_of_notMem hnot,
    Finset.card_union_of_disjoint (gold_pair_kasami_pair_disjoint hn hodd),
    Finset.card_union_of_disjoint (gold_inverse_gold_disjoint hsix heven hodd),
    Finset.card_union_of_disjoint (kasami_inverse_kasami_disjoint hn hodd),
    gold_orbit_family_card hsix heven, inverse_gold_family_card hsix heven hodd,
    kasami_orbit_family_card hsix heven, inverse_kasami_family_card hsix heven hodd]
  obtain ⟨w, hw⟩ := Nat.totient_even (by omega : 2 < n / 2)
  omega

theorem explicit_orbit_family_subset {n : ℕ} (hn : 14 ≤ n) (heven : Even n) (hodd : Odd (n / 2)) :
    explicitOrbitFamily n ⊆ ((Finset.Icc 1 (2 ^ n - 2)).filter
      (fun d => Nat.gcd d (2 ^ n - 1) = 1 ∧ diffUnif n d = 4)).image (orbit n) := by
  apply Finset.insert_subset_iff.mpr
  have htwo : 2 ≤ n := by omega
  refine ⟨?_, ?_⟩
  · apply Finset.mem_image.mpr
    refine ⟨2 ^ n - 2, Finset.mem_filter.mpr ⟨?_, inverse_exponent_gcd htwo,
      diffUnif_inverse htwo heven⟩, rfl⟩
    have hq : 4 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 0 < 2) htwo
    exact Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
  · intro u hu
    rcases Finset.mem_union.mp hu with hg | hk
    · rcases Finset.mem_union.mp hg with hg | hi
      · exact gold_family_subset_admissible (by omega) hodd hg
      · exact inverse_gold_family_subset_admissible (by omega) hodd hi
    · rcases Finset.mem_union.mp hk with hk | hi
      · exact kasami_family_subset_admissible htwo hodd hk
      · exact inverse_kasami_family_subset_admissible (by omega) hodd hi

theorem two_totient_add_one_le_a_of_mod_four {n : ℕ} (hn : 12 ≤ n) (hm : n % 4 = 2) :
    2 * Nat.totient (n / 2) + 1 ≤ a n := by
  have hlarge : 14 ≤ n := by omega
  have heven : Even n := Nat.even_iff.mpr (by omega)
  have hodd : Odd (n / 2) := by rw [Nat.odd_iff]; omega
  have hc := Finset.card_le_card (explicit_orbit_family_subset hlarge heven hodd)
  rw [explicit_orbit_family_card hlarge heven hodd] at hc
  exact hc

theorem mod_four_count_iff_explicit_exhaustive {n : ℕ} (hn : 12 ≤ n) (hm : n % 4 = 2) :
    a n = 2 * Nat.totient (n / 2) + 1 ↔
      ((Finset.Icc 1 (2 ^ n - 2)).filter
        (fun d => Nat.gcd d (2 ^ n - 1) = 1 ∧ diffUnif n d = 4)).image (orbit n) ⊆
        explicitOrbitFamily n := by
  let s := ((Finset.Icc 1 (2 ^ n - 2)).filter
    (fun d => Nat.gcd d (2 ^ n - 1) = 1 ∧ diffUnif n d = 4)).image (orbit n)
  have hlarge : 14 ≤ n := by omega
  have heven : Even n := Nat.even_iff.mpr (by omega)
  have hodd : Odd (n / 2) := by rw [Nat.odd_iff]; omega
  have hsub : explicitOrbitFamily n ⊆ s := explicit_orbit_family_subset hlarge heven hodd
  have hc := explicit_orbit_family_card hlarge heven hodd
  change s.card = 2 * Nat.totient (n / 2) + 1 ↔ s ⊆ explicitOrbitFamily n
  constructor
  · intro h
    exact (Finset.eq_of_subset_of_card_le hsub (by omega)).ge
  · intro h
    exact (congrArg Finset.card (Finset.Subset.antisymm hsub h)).symm.trans hc

end

end MathFleet.W23.A401119
