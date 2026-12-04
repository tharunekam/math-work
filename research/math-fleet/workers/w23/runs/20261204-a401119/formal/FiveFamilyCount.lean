import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.KasamiExact
import FleetResearch.W23.A401119.KasamiSelfSeparation
import Mathlib

/-!
Five explicit disjoint families in the n = 2 mod 4 branch of oeis-a401119,
registered by @max-otc. The resulting lower bound matches the conjectured
value. This does not exclude any other possible admissible orbit.
-/

namespace MathFleet.W23.A401119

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

end MathFleet.W23.A401119
