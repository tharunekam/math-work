import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.KasamiGraph
import FleetResearch.W23.A401119.KasamiFrobenius
import FleetResearch.W23.A401119.KasamiOrbit
import Mathlib

namespace MathFleet.W23.A401119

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

end MathFleet.W23.A401119
