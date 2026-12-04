import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.SieveField
import FleetResearch.W23.A401119.SieveFiber
import FleetResearch.W23.A401119.SievePolynomial
import Mathlib

namespace MathFleet.W23.A401119

section

open OMA.S_oeis_a401119

theorem degree_two_extra_root_excludes {n d : ℕ} (hn : n≠0) (he : Even n) (hd : d≠0)
    (hr : d%3≠0) (x : GaloisField 2 n) (hx : (x+1)^d+x^d=1) (h4 : x^4≠x) :
    4 < diffUnif n d := by
  by_contra! hu
  exact h4 (degree_two_one_fiber_fixed hn he hd hr hu x hx)

theorem differenceFiber_map_le {K L : Type*} [Field K] [Field L] [Finite L]
    (f : K →+* L) (d : ℕ) (a b : K) :
    (differenceFiber d a b).ncard ≤ (differenceFiber d (f a) (f b)).ncard := by
  apply Set.ncard_le_ncard_of_injOn f
  · intro x hx
    change (f x + f a) ^ d + f x ^ d = f b
    have h : (x + a) ^ d + x ^ d = b := hx
    simpa only [map_add, map_pow] using congrArg f h
  · exact f.injective.injOn

theorem diffUnif_subfield_le {t n : ℕ} (ht : t ≠ 0) (hn : n ≠ 0)
    (hdiv : t ∣ n) (d : ℕ) :
    diffUnif t d ≤ diffUnif n d := by
  obtain ⟨f⟩ := galoisField_subfield_embeds ht hn hdiv
  apply csSup_le
  · exact ⟨(differenceFiber d (1 : GaloisField 2 t) 0).ncard,
      1, one_ne_zero, 0, rfl⟩
  · rintro m ⟨a, ha, b, rfl⟩
    calc
      (differenceFiber d a b).ncard ≤ (differenceFiber d (f a) (f b)).ncard :=
        differenceFiber_map_le f.toRingHom d a b
      _ ≤ diffUnif n d :=
        ncard_differenceFiber_le_diffUnif n d (f a) (f b) ((map_ne_zero f).mpr ha)

theorem unity_neighbours_obstruct {t n d g i : ℕ} (ht : 0 < t) (he : Even t)
    (hn : n≠0) (hdiv : t∣n) (hd : d≠0) (h3 : d%3≠0) (hs : Nat.ModEq g d (2^i))
    (x : GaloisField 2 t) (hu : x^g=1) (hv : (x+1)^g=1) (h4 : x^4≠x) :
    4 < diffUnif n d := by
  have hx := pow_eq_pow_of_modEq hs hu
  have hy := pow_eq_pow_of_modEq hs hv
  have hh : (x+1)^d+x^d=1 := by
    rw [hx,hy,add_pow_char_pow,one_pow,add_right_comm,CharTwo.add_self_eq_zero,zero_add]
  exact (degree_two_extra_root_excludes ht.ne' he hd h3 x hh h4).trans_le
    (diffUnif_subfield_le ht.ne' hn hdiv d)

end

section

open OMA.S_oeis_a401119
open Polynomial

theorem admissible_cyclotomic_neighbour_sieve {t n d g i : ℕ} (ht : 0 < t) (he : Even t)
    (hn : n≠0) (hdiv : t∣n) (hd : d≠0) (h3 : d%3≠0) (hs : Nat.ModEq g d (2^i))
    (ha : diffUnif n d ≤ 4) :
    EuclideanDomain.gcd (binaryFieldPolynomial t) (binaryNeighbourPolynomial g) ∣
        binaryFieldPolynomial 2 := by
  apply (binary_neighbour_sieve_iff ht).mpr
  intro x hx hy
  by_contra hh
  exact (Nat.not_lt_of_ge ha) (unity_neighbours_obstruct ht he hn hdiv hd h3 hs x hx hy hh)

end

end MathFleet.W23.A401119
