import UniformTail
import FormalConjectures.ErdosProblems.«970»

/-! A polynomial uniform Jacobsthal bound for arbitrary signed origins and all positive moduli. -/

namespace Fleet687.Uniform

open Finset Nat Fleet687.Bonferroni

private theorem translated_class {a : ℤ} {p j : ℕ} (hp : p.Prime) (hj : 1 ≤ j)
    (divides : p ∣ (a + ((j-1 : ℕ) : ℤ)).natAbs) :
    j ≡ ((1-a) % (p : ℤ)).toNat [MOD p] := by
  have pp : 0 < (p : ℤ) := by exact_mod_cast hp.pos
  have sub : ((j-1 : ℕ) : ℤ) = (j : ℤ)-1 := by omega
  have dp : (p : ℤ) ∣ a + ((j-1 : ℕ) : ℤ) := Int.natCast_dvd.mpr divides
  have congr : (j : ℤ) ≡ 1-a [ZMOD (p : ℤ)] := by
    apply Int.modEq_iff_dvd.mpr
    have minus : (p : ℤ) ∣ -(a + ((j-1 : ℕ) : ℤ)) := dvd_neg.mpr dp
    simpa only [sub, show 1-a-(j : ℤ) = -(a+((j : ℤ)-1)) by ring] using minus
  apply Int.natCast_modEq_iff.mp
  change (j : ℤ) % (p : ℤ) = ((((1-a) % (p : ℤ)).toNat : ℤ) % (p : ℤ))
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ pp.ne'), Int.emod_emod]
  exact congr

private theorem polynomial_window_size (k : ℕ) :
    let s := 16*k+15
    16*s*(2^23*s^58+k+1) ≤ 2^264*(k+1)^59 := by
  let s := 16*k+15
  change 16*s*(2^23*s^58+k+1) ≤ 2^264*(k+1)^59
  have spos : 0 < s := by dsimp [s]; omega
  have spow : s ≤ s^58 := by
    simpa only [pow_one] using Nat.pow_le_pow_right spos (by decide : 1 ≤ 58)
  have small : k+1 ≤ s^58 := (show k+1 ≤ s by dsimp [s]; omega).trans spow
  have large : s ≤ 16*(k+1) := by dsimp [s]; omega
  have cap : 2^23*s^58+k+1 ≤ 2^24*s^58 := by
    calc
      _ = 2^23*s^58+(k+1) := by omega
      _ ≤ 2^23*s^58+s^58 := Nat.add_le_add_left small _
      _ ≤ _ := by omega
  calc
    _ ≤ 16*s*(2^24*s^58) := Nat.mul_le_mul_left _ cap
    _ = 2^28*s^59 := by ring
    _ ≤ 2^28*(16*(k+1))^59 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left large _)
    _ = _ := by ring

/-- Every sequence of this many consecutive integers contains a site coprime to
n whenever n is positive and has at most k distinct prime divisors. -/
theorem polynomial_uniform (k : ℕ) :
    Erdos970.IsJacobsthalBound k (2^264*(k+1)^59) := by
  classical
  intro n hn card a
  let s := 16*k+15
  let x := s^2
  let D := 2^23*s^58
  let H := 16*s*(D+k+1)
  let P := n.primeFactors.filter (fun p => x < p)
  let b : ℕ → ℕ := fun p => ((1-a) % (p : ℤ)).toNat
  have budget : P.card ≤ k := (card_le_card (filter_subset _ _)).trans card
  have big (p : ℕ) (hp : p ∈ P) : (16*k+15)^2 < p := (mem_filter.mp hp).2
  obtain ⟨j,good,miss⟩ := uniform_surviving_site k b P budget big
  have domain : j ∈ Icc 1 H := (mem_filter.mp good).1
  have low := (mem_Icc.mp domain).1
  have high := (mem_Icc.mp domain).2
  have short : H ≤ 2^264*(k+1)^59 := polynomial_window_size k
  refine ⟨j-1, by omega, ?_⟩
  by_contra no
  obtain ⟨p,prime,at_site,divides⟩ := Nat.Prime.not_coprime_iff_dvd.mp no
  have hit : j ≡ b p [MOD p] := translated_class prime low at_site
  by_cases isp : p ≤ x
  · have forbidden : ¬(hitSet x b j).Nonempty := (mem_filter.mp good).2
    exact forbidden ⟨p, mem_filter.mpr ⟨mem_primesLE.mpr ⟨isp,prime⟩,hit⟩⟩
  · apply miss
    exact mem_biUnion.mpr ⟨p, mem_filter.mpr ⟨prime.mem_primeFactors divides hn.ne', by omega⟩,
      mem_filter.mpr ⟨domain,hit⟩⟩

/-- The least uniform interval bound satisfies the same explicit estimate. -/
theorem jacobsthal_polynomial (k : ℕ) :
    Erdos970.jacobsthalFunction k ≤ 2^264*(k+1)^59 := by
  change sInf {m : ℕ | Erdos970.IsJacobsthalBound k m} ≤ _
  exact csInf_le (OrderBot.bddBelow _) (polynomial_uniform k)

end Fleet687.Uniform

#print axioms Fleet687.Uniform.polynomial_uniform
#print axioms Fleet687.Uniform.jacobsthal_polynomial
