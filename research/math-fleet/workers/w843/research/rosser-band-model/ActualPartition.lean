import RosserCanonical
import FineGrid

namespace Fleet687.Rosser.HornerBound

open Finset Nat Fleet687.Bonferroni Fleet687.DyadicWheel

def lowPrimes (b x : ℕ) : Finset ℕ := (primesLE x).filter (fun p => p≤2^(3*b))

theorem low_high_disjoint (b x : ℕ) : Disjoint (highPrimes b x).toFinset (lowPrimes b x) := by
  apply Finset.disjoint_left.mpr
  intro p high low
  have lo := ((mem_highPrimes b x p).mp (List.mem_toFinset.mp high)).2.1
  have hi := (Finset.mem_filter.mp low).2
  omega

theorem low_high_cover {b x : ℕ} (top : x≤2^(512*b)) :
    (highPrimes b x).toFinset∪lowPrimes b x=primesLE x := by
  ext p
  rw [Finset.mem_union,List.mem_toFinset,mem_highPrimes]
  constructor
  · rintro (⟨prime,_,small,_⟩|low)
    · exact mem_primesLE.mpr ⟨small,prime⟩
    · exact (Finset.mem_filter.mp low).1
  · intro hp
    obtain ⟨small,prime⟩ := mem_primesLE.mp hp
    by_cases low : p≤2^(3*b)
    · exact Or.inr (Finset.mem_filter.mpr ⟨hp,low⟩)
    · exact Or.inl ⟨prime,Nat.lt_of_not_ge low,small,small.trans top⟩

/-- The Euler density occurring in the explicit-window theorem is exactly
the full original prime density, with no lost wheel or endpoint prime. -/
theorem actual_density_factorization {b x : ℕ} (top : x≤2^(512*b)) :
    realQ b x*(∏ p∈lowPrimes b x,(1-primeWeight p))=fullPrimeDensity x := by
  change remaining primeWeight (highPrimes b x)*_=_
  rw [remaining_as_product _ _ (highPrimes_nodup b x),←Finset.prod_union (low_high_disjoint b x),low_high_cover top]
  apply Finset.prod_congr rfl
  intro p hp
  rw [primeWeight,if_pos (prime_of_mem_primesLE hp)]

theorem actual_density_32 {b x : ℕ} (top : x≤2^(512*b)) (large : 16384≤x.log2) :
    1≤(realQ b x*(∏ p∈lowPrimes b x,(1-primeWeight p)))^32*x := by
  rw [actual_density_factorization top]
  let q := fullPrimeDensity x
  have nonnegative : 0≤q := full_density_nonneg x
  have small : q≤1 := by
    change (∏ p∈primesLE x,(1-(p:ℝ)⁻¹))≤1
    calc _ ≤ ∏ _p∈primesLE x,(1:ℝ) := Finset.prod_le_prod
            (fun p _ => sub_nonneg.mpr (reciprocal_unit_interval p).2)
            (fun p _ => by have h := (reciprocal_unit_interval p).1; linarith)
         _ = _ := by simp
  have powers (n : ℕ) : q^n≤1 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ]
      exact (mul_le_mul_of_nonneg_right ih nonnegative).trans (by simpa using small)
  have compare : q^128≤q^32 := by
    calc _ = q^32*q^96 := by rw [←pow_add]
         _ ≤ q^32*1 := mul_le_mul_of_nonneg_left (powers 96) (pow_nonneg nonnegative 32)
         _ = _ := mul_one _
  have original := full_density_one_twenty_eighth x large
  change 1≤q^32*(x:ℝ)
  exact (by simpa only [mul_comm (x:ℝ)] using original : 1≤q^128*(x:ℝ)).trans
    (mul_le_mul_of_nonneg_right compare (Nat.cast_nonneg x))

/-- The fine integer grid supplies every large x with an actual admissible
band width b, simultaneously covering all primes and controlling its modulus. -/
theorem actual_grid {x : ℕ} (hx : 0<x) (large : 2^40≤x.log2+1) :
    ∃ m c b : ℕ, 14≤m ∧ 1024≤c ∧ c≤2048 ∧ b=128*c*2^m ∧
      2500≤b ∧ x≤2^(512*b) ∧ ((2:ℕ)^(512*b))^1024≤(2*x)^1025 := by
  obtain ⟨m,c,depth,lo,hi,below,above⟩ := fine_offset_grid (x.log2+1) large
  have scale := fine_grid_scale hx below above
  let b := 128*c*2^m
  have eq : 512*b=65536*(c*2^m) := by dsimp [b]; ring
  have big : 2500≤b := by
    have d : 0<2^m := by positivity
    have h := Nat.mul_le_mul_left (128*c) d
    dsimp [b]
    simpa only [Nat.mul_one] using (show 2500≤128*c*2^m by nlinarith only [lo,h])
  exact ⟨m,c,b,depth,lo,hi,rfl,big,by rw [eq]; exact scale.1,by rw [eq]; exact scale.2⟩

end Fleet687.Rosser.HornerBound

#print axioms Fleet687.Rosser.HornerBound.low_high_disjoint
#print axioms Fleet687.Rosser.HornerBound.low_high_cover
#print axioms Fleet687.Rosser.HornerBound.actual_density_factorization
#print axioms Fleet687.Rosser.HornerBound.actual_density_32
#print axioms Fleet687.Rosser.HornerBound.actual_grid
