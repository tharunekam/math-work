import SurplusCount
import CanonicalPrimeCounts
import Singer707Interval
import PrimePowerIntervals
import FormalConjectures.ErdosProblems.«30»

namespace W866.SurplusDensity

open Finset Filter
open scoped BigOperators

/-- The Chebyshev increment is at most the number of primes times the endpoint logarithm. -/
theorem theta_increment_le (r : ℕ) :
    Chebyshev.theta ((2*r : ℕ) : ℝ) - Chebyshev.theta (r : ℝ) ≤
      ((primeBlock r).card : ℝ)*Real.log ((2*r : ℕ) : ℝ) := by
  classical
  let A := (Ioc 0 r).filter Nat.Prime
  let P := primeBlock r
  have cover : A ∪ P = (Ioc 0 (2*r)).filter Nat.Prime := by
    ext n
    simp only [A,P,primeBlock,mem_union,mem_filter,mem_Ioc]
    constructor
    · rintro (⟨⟨hn,hr⟩,hp⟩ | ⟨⟨hr,hu⟩,hp⟩)
      · exact ⟨⟨hn,by omega⟩,hp⟩
      · exact ⟨⟨by omega,hu⟩,hp⟩
    · rintro ⟨⟨hn,hu⟩,hp⟩
      by_cases small : n ≤ r
      · exact Or.inl ⟨⟨hn,small⟩,hp⟩
      · exact Or.inr ⟨⟨by omega,hu⟩,hp⟩
  have dis : Disjoint A P := by
    apply disjoint_left.mpr
    intro n hn hm
    exact (not_lt_of_ge (mem_Ioc.mp (mem_filter.mp hn).1).2) (mem_Ioc.mp (mem_filter.mp hm).1).1
  have diff : Chebyshev.theta ((2*r : ℕ) : ℝ) - Chebyshev.theta (r : ℝ) =
      ∑ p ∈ P, Real.log (p : ℝ) := by
    unfold Chebyshev.theta
    simp only [Nat.floor_natCast]
    rw [← cover,sum_union dis]
    change (∑ p ∈ A, Real.log (p : ℝ)) + (∑ p ∈ P, Real.log (p : ℝ)) -
      (∑ p ∈ A, Real.log (p : ℝ)) = _
    ring
  rw [diff]
  calc
    _ ≤ ∑ _p ∈ P, Real.log ((2*r : ℕ) : ℝ) := by
      apply sum_le_sum
      intro p hp
      have pos : 0 < p := (mem_filter.mp hp).2.pos
      have bound : p ≤ 2*r := (mem_Ioc.mp (mem_filter.mp hp).1).2
      exact Real.log_le_log (by exact_mod_cast pos) (by exact_mod_cast bound)
    _ = _ := by simp [P]

/-- A fixed relative-error instance of the existing checked prime number theorem. -/
theorem theta_increment_eventually :
    ∀ᶠ r : ℕ in atTop, (r : ℝ)/2 ≤
      Chebyshev.theta ((2*r : ℕ) : ℝ) - Chebyshev.theta (r : ℝ) := by
  obtain ⟨X,hX⟩ := Filter.eventually_atTop.1
    (chebyshev_asymptotic.isLittleO.bound (by norm_num : 0 < (1:ℝ)/8))
  apply Filter.eventually_atTop.2
  refine ⟨⌈X⌉₊+1,fun r hr => ?_⟩
  have rh : ((⌈X⌉₊ : ℕ) : ℝ)+1 ≤ (r : ℝ) := by exact_mod_cast hr
  have xc := Nat.le_ceil X
  have rX : X ≤ (r : ℝ) := by linarith
  have r0 : (0:ℝ) ≤ r := by positivity
  have a := hX (r : ℝ) rX
  have b := hX (2*(r : ℝ)) (by linarith)
  simp only [Pi.sub_apply,id_eq,Real.norm_eq_abs] at a b
  rw [abs_of_nonneg r0] at a
  rw [abs_of_nonneg (by positivity : (0:ℝ) ≤ 2*(r : ℝ))] at b
  push_cast
  linarith [(abs_le.mp a).2,(abs_le.mp b).1]

/-- Every sufficiently large interval (r²,4r²] contains at least
r²/(400000 log(2r)) lengths with Sidon surplus at least 1.25001. -/
theorem dyadic_surplus_count :
    ∀ᶠ r : ℕ in atTop, (r : ℝ)^2 ≤
      400000 * Real.log ((2*r : ℕ) : ℝ) * ((good Erdos30.h r).card : ℝ) := by
  have mono : Monotone Erdos30.h := fun _ _ h => W38.PrimePowerIntervals.max_interval_mono h
  have seed (p : ℕ) (hp : p.Prime) (big : 10000000 ≤ p) :
      p+1 ≤ Erdos30.h ((p^2+p+1)-15001*(p^2+p+1)/(10000*(p+1))) := by
    exact W91.Singer707Interval.prime_power_interval
      ((isPrimePow_nat_iff p).2 ⟨p,1,hp,by decide,by simp⟩) big
  filter_upwards [theta_increment_eventually,eventually_ge_atTop (10000000 : ℕ)] with r hgap hr
  have perPrime := count_of_prime_block mono seed r hr
  have mass : (r : ℝ)*((primeBlock r).card : ℝ) ≤ 200000*((good Erdos30.h r).card : ℝ) := by
    exact_mod_cast perPrime
  have gap := hgap.trans (theta_increment_le r)
  have log0 := Real.log_natCast_nonneg (2*r)
  have a := mul_le_mul_of_nonneg_left gap (show (0:ℝ) ≤ r by positivity)
  have b := mul_le_mul_of_nonneg_right mass log0
  nlinarith only [a,b]

end W866.SurplusDensity

#print axioms chebyshev_asymptotic
#print axioms W866.SurplusDensity.pointwise
#print axioms W866.SurplusDensity.count_of_prime_block
#print axioms W866.SurplusDensity.theta_increment_eventually
#print axioms W866.SurplusDensity.dyadic_surplus_count
