import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Erdos77Greedy

open Finset

/-- All mean degrees on the same majority side obey the corresponding
anchor bound. Clearing the cardinality parameter s removes division. -/
theorem anchored_mean (n s d b D T : ℤ) (ns : 0≤s) (nd : 0≤D)
    (degrees : d+b=n-1) (major : b≤d) (minimum : s*d≤T) (cap : d*b≤(n-1)*D) :
    T*((n-1)*s-T)≤n*D*s*s := by
  have sb : s*b≤T := (mul_le_mul_of_nonneg_left major ns).trans minimum
  have nonnegative := mul_nonneg (sub_nonneg.mpr minimum) (sub_nonneg.mpr sb)
  have product : T*((n-1)*s-T)≤s*s*(d*b) := by
    rw [←degrees]
    nlinarith only [nonnegative]
  have expanded := mul_le_mul_of_nonneg_left cap (mul_nonneg ns ns)
  have residual := mul_nonneg nd (mul_nonneg ns ns)
  nlinarith only [product,expanded,residual]

/-- The integer form of the centered subset second-moment inequality. -/
theorem centered_bound (n s T D K gap E U : ℤ) (np : 0≤n)
    (raw : U+E+D*s*s=s*T+D*s+gap) (red : T*((n-1)*s-T)≤n*D*s*s)
    (rows : gap≤s*K) :
    n*n*U-n*(T*T)≤n*n*(D+K)*s+n*(T*s-n*E) := by
  have val : U=s*T+D*s+gap-E-D*s*s := by linarith only [raw]
  have eq : n*n*U-n*(T*T)=
      n*n*D*s+n*(T*s-n*E)+n*n*gap+n*(T*((n-1)*s-T)-n*D*s*s) := by
    rw [val]
    ring
  have last := mul_nonpos_of_nonneg_of_nonpos np (sub_nonpos.mpr red)
  have block := mul_le_mul_of_nonneg_left rows (mul_nonneg np np)
  rw [eq]
  calc
    _ ≤ n*n*D*s+n*(T*s-n*E)+n*n*(s*K) := by linarith only [last,block]
    _ = _ := by ring

/-- Centered sum of squares over exactly n vertices, using their actual
integer degree sum T. -/
theorem center_sum {V : Type*} [Fintype V] (n T : ℤ) (a : V→ℤ)
    (total : ∑ v,a v=T) (card : (Fintype.card V:ℤ)=n) :
    (∑ v,(T-n*a v)*(T-n*a v))=n*n*(∑ v,a v*a v)-n*(T*T) := by
  classical
  calc
    _ = ∑ v, (T*T-(2*n*T)*a v+(n*n)*(a v*a v)) := by
      apply Finset.sum_congr rfl
      intro v _
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
        nsmul_eq_mul,card,←Finset.mul_sum,←Finset.mul_sum,total]
      ring

end Erdos77Greedy

#print axioms Erdos77Greedy.anchored_mean
#print axioms Erdos77Greedy.centered_bound
#print axioms Erdos77Greedy.center_sum
