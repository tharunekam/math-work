import Mathlib

namespace E138Regularity.Higher
open Finset
open scoped BigOperators

/-- A walk inside the original additivity set transports its entire signed
sum of increments, even when its length is much larger than the radius. -/
theorem transport_confined_additive_walk {G H:Type*} [AddCommGroup G] [AddCommGroup H]
    (D:Set G) (g:G→H) (hadd:∀ x∈D,∀ y∈D,x+y∈D→g (x+y)=g x+g y)
    (node step:ℕ→G) (N:ℕ)
    (keep:∀ j≤N,node j∈D) (steps:∀ j<N,step j∈D)
    (edge:∀ j<N,node j+step j=node (j+1)) :
    g (node N)=g (node 0)+∑ j∈range N,g (step j) := by
  induction N with
  | zero=>simp
  | succ N ih=>
    have prev := ih (fun j hj=>keep j (by omega)) (fun j hj=>steps j (by omega))
      (fun j hj=>edge j (by omega))
    have e:=edge N (by omega)
    have h:=hadd (node N) (keep N (by omega)) (step N) (steps N (by omega))
      (by rw [e];exact keep (N+1) (by omega))
    rw [e,prev] at h
    rw [Finset.sum_range_succ]
    simpa only [add_assoc] using h

/-- Clearing the integer minors produces a denominator coprime to p. A
confined-walk relation therefore puts the original output in the span of
the chosen lift-basis outputs, with no division in the cyclic input group. -/
theorem span_of_unit_confined_relation {K E I:Type*} [Field K] [AddCommGroup E] [Module K E]
    [Fintype I] (b:I→E) (v:E) (m:K) (hm:m≠0) (coeff:I→K)
    (balanced:m • v=∑ i,coeff i • b i) : v∈Submodule.span K (Set.range b) := by
  let W:=Submodule.span K (Set.range b)
  have hb (i:I):b i∈W := Submodule.subset_span ⟨i,rfl⟩
  have full:m • v∈W := by
    rw [balanced]
    exact W.sum_mem (fun i _=>W.smul_mem _ (hb i))
  have h:=W.smul_mem m⁻¹ full
  simpa [smul_smul,hm] using h

/-- If counts of every step type stay within one of the proportional progress,
the partial coordinate sum is bounded by the sum of the component radii.
The comparison applies to a real coordinate of every signed lift vector. -/
theorem bounded_proportional_prefix {I:Type*} [Fintype I]
    (v count total:I→ℝ) (t R:ℝ)
    (balanced:∑ i,total i*v i=0)
    (round:∀ i,|count i-t*total i|≤1) (small:∀ i,|v i|≤R) :
    |∑ i,count i*v i|≤(Fintype.card I:ℝ)*R := by
  classical
  have eq:(∑ i,(count i-t*total i)*v i)=∑ i,count i*v i := by
    simp_rw [sub_mul,mul_assoc t]
    rw [Finset.sum_sub_distrib,←Finset.mul_sum,balanced,mul_zero,sub_zero]
  rw [←eq]
  calc
    _ ≤ ∑ i,|(count i-t*total i)*v i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i:I,R := Finset.sum_le_sum (fun i _=>by
      rw [abs_mul]
      simpa using mul_le_mul (round i) (small i) (abs_nonneg _) zero_le_one)
    _ = _ := by simp [nsmul_eq_mul]

end E138Regularity.Higher