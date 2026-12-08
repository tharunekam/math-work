import Mathlib

namespace Erdos77AffineOccupancy

/-- The pair count in a parallel class is smallest for balanced occupancies. -/
theorem balanced_lower {I : Type*} [Fintype I] (x : I → ℤ) (b t : ℤ)
    (total : ∑ i,x i=(Fintype.card I:ℤ)*b+t) :
    (Fintype.card I:ℤ)*b*(b-1)+2*b*t ≤ ∑ i,x i*(x i-1) := by
  have each (i : I) : 0≤(x i-b)*(x i-b-1) := by
    by_cases h : x i≤b
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    · exact mul_nonneg (by omega) (by omega)
  have he (i : I) : (x i-b)*(x i-b-1)=x i*(x i-1)-2*b*x i+(b*b+b) := by ring
  have h := Finset.sum_nonneg (s := (Finset.univ : Finset I)) fun i _ => each i
  simp_rw [he] at h
  simp [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,total] at h
  nlinarith

theorem balanced_attains {I : Type*} [Fintype I] (x : I → ℤ) (b t : ℤ)
    (total : ∑ i,x i=(Fintype.card I:ℤ)*b+t) (h : ∀ i,x i=b ∨ x i=b+1) :
    ∑ i,x i*(x i-1)=(Fintype.card I:ℤ)*b*(b-1)+2*b*t := by
  have he (i : I) : x i*(x i-1)=2*b*x i-(b*b+b) := by
    rcases h i with h'|h' <;> rw [h'] <;> ring
  simp_rw [he]
  simp [Finset.sum_sub_distrib,←Finset.mul_sum,total]
  <;> ring

theorem nonedge_direction_bound {I D : Type*} [Fintype I] [Fintype D]
    (x : D → I → ℤ) (b t : ℤ) (total : ∀ d,∑ i,x d i=(Fintype.card I:ℤ)*b+t) :
    (Fintype.card D:ℤ)*((Fintype.card I:ℤ)*b*(b-1)+2*b*t) ≤
      ∑ d,∑ i,x d i*(x d i-1) := by
  have hh := Finset.sum_le_sum (s := (Finset.univ : Finset D))
    (fun d _ => balanced_lower (x d) b t (total d))
  simpa using hh

theorem signed_profile (q b t : ℤ) :
    (q*b+t)*(q*b+t-1)-(q+1)*(q*b*(b-1)+2*b*t)
      = q*b*(q-b)+t*(t-1-2*b) := by ring

end Erdos77AffineOccupancy
#print axioms Erdos77AffineOccupancy.balanced_lower
#print axioms Erdos77AffineOccupancy.balanced_attains
#print axioms Erdos77AffineOccupancy.nonedge_direction_bound
#print axioms Erdos77AffineOccupancy.signed_profile
