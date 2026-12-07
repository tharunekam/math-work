import Mathlib

namespace Erdos132.PlasticRotation

open scoped ComplexConjugate

def P (t : ℂ) : ℂ := t^3 - t - 1
def Q (t : ℂ) : ℂ := 1 - t^2 - t^3
noncomputable def B (t : ℂ) : ℂ := P t / Q t

theorem bezout (t : ℂ) : -t * P t + (1-t) * Q t = 1 := by
  unfold P Q
  ring

theorem reciprocal {t : ℂ} (unit : t * conj t = 1) : Q t = t^3 * conj (P t) := by
  simp only [P,Q,map_sub,map_pow,map_one]
  linear_combination -( (t * conj t)^2 + t * conj t + 1 - t^2) * unit

theorem no_pole {t : ℂ} (unit : t * conj t = 1) : P t ≠ 0 ∧ Q t ≠ 0 := by
  have nt : t ≠ 0 := by intro e; rw [e,zero_mul] at unit; exact zero_ne_one unit
  have r := reciprocal unit
  have p : P t ≠ 0 := by
    intro z
    rw [z,map_zero,mul_zero] at r
    have h := bezout t
    rw [z,r,mul_zero,mul_zero,add_zero] at h
    exact zero_ne_one h
  refine ⟨p,?_⟩
  rw [r]
  exact mul_ne_zero (pow_ne_zero 3 nt) (by simpa using p)

theorem circle_image {t : ℂ} (unit : t * conj t = 1) : B t * conj (B t) = 1 := by
  have n := no_pole unit
  have nq : conj (Q t) ≠ 0 := by simpa using n.2
  have nt : (t*conj t)^3=1 := by rw [unit,one_pow]
  have eq : Q t * conj (Q t) = P t * conj (P t) := by
    rw [reciprocal unit,map_mul,map_pow]
    simp only [Complex.conj_conj]
    calc
      _ = (t*conj t)^3 * (P t*conj (P t)) := by ring
      _ = _ := by rw [nt,one_mul]
  unfold B
  rw [map_div₀]
  field_simp [n.2,nq] <;> linear_combination -eq

theorem anchor : B 1 = 1 := by norm_num [B,P,Q]

/-- P and its reciprocal polynomial are units of the ambient integral subring. -/
theorem inverse_membership {R : Subring ℂ} {t : ℂ} (unit : t * conj t = 1)
    (ht : t ∈ R) (hb : B t ∈ R) (hbi : (B t)⁻¹ ∈ R) :
    (P t)⁻¹ ∈ R ∧ (Q t)⁻¹ ∈ R := by
  obtain ⟨np,nq⟩ := no_pole unit
  have u : (P t)⁻¹ = (1-t)*(B t)⁻¹-t := by
    unfold B
    field_simp [np,nq] <;> linear_combination -(bezout t)
  have v : (Q t)⁻¹ = (1-t)-t*(B t) := by
    unfold B
    field_simp [np,nq] <;> linear_combination -(bezout t)
  rw [u,v]
  exact ⟨R.sub_mem (R.mul_mem (R.sub_mem R.one_mem ht) hbi) ht,
    R.sub_mem (R.sub_mem R.one_mem ht) (R.mul_mem ht hb)⟩

#print axioms bezout
#print axioms reciprocal
#print axioms no_pole
#print axioms circle_image
#print axioms anchor
#print axioms inverse_membership

end Erdos132.PlasticRotation
