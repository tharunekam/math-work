import Mathlib

namespace Erdos132.CircumcenterReconstruction

/-- Equal squared distances give a linear equation in the center. -/
theorem bisector (x y a b c d : ℝ)
    (h : (x-a)^2+(y-b)^2 = (x-c)^2+(y-d)^2) :
    2*(c-a)*x + 2*(d-b)*y = c^2+d^2-a^2-b^2 := by
  linear_combination h

/-- Cramer's rule without any square-root or extension-field operation. -/
theorem coordinates (x y a b c d e f : ℝ)
    (h₁ : (x-a)^2+(y-b)^2 = (x-c)^2+(y-d)^2)
    (h₂ : (x-a)^2+(y-b)^2 = (x-e)^2+(y-f)^2)
    (det : (c-a)*(f-b)-(d-b)*(e-a) ≠ 0) :
    x = ((c^2+d^2-a^2-b^2)*(f-b)-(e^2+f^2-a^2-b^2)*(d-b)) /
        (2*((c-a)*(f-b)-(d-b)*(e-a))) ∧
    y = ((c-a)*(e^2+f^2-a^2-b^2)-(e-a)*(c^2+d^2-a^2-b^2)) /
        (2*((c-a)*(f-b)-(d-b)*(e-a))) := by
  have u := bisector x y a b c d h₁
  have v := bisector x y a b e f h₂
  have nz : 2*((c-a)*(f-b)-(d-b)*(e-a)) ≠ 0 := mul_ne_zero (by norm_num) det
  constructor
  · apply (eq_div_iff nz).2
    linear_combination (f-b)*u - (d-b)*v
  · apply (eq_div_iff nz).2
    linear_combination (c-a)*v - (e-a)*u

/-- A circumcenter of three noncollinear sites cannot introduce any new
coordinate field. The determinant condition is explicit; the geometric
noncollinearity bridge is a separate obligation. -/
theorem closed (K : Subfield ℝ) (x y a b c d e f : ℝ)
    (ha : a ∈ K) (hb : b ∈ K) (hc : c ∈ K) (hd : d ∈ K)
    (he : e ∈ K) (hf : f ∈ K)
    (h₁ : (x-a)^2+(y-b)^2 = (x-c)^2+(y-d)^2)
    (h₂ : (x-a)^2+(y-b)^2 = (x-e)^2+(y-f)^2)
    (det : (c-a)*(f-b)-(d-b)*(e-a) ≠ 0) :
    x ∈ K ∧ y ∈ K := by
  obtain ⟨hx,hy⟩ := coordinates x y a b c d e f h₁ h₂ det
  have two : (2 : ℝ) ∈ K := by
    simpa only [one_add_one_eq_two] using K.add_mem K.one_mem K.one_mem
  have p := K.sub_mem (K.sub_mem (K.add_mem (K.pow_mem hc 2) (K.pow_mem hd 2))
    (K.pow_mem ha 2)) (K.pow_mem hb 2)
  have q := K.sub_mem (K.sub_mem (K.add_mem (K.pow_mem he 2) (K.pow_mem hf 2))
    (K.pow_mem ha 2)) (K.pow_mem hb 2)
  have ca := K.sub_mem hc ha
  have db := K.sub_mem hd hb
  have ea := K.sub_mem he ha
  have fb := K.sub_mem hf hb
  have denom := K.mul_mem two (K.sub_mem (K.mul_mem ca fb) (K.mul_mem db ea))
  constructor
  · rw [hx]
    exact K.div_mem (K.sub_mem (K.mul_mem p fb) (K.mul_mem q db)) denom
  · rw [hy]
    exact K.div_mem (K.sub_mem (K.mul_mem ca q) (K.mul_mem ea p)) denom

/-- Two nonzero distinct displacements on the same circle from a fixed
site cannot be proportional. This removes the determinant assumption
from the coordinate reconstruction for three distinct sites. -/
theorem chord_det (u v s t X Y : ℝ)
    (hu : u ≠ 0 ∨ v ≠ 0) (hs : s ≠ 0 ∨ t ≠ 0)
    (distinct : s ≠ u ∨ t ≠ v)
    (h₁ : u^2+v^2 = 2*(u*X+v*Y))
    (h₂ : s^2+t^2 = 2*(s*X+t*Y)) :
    u*t-v*s ≠ 0 := by
  intro det
  have norm : u^2+v^2 ≠ 0 := by
    rcases hu with h|h
    · exact ne_of_gt (by nlinarith [sq_pos_of_ne_zero h, sq_nonneg v])
    · exact ne_of_gt (by nlinarith [sq_pos_of_ne_zero h, sq_nonneg u])
  have impossible (k : ℝ) (hk₁ : s=k*u) (hk₂ : t=k*v) : False := by
    have h : k*(k-1)*(u^2+v^2)=0 := by
      rw [hk₁,hk₂] at h₂
      linear_combination h₂-k*h₁
    have kz : k*(k-1)=0 := (mul_eq_zero.mp h).resolve_right norm
    rcases mul_eq_zero.mp kz with zero|one
    · have s0 : s=0 := by rw [hk₁,zero,zero_mul]
      have t0 : t=0 := by rw [hk₂,zero,zero_mul]
      exact hs.elim (fun h => h s0) (fun h => h t0)
    · have k1 : k=1 := sub_eq_zero.mp one
      have su : s=u := by rw [hk₁,k1,one_mul]
      have tv : t=v := by rw [hk₂,k1,one_mul]
      exact distinct.elim (fun h => h su) (fun h => h tv)
  by_cases hz : u=0
  · have hv : v≠0 := hu.resolve_left (fun hu0 => hu0 hz)
    have prod : v*s=0 := by rw [hz,zero_mul,zero_sub,neg_eq_zero] at det; exact det
    have s0 : s=0 := (mul_eq_zero.mp prod).resolve_left hv
    apply impossible (t/v)
    · rw [s0,hz,mul_zero]
    · field_simp [hv]
  · apply impossible (s/u)
    · field_simp [hz]
    · field_simp [hz] <;> nlinarith [det]

theorem distinct_determinant (x y a b c d e f : ℝ)
    (ac : c≠a ∨ d≠b) (ae : e≠a ∨ f≠b) (ce : e≠c ∨ f≠d)
    (h₁ : (x-a)^2+(y-b)^2 = (x-c)^2+(y-d)^2)
    (h₂ : (x-a)^2+(y-b)^2 = (x-e)^2+(y-f)^2) :
    (c-a)*(f-b)-(d-b)*(e-a) ≠ 0 := by
  apply chord_det (c-a) (d-b) (e-a) (f-b) (x-a) (y-b)
  · simpa only [sub_ne_zero] using ac
  · simpa only [sub_ne_zero] using ae
  · rcases ce with h|h
    · left
      intro eq
      apply h
      linarith
    · right
      intro eq
      apply h
      linarith
  · linear_combination -h₁
  · linear_combination -h₂

/-- Three distinct sites at the same distance suffice for field closure. -/
theorem closed_three (K : Subfield ℝ) (x y a b c d e f : ℝ)
    (ha : a ∈ K) (hb : b ∈ K) (hc : c ∈ K) (hd : d ∈ K)
    (he : e ∈ K) (hf : f ∈ K)
    (ac : c≠a ∨ d≠b) (ae : e≠a ∨ f≠b) (ce : e≠c ∨ f≠d)
    (h₁ : (x-a)^2+(y-b)^2 = (x-c)^2+(y-d)^2)
    (h₂ : (x-a)^2+(y-b)^2 = (x-e)^2+(y-f)^2) :
    x ∈ K ∧ y ∈ K :=
  closed K x y a b c d e f ha hb hc hd he hf h₁ h₂
    (distinct_determinant x y a b c d e f ac ae ce h₁ h₂)

end Erdos132.CircumcenterReconstruction
#print axioms Erdos132.CircumcenterReconstruction.bisector
#print axioms Erdos132.CircumcenterReconstruction.coordinates
#print axioms Erdos132.CircumcenterReconstruction.closed

#print axioms Erdos132.CircumcenterReconstruction.chord_det
#print axioms Erdos132.CircumcenterReconstruction.distinct_determinant
#print axioms Erdos132.CircumcenterReconstruction.closed_three
