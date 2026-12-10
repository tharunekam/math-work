namespace Fleet661

/-- Complementary pairs of four imaginary components give opposite imaginary sums. -/
theorem complementReflection_pair_norm (r a b c d x y : ℤ)
    (h : a+b+c+d=0) :
    (x*r-y*(a+b))^2+(x*(a+b)+y*r)^2 =
      (x*r-y*(c+d))^2+(x*(c+d)+y*r)^2 := by
  have hh : c+d = -(a+b) := by omega
  rw [hh]
  ring

/-- On a common affine line in normalized coordinates, an equal norm has
only the identical or reflected imaginary coordinate. -/
theorem complementReflection_norm_fiber (x y z : ℚ)
    (h : x^2+y^2=x^2+z^2) : y=z ∨ y= -z := by
  have hh : (y-z)*(y+z)=0 := by nlinarith
  rcases mul_eq_zero.mp hh with h₁ | h₂
  · left
    linarith
  · right
    linarith

/-- A nonzero imaginary buffer offset obstructs distinct complementary sums. -/
theorem complementReflection_buffer_offset (s t : ℚ)
    (h : (s+t)^2=(s-t)^2) : s=0 ∨ t=0 := by
  have hh : s*t=0 := by nlinarith
  exact mul_eq_zero.mp hh

/-- Four-slot local residue pattern: three ordinary slots and one selected
slot, in odd characteristic. -/
theorem complementReflection_local_signs {K : Type*} [Field K] (r : K)
    (hr : r ≠ 0) (h2 : (2 : K) ≠ 0) :
    r-r=0 ∧ r+r ≠ 0 ∧ r-(-(3*r)) ≠ 0 ∧
      r+(-(3*r))= -(r+r) := by
  have hrr : r+r ≠ 0 := by
    rw [← two_mul]
    exact mul_ne_zero h2 hr
  have h4 : r-(-(3*r))=(2 : K)*((2 : K)*r) := by ring
  refine ⟨sub_self r, hrr, ?_, ?_⟩
  · rw [h4]
    exact mul_ne_zero h2 (mul_ne_zero h2 hr)
  · ring

/-- The three buffer profile residues 4u,u,0 are disjoint in characteristic
different from two and three. -/
theorem complementReflection_buffer_residues {K : Type*} [Field K] (u : K)
    (hu : u ≠ 0) (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) :
    (4*u ≠ 0) ∧ (u ≠ 0) ∧ (4*u ≠ u) := by
  have h4 : (4 : K) = 2*2 := by norm_num
  refine ⟨mul_ne_zero ?_ hu, hu, ?_⟩
  · rw [h4]
    exact mul_ne_zero h2 h2
  · intro h
    have hh : (3 : K)*u=0 := by
      calc
        (3 : K)*u = 4*u-u := by ring
        _ = 0 := sub_eq_zero.mpr h
    exact (mul_ne_zero h3 hu) hh

end Fleet661
