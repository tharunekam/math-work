import Mathlib

namespace Erdos132.AngularLens

def fits (w : ℂ) : Prop := 1≤‖1+w‖ ∧ ‖w‖≤‖1+w‖

theorem plus_norm (w : ℂ) : ‖1+w‖^2=1+2*w.re+‖w‖^2 := by
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.one_re,
    Complex.one_im,zero_add]
  ring

theorem pair {w : ℂ} (p : fits w) (n : fits (-w)) :
    |2*w.re|≤1 ∧ |2*w.re|≤‖w‖^2 := by
  have pos1 := p.1
  have pos2 := p.2
  have neg1 := n.1
  have neg2 := n.2
  have a : (1:ℝ)^2≤‖1+w‖^2 := pow_le_pow_left₀ (by norm_num) pos1 2
  have b : ‖w‖^2≤‖1+w‖^2 := pow_le_pow_left₀ (norm_nonneg _) pos2 2
  have c : (1:ℝ)^2≤‖1+(-w)‖^2 := pow_le_pow_left₀ (by norm_num) neg1 2
  have d : ‖-w‖^2≤‖1+(-w)‖^2 := pow_le_pow_left₀ (norm_nonneg _) neg2 2
  rw [plus_norm] at a b c d
  simp only [Complex.neg_re,norm_neg] at c d
  constructor <;> apply abs_le.mpr <;> constructor <;> nlinarith

theorem quarter {v : ℂ} (nz : v≠0) : ¬(fits v ∧ fits (-v) ∧ fits (Complex.I*v) ∧ fits (-(Complex.I*v))) := by
  rintro ⟨a,b,c,d⟩
  obtain ⟨xr,xn⟩ := pair a b
  obtain ⟨yr,yn⟩ := pair c d
  have ir : (Complex.I*v).re= -v.im := by simp [Complex.mul_re]
  have iu : ‖Complex.I*v‖=‖v‖ := by simp [norm_mul]
  rw [ir] at yr
  rw [ir,iu] at yn
  have xs : |2*v.re| * |2*v.re|≤1*‖v‖^2 := mul_le_mul xr xn (abs_nonneg _) (by norm_num)
  have ys : |2*(-v.im)| * |2*(-v.im)|≤1*‖v‖^2 := mul_le_mul yr yn (abs_nonneg _) (by norm_num)
  have rex : |2*v.re| * |2*v.re|=(2*v.re)^2 := by rw [←pow_two,sq_abs]
  have iex : |2*(-v.im)| * |2*(-v.im)|=(2*(-v.im))^2 := by rw [←pow_two,sq_abs]
  rw [rex] at xs
  rw [iex] at ys
  have positive := norm_pos_iff.mpr nz
  have decomp : ‖v‖^2=v.re*v.re+v.im*v.im := by rw [Complex.sq_norm,Complex.normSq_apply]
  nlinarith [sq_pos_of_pos positive]

#print axioms plus_norm
#print axioms pair
#print axioms quarter

end Erdos132.AngularLens
