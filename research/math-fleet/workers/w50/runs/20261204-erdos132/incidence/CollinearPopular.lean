import Mathlib.Tactic

namespace Erdos132.CollinearPopular

/-- The double-counted line, cross and exterior budget after multiplying by two. -/
theorem aggregate {m k f : ℤ}
    (line cross exterior : ℤ)
    (frequency : 2*f*(m+k+1)≤line+cross+exterior)
    (line_bound : line≤2*m*f-f*(f+1))
    (cross_bound : cross≤4*k*f) (outer_bound : exterior≤k*(k-1)) :
    f*(f+3-2*k)≤k*(k-1) := by linarith

theorem small_line {f k : ℤ} (positive : 0≤f) (few : f<k) (two : 2≤k) :
    f*(f+3-2*k)≤k*(k-1) := by
  have diff : f+3-2*k≤0 := by omega
  have h := mul_nonpos_of_nonneg_of_nonpos positive diff
  have rhs := mul_nonneg (show 0≤k by omega) (show 0≤k-1 by omega)
  exact h.trans rhs

theorem no_popular_one {f k : ℤ} (nonneg : 0≤f) (hk : k=0 ∨ k=1)
    (bound : f*(f+3-2*k)≤k*(k-1)) : f=0 := by
  rcases hk with rfl|rfl <;> nlinarith [sq_nonneg f]

theorem two_exterior_numeric {f : ℤ} (bound : f*(f+3-2*2)≤2*(2-1)) : f≤2 := by
  by_contra! h
  have hf : 0≤f-3 := by omega
  nlinarith [mul_nonneg hf hf]

/-- The two unit line contacts force horizontal gap one. -/
theorem unit_chord {d : ℤ} (pos : 0<d) (short : (d:ℝ)^2<4) : d=1 := by
  by_contra ne
  have h : 2≤d := by omega
  have hh : (2:ℝ)≤d := by exact_mod_cast h
  nlinarith [mul_nonneg (sub_nonneg.mpr hh) (show 0≤(d:ℝ)+2 by linarith)]

theorem no_integer_chord_thirteen (d : ℤ) : d^2≠13 := by
  intro h
  have : -4<d ∧ d<4 := by
    constructor
    · by_contra! e
      nlinarith [mul_nonneg (show 0≤-d-4 by omega) (show 0≤-d+4 by omega)]
    · by_contra! e
      nlinarith [mul_nonneg (show 0≤d-4 by omega) (show 0≤d+4 by omega)]
  obtain ⟨lo,hi⟩ := this
  interval_cases d <;> norm_num at h

end Erdos132.CollinearPopular

#print axioms Erdos132.CollinearPopular.aggregate
#print axioms Erdos132.CollinearPopular.small_line
#print axioms Erdos132.CollinearPopular.no_popular_one
#print axioms Erdos132.CollinearPopular.two_exterior_numeric
#print axioms Erdos132.CollinearPopular.unit_chord
#print axioms Erdos132.CollinearPopular.no_integer_chord_thirteen
