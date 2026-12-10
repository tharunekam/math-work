import Mathlib.Tactic

namespace Fleet661

/-- If a transported parallelogram side vanishes, the two matching residue
equations force both reduced multipliers to vanish at the omitted prime. -/
theorem normRectangle_zero_side_common_factor {K : Type*} [Field K]
    (a b c d e f : K) (ha : a ≠ 0) (hb : b ≠ 0)
    (hc : c = 0) (hd : d = 0)
    (h1 : f*a = e*c) (h2 : f*d = e*b) : e = 0 ∧ f = 0 := by
  have hf : f*a = 0 := by simpa [hc] using h1
  have he : e*b = 0 := by simpa [hd] using h2.symm
  exact ⟨(mul_eq_zero.mp he).resolve_right hb, (mul_eq_zero.mp hf).resolve_right ha⟩

end Fleet661
