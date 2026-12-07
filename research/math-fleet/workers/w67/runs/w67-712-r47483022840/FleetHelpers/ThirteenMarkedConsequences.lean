import Init.Omega

namespace ThirteenMarkedConsequences

theorem ordinary_at_eleven_holes
    (e h : Int) (hsmall : h ≤ 11) (upper : e ≤ 174) (signed : e-h ≤ 160)
    (h171 : e=171 → h=11 → False) (h172 : e=172 → 13≤h)
    (h173 : e=173 → 15≤h) (h174 : e=174 → 18≤h) : e ≤ 170 := by
  by_cases a : e=174
  · have := h174 a
    omega
  by_cases b : e=173
  · have := h173 b
    omega
  by_cases c : e=172
  · have := h172 c
    omega
  by_cases d : e=171
  · have h0 : h=11 := by omega
    exact False.elim (h171 d h0)
  omega

theorem joint_upper
    (e h : Int) (upper : e ≤ 174) (signed : e-h ≤ 160)
    (h171 : e=171 → h=11 → False) (h172 : e=172 → 13≤h)
    (h173 : e=173 → 15≤h) (h174 : e=174 → 18≤h) : 3*e-2*h ≤ 490 := by
  by_cases a : e=174
  · have := h174 a
    omega
  by_cases b : e=173
  · have := h173 b
    omega
  by_cases c : e=172
  · have := h172 c
    omega
  by_cases d : e=171
  · by_cases t : h=11
    · exact False.elim (h171 d t)
    · omega
  omega

end ThirteenMarkedConsequences
