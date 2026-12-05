import Mathlib.Tactic

namespace W68DefectOneParity

/-- The three simple squares of a complete graph on four vertices cannot
all have odd edge-sign sums. Signs are represented by integers. -/
theorem no_signed_tetrahedron (ab ac ad bc bd cd : ℤ)
    (s₁ : Odd (ab + bc + cd + ad)) (s₂ : Odd (ab + bd + cd + ac))
    (s₃ : Odd (ac + bc + bd + ad)) : False := by
  obtain ⟨i, hi⟩ := s₁
  obtain ⟨j, hj⟩ := s₂
  obtain ⟨k, hk⟩ := s₃
  have parity : 2 * (ab + ac + ad + bc + bd + cd) = 2 * (i + j + k) + 3 := by
    linarith only [hi, hj, hk]
  omega

/-- The nine forced quotient squares from the six-cycle neighborhood.
Each of the eighteen signs occurs exactly twice. -/
theorem no_signed_hexagon_pattern
    (av ax bx bv ay dy dv bz ez ev dw ew ab xy xz de wz wy : ℤ)
    (c₁ : Odd (av + ax + bx + bv)) (c₂ : Odd (av + ay + dy + dv))
    (c₃ : Odd (bv + bz + ez + ev)) (c₄ : Odd (dv + dw + ew + ev))
    (c₅ : Odd (ab + bx + xy + ay)) (c₆ : Odd (ab + bz + xz + ax))
    (c₇ : Odd (de + ez + wz + dw)) (c₈ : Odd (de + ew + wy + dy))
    (c₉ : Odd (xy + wy + wz + xz)) : False := by
  obtain ⟨i₁, h₁⟩ := c₁
  obtain ⟨i₂, h₂⟩ := c₂
  obtain ⟨i₃, h₃⟩ := c₃
  obtain ⟨i₄, h₄⟩ := c₄
  obtain ⟨i₅, h₅⟩ := c₅
  obtain ⟨i₆, h₆⟩ := c₆
  obtain ⟨i₇, h₇⟩ := c₇
  obtain ⟨i₈, h₈⟩ := c₈
  obtain ⟨i₉, h₉⟩ := c₉
  have parity : 2 * (av + ax + bx + bv + ay + dy + dv + bz + ez + ev +
      dw + ew + ab + xy + xz + de + wz + wy) =
      2 * (i₁ + i₂ + i₃ + i₄ + i₅ + i₆ + i₇ + i₈ + i₉) + 9 := by
    linarith only [h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉]
  omega

end W68DefectOneParity
