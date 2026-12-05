
namespace Fleet661

/-- The numerical far-pair bound: a selected mass of actual ordered pairs,
a tag-multiplicity cap and a norm-representation cap bound the palette. -/
theorem far_pair_palette_algebra
    (P H R M K : ℝ) (hpos : 0 < H * R * M)
    (h : P ≤ K * (H * R * M)) :
    P / (H * R * M) ≤ K := by
  exact (div_le_iff₀ hpos).2 h

/-- A separated-point packing cap can be clipped to a linear function
of the squared radius-to-spacing ratio. -/
theorem far_pair_packing_square_cap (x : ℝ) :
    (1 + x)^2 ≤ 2 + 2*x^2 := by
  nlinarith [sq_nonneg (x-1)]

end Fleet661
