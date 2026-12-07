import Init

namespace A087597.Prefix

private theorem consecutive_product_mono (a b : Int) (ha : 0 ≤ a) (hab : a ≤ b) :
    a * (a + 1) ≤ b * (b + 1) := by
  have h := Int.mul_nonneg (show 0 ≤ b - a by omega) (show 0 ≤ b + a + 1 by omega)
  grind

/-- Doubled triangular numbers avoid division. For decimal extensions take
    2*r = 10^s, so the appended interval has width (2*r)^2. -/
def admitsExtension (n r : Int) : Prop :=
  ∃ m : Int, 0 ≤ m ∧
    (2*r)^2 * n * (n+1) ≤ m*(m+1) ∧
    m*(m+1) < (2*r)^2 * n * (n+1) + 2*(2*r)^2

theorem exact_gap (n r : Int) (hn : 0 ≤ n) (hr : 0 < r) :
    admitsExtension n r ↔ 2*n+1 < 7*r := by
  let m₀ := r*(2*n+1)
  have hm₀ : 0 < m₀ := Int.mul_pos hr (by omega)
  have high : m₀*(m₀+1) = (2*r)^2*n*(n+1) + r*(r+(2*n+1)) := by
    dsimp [m₀]
    grind
  have low : (m₀-1)*m₀ = (2*r)^2*n*(n+1) + r*(r-(2*n+1)) := by
    dsimp [m₀]
    grind
  constructor
  · rintro ⟨m, hm, hl, hu⟩
    by_cases h : 2*n+1 < 7*r
    · exact h
    exfalso
    have front : 0 ≤ r*((2*n+1)-7*r) :=
      Int.mul_nonneg (by omega) (by omega)
    have back : 0 < r*((2*n+1)-r) := Int.mul_pos hr (by omega)
    by_cases cut : m < m₀
    · have step := consecutive_product_mono m (m₀-1) hm (by omega)
      grind
    · have step := consecutive_product_mono m₀ m (by omega) (by omega)
      grind
  · intro h
    refine ⟨m₀, by omega, ?_, ?_⟩
    · have inc := Int.mul_nonneg (show 0 ≤ r by omega) (show 0 ≤ r+(2*n+1) by omega)
      omega
    · have headroom := Int.mul_pos hr (show 0 < 7*r-(2*n+1) by omega)
      grind

#print axioms exact_gap
end A087597.Prefix

