import Mathlib

namespace Erdos552

/-- A private row with degree one more than the size of the marked set:
internal marked neighbors and excess multi - neighbors must be paid for
by uncovered neighbors. -/
theorem cover_private_budget (s t p m z E : ℤ)
    (hdeg : p + m + z = s)
    (hwalk : t + p + m + E ≤ s) :
    t + E ≤ z := by omega

/-- A small integer weighted capacity implies the exact count bound. -/
theorem cover_weighted_budget (s h C R : ℤ)
    (hh : 0 ≤ h) (hC : 0 ≤ C) (hs : (h + 1) * C < s)
    (hcap : (s - C) * R ≤ h * s) :
    R ≤ h := by
  by_contra! hbad
  have hr : h + 1 ≤ R := by omega
  have hcc : C ≤ (h + 1) * C := by
    nlinarith [mul_nonneg hh hC]
  have hsc : 0 ≤ s - C := by linarith
  have hmul := mul_le_mul_of_nonneg_left hr hsc
  nlinarith only [hmul,hcap,hs]

/-- Three large marked neighborhoods with pairwise intersection at most
one cannot fit in the marked set. -/
theorem cover_three_heavy (s h a b c : ℤ)
    (hs : 6 * h + 2 < s)
    (ha : s + 2 - 2 * h ≤ 2 * a) (hb : s + 2 - 2 * h ≤ 2 * b)
    (hc : s + 2 - 2 * h ≤ 2 * c) (hu : a + b + c ≤ s + 3) :
    False := by omega

/-- Order lies in one of two short one - sided bands, depending on the
presence of a single heavy multi - neighbor. -/
theorem cover_order_bands (s g h E N b : ℤ)
    (hE : 0 ≤ E ∧ E ≤ h)
    (hb : b = 0 ∨ (1 ≤ b ∧ b ≤ 2 * h))
    (hN : (b = 0 ∧ N = s * (g + 1) + h - E) ∨
          (1 ≤ b ∧ N = s * g + h + b - E)) :
    (s * (g + 1) ≤ N ∧ N ≤ s * (g + 1) + h) ∨
    (s * g + 1 ≤ N ∧ N ≤ s * g + 3 * h) := by
  rcases hN with ⟨hb0,hn⟩ | ⟨hb1,hn⟩
  · left
    omega
  · right
    rcases hb with hb0 | hb2
    · omega
    · omega

/-- A lower - degree exceptional class at this boundary cannot have gap
greater than one, even allowing bounded holes. -/
theorem cover_lower_degree_gap (s g h E L : ℤ)
    (hs : h + 1 < s) (hh : 0 ≤ h) (hE : 0 ≤ E) (hL : 0 ≤ L)
    (hledger : L = (s - 1) * (g - s) + h - E) :
    s ≤ g := by
  by_contra! hbad
  have hs0 : 0 ≤ s - 1 := by omega
  have hgs : g - s ≤ -1 := by omega
  have hm := mul_le_mul_of_nonneg_left hgs hs0
  nlinarith only [hs,hE,hL,hledger,hm]

end Erdos552

#print axioms Erdos552.cover_private_budget
#print axioms Erdos552.cover_weighted_budget
#print axioms Erdos552.cover_three_heavy
#print axioms Erdos552.cover_order_bands
#print axioms Erdos552.cover_lower_degree_gap
