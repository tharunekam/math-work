import Mathlib

/-! Conditional counting and graph lemmas, not a kernel proof of the physical census. -/
namespace MO364725.Resume.EighteenCubic

theorem surplus_cap (a c s : ℕ) (_total : a+c+s = 18)
    (_left : 2*s ≤ a) (_right : 2*s ≤ c) (_pos : 0 < s) :
    1 ≤ s ∧ s ≤ 3 := by omega

theorem surplus_one_small_side (a c : ℕ) (_total : a+c+1 = 18)
    (_left : 8 ≤ a) (_right : 8 ≤ c) : a = 8 ∨ c = 8 := by omega

theorem remaining_profiles (u v : ℕ) (_sum : 2*u+3*v = 18) :
    (u = 9 ∧ v = 0) ∨ (u = 6 ∧ v = 2) ∨
    (u = 3 ∧ v = 4) ∨ (u = 0 ∧ v = 6) := by omega

theorem eight_label_edge_saturation (l h : ℕ)
    (_low : 24 ≤ l) (_high : 12 ≤ h) (_total : l+h = 36) :
    l = 24 ∧ h = 12 := by omega

theorem low_block_sizes (a b : ℕ) (_total : a+b = 6)
    (_left : 3 ≤ a) (_right : 3 ≤ b) : a = 3 ∧ b = 3 := by omega

theorem closed_neighborhood_eq_of_adjacent {V : Type*}
    (adj : V → V → Prop) (symm : ∀ a b, adj a b → adj b a)
    (x y : V) (hxy : adj x y)
    (cx : ∀ a b, adj x a → adj x b → a ≠ b → adj a b)
    (cy : ∀ a b, adj y a → adj y b → a ≠ b → adj a b) :
    ∀ z, (z = x ∨ adj x z) ↔ (z = y ∨ adj y z) := by
  classical
  intro z
  have hyx := symm x y hxy
  constructor
  · rintro (rfl | hx)
    · exact Or.inr hyx
    · by_cases hz : z = y
      · exact Or.inl hz
      · exact Or.inr (cx y z hxy hx (Ne.symm hz))
  · rintro (rfl | hy)
    · exact Or.inr hxy
    · by_cases hz : z = x
      · exact Or.inl hz
      · exact Or.inr (cy x z hyx hy (Ne.symm hz))

end MO364725.Resume.EighteenCubic
