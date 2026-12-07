module
prelude
public import Init
public import Init.Grind

@[expose] public section
namespace Erdos41.GreedyPairSlope

/-- The only possible nonzero balanced multiplicities of the two fresh slopes. -/
theorem only_zero (h a b : Int) (hh : 2 ≤ h) (lo : -h ≤ a) (hi : a ≤ h)
    (hz : (h - 1) * a + h * b = 0) :
    (a = 0 ∧ b = 0) ∨ (a = h ∧ b = 1-h) ∨ (a = -h ∧ b = h-1) := by
  have he : a = h * (a+b) := by
    rw [Int.mul_add]
    rw [Int.sub_mul, Int.one_mul] at hz
    omega
  have small : -1 ≤ a+b ∧ a+b ≤ 1 := by
    constructor
    · rcases Decidable.em (-1 ≤ a+b) with ok | hc
      · exact ok
      · have hle : a+b ≤ -2 := by omega
        have hm := Int.mul_le_mul_of_nonneg_left hle (show 0 ≤ h by omega)
        omega
    · rcases Decidable.em (a+b ≤ 1) with ok | hc
      · exact ok
      · have hle : 2 ≤ a+b := by omega
        have hm := Int.mul_le_mul_of_nonneg_left hle (show 0 ≤ h by omega)
        omega
  have cases3 : a+b = 0 ∨ a+b = 1 ∨ a+b = -1 := by omega
  rcases cases3 with c | c | c
  · rw [c, Int.mul_zero] at he
    exact Or.inl ⟨he, by omega⟩
  · rw [c, Int.mul_one] at he
    exact Or.inr (Or.inl ⟨he, by omega⟩)
  · rw [c] at he
    have neg : a = -h := by omega
    exact Or.inr (Or.inr ⟨neg, by omega⟩)

/-- In this balanced comparison, the one old site must equal the target. -/
theorem target_forced (h n u f : Int)
    (eq : h * (n+(h-1)*u) = (h-1)*(n+h*u)+f) : f = n := by
  grind

end Erdos41.GreedyPairSlope

#print axioms Erdos41.GreedyPairSlope.only_zero
#print axioms Erdos41.GreedyPairSlope.target_forced
