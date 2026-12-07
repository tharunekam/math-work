import Mathlib

namespace W163.ProductThreshold

-- Candidate helpers, not kernel-verified in this runtime.
theorem product_inter_product {α β : Type*} [DecidableEq α] [DecidableEq β]
    (A A' : Finset α) (B B' : Finset β) :
    A.product B ∩ A'.product B' = (A ∩ A').product (B ∩ B') := by
  ext p
  simp only [Finset.mem_inter, Finset.mem_product]
  tauto

theorem product_overlap_card {α β : Type*} [DecidableEq α] [DecidableEq β]
    (A A' : Finset α) (B B' : Finset β) :
    (A.product B ∩ A'.product B').card = (A ∩ A').card * (B ∩ B').card := by
  rw [product_inter_product, Finset.card_product]

theorem cornerInterpolation (a b A B C X Y : ℝ)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hb : 0 ≤ b) (hb' : b ≤ 1)
    (hA : A ≤ X) (hB : B ≤ Y) (hC : A + B + C ≤ X + Y) :
    a*A + b*B + a*b*C ≤ a*X + b*Y := by
  have h1 := mul_le_mul_of_nonneg_left hA (mul_nonneg ha (sub_nonneg.mpr hb'))
  have h2 := mul_le_mul_of_nonneg_left hB (mul_nonneg (sub_nonneg.mpr ha') hb)
  have h3 := mul_le_mul_of_nonneg_left hC (mul_nonneg ha hb)
  calc
    a*A + b*B + a*b*C = a*(1-b)*A + (1-a)*b*B + a*b*(A+B+C) := by ring
    _ ≤ a*(1-b)*X + (1-a)*b*Y + a*b*(X+Y) := add_le_add (add_le_add h1 h2) h3
    _ = a*X + b*Y := by ring

#print axioms product_inter_product
#print axioms product_overlap_card
#print axioms cornerInterpolation
end W163.ProductThreshold
