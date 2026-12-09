import Mathlib

namespace Erdos552

theorem norm_three_residue_pair (a b q : ℤ)
    (ha : 0 ≤ a ∧ a < 3) (hb : 0 ≤ b ∧ b < 3)
    (h : a^2 - 2*b^2 = 3*q) : a = 0 ∧ b = 0 := by
  obtain ⟨ha0, ha3⟩ := ha
  obtain ⟨hb0, hb3⟩ := hb
  have ha' : a = 0 ∨ a = 1 ∨ a = 2 := by omega
  have hb' : b = 0 ∨ b = 1 ∨ b = 2 := by omega
  rcases ha' with rfl | rfl | rfl <;> rcases hb' with rfl | rfl | rfl <;>
    norm_num at h ⊢ <;> omega

theorem norm_three_residue_square (a q : ℤ)
    (ha : 0 ≤ a ∧ a < 3) (h : a^2 = 3*q) : a = 0 := by
  obtain ⟨ha0, ha3⟩ := ha
  have ha' : a = 0 ∨ a = 1 ∨ a = 2 := by omega
  rcases ha' with rfl | rfl | rfl <;> norm_num at h ⊢ <;> omega

theorem norm_three_descent (x y z : ℤ)
    (h : x^2 + 3*y^2 = 2*z^2) : 3 ∣ x ∧ 3 ∣ y ∧ 3 ∣ z := by
  let u := x / 3
  let v := z / 3
  let a := x % 3
  let b := z % 3
  have hx : x = 3*u + a := by dsimp [u, a]; omega
  have hz : z = 3*v + b := by dsimp [v, b]; omega
  have ha : 0 ≤ a ∧ a < 3 := by dsimp [a]; omega
  have hb : 0 ≤ b ∧ b < 3 := by dsimp [b]; omega
  have h' : (3*u+a)^2 + 3*y^2 = 2*(3*v+b)^2 := by
    rw [← hx, ← hz]
    exact h
  have hq : a^2 - 2*b^2 = 3*(6*v^2+4*v*b-3*u^2-2*u*a-y^2) := by
    linear_combination h'
  obtain ⟨ha0, hb0⟩ := norm_three_residue_pair a b _ ha hb hq
  rw [ha0, hb0] at h'
  have hy2 : y^2 = 3*(2*v^2-u^2) := by nlinarith only [h']
  let w := y / 3
  let c := y % 3
  have hy : y = 3*w+c := by dsimp [w, c]; omega
  have hc : 0 ≤ c ∧ c < 3 := by dsimp [c]; omega
  have hy' : (3*w+c)^2 = 3*(2*v^2-u^2) := by rw [← hy]; exact hy2
  have hcr : c^2 = 3*(2*v^2-u^2-3*w^2-2*w*c) := by linear_combination hy'
  have hc0 := norm_three_residue_square c _ hc hcr
  exact ⟨⟨u, by omega⟩, ⟨w, by omega⟩, ⟨v, by omega⟩⟩

theorem norm_plane_square (a d x y z : ℚ)
    (hn : ∀ t : ℚ, t^2 ≠ a)
    (h₁ : x^2 + d*y^2 = a) (h₂ : y*(x+z) = 0) :
    z = -x ∧ a = x^2 + d*y^2 := by
  have hy : y ≠ 0 := by
    intro h
    apply hn x
    simpa [h] using h₁
  have hz := (mul_eq_zero.mp h₂).resolve_left hy
  exact ⟨by linarith, h₁.symm⟩

theorem norm_product_identity (d x y u v : ℚ) :
    (x^2-d*y^2)*(u^2-d*v^2) = (x*u+d*y*v)^2-d*(x*v+y*u)^2 := by
  ring

#print axioms Erdos552.norm_three_residue_pair
#print axioms Erdos552.norm_three_residue_square
#print axioms Erdos552.norm_three_descent
#print axioms Erdos552.norm_plane_square
#print axioms Erdos552.norm_product_identity

end Erdos552
