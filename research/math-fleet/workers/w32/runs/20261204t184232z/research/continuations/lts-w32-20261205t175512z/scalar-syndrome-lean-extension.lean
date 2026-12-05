import Mathlib

namespace Fleet661

/-- At a nonzero common split residue, equality of norms determines the conjugate residue. -/
theorem split_norm_conjugate_cancel {F : Type*} [Field F]
    (x y u v r d : F) (hr : r ^ 2 = -1)
    (hxy : x + r*y = d) (huv : u + r*v = d) (hd : d ≠ 0)
    (hn : x^2+y^2 = u^2+v^2) :
    x-r*y = u-r*v := by
  have h1 : (x+r*y)*(x-r*y) = x^2+y^2 := by
    calc
      _ = x^2-r^2*y^2 := by ring
      _ = _ := by rw [hr]; ring
  have h2 : (u+r*v)*(u-r*v) = u^2+v^2 := by
    calc
      _ = u^2-r^2*v^2 := by ring
      _ = _ := by rw [hr]; ring
  rw [hxy] at h1
  rw [huv] at h2
  exact mul_left_cancel₀ hd (h1.trans (hn.trans h2.symm))

/-- Equal split and conjugate residues determine both coordinates in odd characteristic. -/
theorem split_two_residues_injective {F : Type*} [Field F]
    (x y u v r : F) (h2 : (2 : F) ≠ 0) (hr : r ≠ 0)
    (hplus : x+r*y = u+r*v) (hminus : x-r*y = u-r*v) :
    x = u ∧ y = v := by
  have hx : (2 : F)*x = 2*u := by linear_combination hplus + hminus
  have hy : (2 : F)*(r*y) = 2*(r*v) := by linear_combination hplus - hminus
  exact ⟨mul_left_cancel₀ h2 hx, mul_left_cancel₀ hr (mul_left_cancel₀ h2 hy)⟩

/-- Both coordinates divisible by p imply squared norm divisible by p squared. -/
theorem square_divisor_from_coordinate_witnesses (p x y a b : ℤ)
    (hx : x = p*a) (hy : y = p*b) :
    p^2 ∣ x^2+y^2 := by
  refine ⟨a^2+b^2, ?_⟩
  rw [hx, hy]
  ring

end Fleet661
