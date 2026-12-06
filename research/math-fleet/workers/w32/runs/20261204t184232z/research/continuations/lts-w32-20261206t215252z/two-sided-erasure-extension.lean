import FormalConjectures.ErdosProblems.«661»

namespace Fleet661

theorem erased_slot_zero_left {R : Type*} [CommRing R]
    (a b x y u v : R) (ha : a = 0) (h : u = 0 ∨ v = 0) :
    (a*x-b*u)*(a*y-b*v) = 0 := by
  rcases h with h | h
  · simp [ha, h]
  · simp [ha, h]

theorem erased_slot_zero_right {R : Type*} [CommRing R]
    (a b x y u v : R) (hb : b = 0) (h : x = 0 ∨ y = 0) :
    (a*x-b*u)*(a*y-b*v) = 0 := by
  rcases h with h | h
  · simp [hb, h]
  · simp [hb, h]

theorem erased_opposite_unit_slot_nonzero {R : Type*} [CommRing R] [Nontrivial R]
    (a b x v : R) (ha : IsUnit a) (hb : IsUnit b)
    (hx : IsUnit x) (hv : IsUnit v) :
    (a*x-b*0)*(a*0-b*v) ≠ 0 := by
  simp only [mul_zero, sub_zero, zero_sub, mul_neg]
  exact neg_ne_zero.mpr (((ha.mul hx).mul (hb.mul hv)).ne_zero)

theorem erased_single_global_budget (o u v : ℕ)
    (ho : o ≤ 1) (huv : u + v ≤ 1) :
    (if o = 1 then 2 else 1 + 2*u + v) ≤ 3 := by
  split <;> omega

end Fleet661
