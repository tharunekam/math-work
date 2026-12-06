import Mathlib

namespace MathFleet.W104.AffinePlaneClosure

-- Core identity, stated with an explicit exponent-two additive hypothesis.
theorem cross_pair {K : Type*} [AddCommMonoid K]
    (h2 : ∀ z : K, z + z = 0) (a b c e : K)
    (h : a + b = c + e) : a + c = b + e := by
  calc
    a + c = (a + b) + (b + c) := by
      rw [add_assoc a b (b + c), ← add_assoc b b c, h2 b, zero_add]
    _ = (c + e) + (b + c) := by rw [h]
    _ = (c + c) + (b + e) := by ac_rfl
    _ = b + e := by rw [h2 c, zero_add]

theorem cross_pair_scaled {K : Type*} [Field K]
    (h2 : ∀ z : K, z + z = 0) (a b c e u : K)
    (h : a + b = c + e) : a / u + c / u = b / u + e / u := by
  calc
    a / u + c / u = (a + c) / u := (add_div a c u).symm
    _ = (b + e) / u := by rw [cross_pair h2 a b c e h]
    _ = b / u + e / u := add_div b e u

theorem cross_of_multiplicative {K : Type*} [Field K]
    (h2 : ∀ z : K, z + z = 0) (f : K → K)
    (hm : ∀ u v, f (u * v) = f u * f v)
    (x y z w u : K) (hu : u ≠ 0) (hfu : f u ≠ 0)
    (h : f x + f y = f z + f w) :
    f (x / u) + f (z / u) = f (y / u) + f (w / u) := by
  have hv (t : K) : f (t / u) = f t / f u := by
    apply (eq_div_iff hfu).2
    rw [← hm, div_mul_cancel₀ _ hu]
  simp only [hv]
  exact cross_pair_scaled h2 (f x) (f y) (f z) (f w) (f u) h

#print axioms cross_pair
#print axioms cross_pair_scaled
#print axioms cross_of_multiplicative

end MathFleet.W104.AffinePlaneClosure
