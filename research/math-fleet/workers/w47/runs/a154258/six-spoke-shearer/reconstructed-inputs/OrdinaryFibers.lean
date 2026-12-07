import Mathlib

namespace A154258.OrdinaryFibers

/-- The map x ↦ x - 1/x is injective on the roots of unity of odd order
in a field of characteristic different from two. -/
theorem sub_inv_injective_on_odd_roots {K : Type*} [Field K] {m : ℕ}
    (odd : Odd m) (minus_ne : (-1 : K) ≠ 1) {x y : K} (hx0 : x ≠ 0) (hy0 : y ≠ 0)
    (hx : x ^ m = 1) (hy : y ^ m = 1) (value : x - x⁻¹ = y - y⁻¹) : x = y := by
  have prod_zero : (x-y)*(x*y+1) = 0 := by
    calc
      _ = ((x-x⁻¹) - (y-y⁻¹))*(x*y) := by
        field_simp [hx0, hy0] <;> ring
      _ = 0 := by rw [value, sub_self, zero_mul]
  rcases mul_eq_zero.mp prod_zero with eq | neg
  · exact sub_eq_zero.mp eq
  · have xy : x*y = -1 := by linear_combination neg
    have contradiction : (-1 : K) ^ m = 1 := by rw [← xy, mul_pow, hx, hy, one_mul]
    rw [odd.neg_one_pow] at contradiction
    exact (minus_ne contradiction).elim

/-- Equality of two ordinary Binet numerators recovers their entire exponent
modulo the odd order of the generating unit. -/
theorem ordinary_trace_modEq {K : Type*} [Field K] (g : Kˣ)
    (odd : Odd (orderOf g)) (minus_ne : (-1 : K) ≠ 1) {a b : ℕ}
    (value : (g : K)^a - ((g : K)^a)⁻¹ = (g : K)^b - ((g : K)^b)⁻¹) :
    a ≡ b [MOD orderOf g] := by
  have base : (g : K) ^ orderOf g = 1 := by
    simpa using congrArg (fun u : Kˣ => (u : K)) (pow_orderOf_eq_one g)
  have period (k : ℕ) : ((g : K)^k) ^ orderOf g = 1 := by
    calc
      _ = ((g : K) ^ orderOf g)^k := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
      _ = 1 := by rw [base, one_pow]
  have eq := sub_inv_injective_on_odd_roots odd minus_ne
    (pow_ne_zero a g.ne_zero) (pow_ne_zero b g.ne_zero) (period a) (period b) value
  have ueq : g^a = g^b := by
    apply Units.ext
    simpa using eq
  exact pow_eq_pow_iff_modEq.mp ueq

/-- Ordinary values indexed below the exact period are distinct. A nonzero
denominator in the Binet expression preserves this injectivity. -/
theorem normalized_ordinary_injective {K : Type*} [Field K] (g : Kˣ)
    (odd : Odd (orderOf g)) (minus_ne : (-1 : K) ≠ 1) (scale : K) (hs : scale ≠ 0) :
    Function.Injective (fun a : Fin (orderOf g) =>
      ((g : K) ^ (a : ℕ) - ((g : K) ^ (a : ℕ))⁻¹) / scale) := by
  intro a b eq
  have cancel : (g : K)^(a : ℕ) - ((g : K)^(a : ℕ))⁻¹ =
      (g : K)^(b : ℕ) - ((g : K)^(b : ℕ))⁻¹ := by
    simpa [hs] using congrArg (fun z : K => z * scale) eq
  have h := ordinary_trace_modEq g odd minus_ne cancel
  apply Fin.ext
  change (a : ℕ) % orderOf g = (b : ℕ) % orderOf g at h
  simpa only [Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt] using h

end A154258.OrdinaryFibers
