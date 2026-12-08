import Mathlib

namespace E1052.PairedMontgomery

/-- The scanner starts with 2048 and divides by the radix 2^64 after each square.
Writing the update in a group also covers the units of a composite residue ring. -/
def scanPower {G : Type*} [Group G] (a : G) : ℕ → G
  | 0 => a ^ (11 : ℤ)
  | n + 1 => let x := scanPower a n; x * x / a ^ (64 : ℤ)

theorem radix_step {G : Type*} [Group G] (a : G) (e : ℤ) :
    a ^ e * a ^ e / a ^ (64 : ℤ) = a ^ (e+e-64) := by
  rw [zpow_sub, zpow_add, div_eq_mul_inv]

theorem six_squares {G : Type*} [Group G] (a : G) :
    scanPower a 6 = a ^ (-3328 : ℤ) := by
  have step (n : ℕ) (e : ℤ) (h : scanPower a n = a ^ e) :
      scanPower a (n+1) = a ^ (e+e-64) := by
    change scanPower a n * scanPower a n / a ^ (64 : ℤ) = _
    rw [h, radix_step]
  have h0 : scanPower a 0 = a ^ (11 : ℤ) := rfl
  have h1 : scanPower a 1 = a ^ (-42 : ℤ) := step 0 11 h0
  have h2 : scanPower a 2 = a ^ (-148 : ℤ) := step 1 (-42) h1
  have h3 : scanPower a 3 = a ^ (-360 : ℤ) := step 2 (-148) h2
  have h4 : scanPower a 4 = a ^ (-784 : ℤ) := step 3 (-360) h3
  have h5 : scanPower a 5 = a ^ (-1632 : ℤ) := step 4 (-784) h4
  exact step 5 (-1632) h5

/-- In particular the test for minus one is equivalent to the forward power
test, since minus one is its own inverse. -/
theorem six_squares_involution {G : Type*} [Group G] (a m : G)
    (hm : m*m = 1) : scanPower a 6 = m ↔ a ^ (3328 : ℤ) = m := by
  have hi : m⁻¹ = m := by
    calc
      m⁻¹ = m⁻¹*(m*m) := by rw [hm, mul_one]
      _ = m := by rw [← mul_assoc, inv_mul_cancel, one_mul]
  rw [six_squares, zpow_neg]
  constructor
  · intro h
    have hh := congrArg (fun x : G => x⁻¹) h
    simpa only [inv_inv, hi] using hh
  · intro h
    rw [h, hi]

/-- Taking X=2^256 gives six unbroken 256-bit blocks, with a final low bit,
in the exact pre-division input used by the native checker. -/
theorem sparse_cyclotomic_identity (x : ℤ) :
    (x+1)*(1+(x-1)*(x+x^3+x^5+x^7+x^9+x^11)) = x^13+1 := by
  ring

/-- The two small divisions used to form the native 48-limb cofactor are exact. -/
theorem source_division_exact :
    (2^256+1)*13313*39937*((2^3328+1)/((2^256+1)*13313*39937) : ℕ) =
      2^3328+1 := by
  decide +kernel

end E1052.PairedMontgomery
