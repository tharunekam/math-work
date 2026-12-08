import Mathlib

namespace E1052.SymbolicPairs

/-- The second symbolic prime in a two-generation chain gives an affine root relation. -/
theorem descendant_affine {j r q Q d : ℕ}
    (hjr : j * r = q + 1) (hdq : d * q = Q + 1) :
    (d * j) * r = Q + (d + 1) := by
  calc
    (d * j) * r = d * (j * r) := Nat.mul_assoc _ _ _
    _ = d * q + d := by rw [hjr]; ring
    _ = Q + (d + 1) := by rw [hdq]; omega

/-- An affine source relation places a possible divisor of a residual successor in a fixed factor. -/
theorem affine_successor_dvd {u r Q v a C s : ℕ}
    (hroot : u * r = Q + v) (hC : C = r ^ a * s) (hQ : Q ∣ s + 1) :
    Q ∣ u ^ a * C + v ^ a := by
  have hz : Nat.ModEq Q Q 0 := Nat.modEq_zero_iff_dvd.mpr (dvd_refl Q)
  have hbase : Nat.ModEq Q (u * r) v := by
    rw [hroot]
    calc
      Q + v ≡ 0 + v [MOD Q] := Nat.ModEq.add_right v hz
      _ = v := Nat.zero_add _
  have hlast : Q ∣ v ^ a * (s + 1) := by
    obtain ⟨k, hk⟩ := hQ
    refine ⟨v ^ a * k, ?_⟩
    rw [hk]
    ring
  apply Nat.modEq_zero_iff_dvd.mp
  rw [hC, ← Nat.mul_assoc, ← mul_pow]
  calc
    (u * r) ^ a * s + v ^ a ≡ v ^ a * s + v ^ a [MOD Q] :=
      Nat.ModEq.add_right (v ^ a) (Nat.ModEq.mul_right s (Nat.ModEq.pow a hbase))
    _ = v ^ a * (s + 1) := by ring
    _ ≡ 0 [MOD Q] := Nat.modEq_zero_iff_dvd.mpr hlast

/-- The difference of two evaluations exposes the coefficient used for binary Hensel lifting. -/
theorem quadratic_difference (b c x y : ℤ) :
    (b*x + c*x^2) - (b*y + c*y^2) = (x-y)*(b+c*(x+y)) := by ring

/-- An odd linear coefficient and even quadratic coefficient produce an odd difference quotient. -/
theorem odd_difference_quotient {b c x y : ℤ} (hb : Odd b) (hc : Even c) :
    Odd (b + c*(x+y)) := by
  obtain ⟨s,hs⟩ := hb
  obtain ⟨t,ht⟩ := hc
  refine ⟨s+t*(x+y), ?_⟩
  rw [hs,ht]
  ring

/-- With radix g^64 the six Montgomery squares from g^11 represent the inverse 3328th power. -/
theorem six_montgomery_squares {G : Type*} [CommGroup G] (g : G) :
    let step : G → G := fun x => x^2 / g^64
    step (step (step (step (step (step (g^11)))))) = (g^3328)⁻¹ := by
  dsimp only
  have step (e : ℤ) : (g ^ e) ^ 2 / g ^ (64 : ℕ) = g ^ (e+e-64) := by
    rw [pow_two, zpow_sub, zpow_add, div_eq_mul_inv] <;> norm_num
  have h0 : g ^ (11 : ℕ) = g ^ (11 : ℤ) := by norm_num
  rw [h0, step, step, step, step, step, step] <;> norm_num

end E1052.SymbolicPairs
