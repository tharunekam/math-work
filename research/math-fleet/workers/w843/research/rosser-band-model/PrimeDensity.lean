import PrimeBandCover
import MixedBounds

namespace Fleet687.Rosser.HornerBound

noncomputable abbrev realQ (b x : ℕ) : ℝ := remaining primeWeight (highPrimes b x)
noncomputable def side (stop : Bool) (b x : ℕ) : ℝ :=
  truncated stop (levelGate 1229) (primeCharge b x) primeWeight (highPrimes b x) false 0

/-- The concrete 25-bit cell budgets certify the useful positive mass of
the retained alternating divisor sums themselves. -/
theorem actual_truncation_bounds {b : ℕ} (large : 2500≤b) (x : ℕ)
    (numbers : Horner.roots 1229 511 3 25 = (30358820,25214538)) :
    realQ b x*(1-30358820/33554432:ℝ) ≤ side false b x ∧
      side true b x ≤ realQ b x*(1+25214538/33554432:ℝ) := by
  let ps := highPrimes b x
  let c := primeCharge b x
  have positive := remaining_positive primeWeight (fun p => (primeWeight_bounds p).2) ps
  obtain ⟨e0,e1⟩ := actual_prime_band_errors large x numbers
  have lower := (div_le_iff₀ positive).mp e0
  have upper := (div_le_iff₀ positive).mp e1
  have left := truncated_add_boundary false (levelGate 1229) c primeWeight ps false 0
  have right := truncated_add_boundary true (levelGate 1229) c primeWeight ps false 0
  simp at left right
  change remaining primeWeight ps * (1-30358820/33554432) ≤
    truncated false (levelGate 1229) c primeWeight ps false 0 ∧
    truncated true (levelGate 1229) c primeWeight ps false 0 ≤ remaining primeWeight ps*(1+25214538/33554432)
  constructor <;> linarith

/-- Combining the exact high-prime divisor sums with any low-prime
upper and lower approximations that have relative width at most 1/32
retains at least 1/32 of the full product. -/
theorem actual_mixed_density {b : ℕ} (large : 2500≤b) (x : ℕ)
    (numbers : Horner.roots 1229 511 3 25 = (30358820,25214538))
    {l u : ℝ} (up : 0≤u) (hlu : l≤u) (gap : u-l≤u/32) :
    realQ b x*u/32 ≤ side false b x*u-side true b x*(u-l) := by
  have positive := (remaining_positive primeWeight (fun p => (primeWeight_bounds p).2) (highPrimes b x)).le
  change 0≤realQ b x at positive
  obtain ⟨lower,upper⟩ := actual_truncation_bounds large x numbers
  have allowance : (1:ℝ)/32 ≤ (1-30358820/33554432)-(1+25214538/33554432)/32 := by norm_num
  have first := mul_le_mul_of_nonneg_left allowance (mul_nonneg positive up)
  have loss := (mul_le_mul_of_nonneg_right upper (sub_nonneg.mpr hlu)).trans
    (mul_le_mul_of_nonneg_left gap (mul_nonneg positive (by norm_num)))
  have gain := mul_le_mul_of_nonneg_right lower up
  linarith only [first,loss,gain]

end Fleet687.Rosser.HornerBound

#print axioms Fleet687.Rosser.HornerBound.actual_truncation_bounds
#print axioms Fleet687.Rosser.HornerBound.actual_mixed_density
