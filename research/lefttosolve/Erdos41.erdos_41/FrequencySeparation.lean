module

public import Init

/-!
# Separation of the frequencies in a sparse digit product

Read the restricted positions in decreasing order.  Each triple consists of
one radix (the power of the base between consecutive positions), together with
the two signed coefficients chosen at that position.  The last radix accounts
for the gap to denominator one.  The difference of the characters is integral
exactly when the full denominator divides its numerator.
-/

@[expose] public section
namespace Erdos41.DigitOmissions

abbrev FrequencyDigit := Int × Int × Int

/-- Product of the successive denominator ratios. -/
def denominator : List FrequencyDigit → Int
  | [] => 1
  | d :: ds => d.1 * denominator ds

/-- Little-endian numerator of the difference of two characters. -/
def difference : List FrequencyDigit → Int
  | [] => 0
  | d :: ds => (d.2.1 - d.2.2) + d.1 * difference ds

/-- Two choices that give the same character agree at every selected position,
provided each coefficient difference has magnitude below its own radix. -/
theorem equal_coefficients_of_congruent (ds : List FrequencyDigit)
    (small : ∀ d ∈ ds, (d.2.1 - d.2.2).natAbs < d.1.natAbs)
    (congruent : denominator ds ∣ difference ds) :
    ∀ d ∈ ds, d.2.1 = d.2.2 := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    have hd := small d (by simp)
    have hn : d.1 ≠ 0 := by
      intro hz
      rw [hz] at hd
      exact (Nat.not_lt_zero _) hd
    change d.1 * denominator ds ∣ (d.2.1 - d.2.2) + d.1 * difference ds at congruent
    have hrad := Int.dvd_trans (Int.dvd_mul_right d.1 (denominator ds)) congruent
    have hzero := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (Int.dvd_add_self_mul.mp hrad) hd
    rw [hzero, Int.zero_add] at congruent
    have htail := ih (fun x hx => small x (by simp [hx]))
      ((Int.mul_dvd_mul_iff_left hn).mp congruent)
    intro x hx
    cases List.mem_cons.mp hx with
    | inl he => subst x; omega
    | inr h => exact htail x h

end Erdos41.DigitOmissions

#print axioms Erdos41.DigitOmissions.equal_coefficients_of_congruent
