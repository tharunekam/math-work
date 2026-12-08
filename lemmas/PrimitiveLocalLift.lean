import Init

/-! Lifting local square and binary-norm congruences by one base-q digit.
The correction is explicit. The variable u is an inverse to 2*x modulo q. -/

namespace SunPrimitiveLocalLift

private theorem emod_eq_of_dvd_sub {a b q : Int} (h : q ∣ a - b) :
    a % q = b % q :=
  Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.dvd_iff_emod_eq_zero.mp h)

/-- Changing x by j*q^(i+1) changes its square by 2*x*j*q^(i+1)
modulo q^(i+2). Indexing by i+1 includes every positive precision. -/
theorem square_digit (q x j : Int) (i : Nat) :
    (x + j * q^(i+1))^2 % q^(i+2) =
      (x^2 + 2*x*j*q^(i+1)) % q^(i+2) := by
  apply emod_eq_of_dvd_sub
  refine ⟨j^2 * q^i, ?_⟩
  simp only [Int.pow_succ]
  grind

/-- If the current norm misses the target by r*q^(i+1), add u*r*q^(i+1)
to the coordinate with invertible derivative. The new error is a multiple
of q^(i+2), and the other coordinate stays fixed. -/
theorem lift_one_digit (q x y target u r : Int) (i : Nat)
    (hinverse : q ∣ 2*x*u - 1)
    (herror : target - (x^2 + y^2) = q^(i+1) * r) :
    q^(i+2) ∣ target - ((x + u*r*q^(i+1))^2 + y^2) := by
  obtain ⟨v, hv⟩ := hinverse
  refine ⟨-r*v - (u*r)^2*q^i, ?_⟩
  simp only [Int.pow_succ] at herror ⊢
  grind

/-- Lift a single binary-norm solution modulo q to arbitrary positive
precision. The lifted coordinate retains its original residue modulo q. -/
theorem lift_binary_norm (q x y target u : Int)
    (hinverse : q ∣ 2*x*u - 1)
    (hroot : q ∣ target - (x^2 + y^2)) (i : Nat) :
    ∃ z : Int, q ∣ z - x ∧ q^(i+1) ∣ target - (z^2 + y^2) := by
  induction i with
  | zero =>
    exact ⟨x, by simp, by simpa [Int.pow_succ] using hroot⟩
  | succ i ih =>
    obtain ⟨z, ⟨b, hb⟩, ⟨r, hr⟩⟩ := ih
    obtain ⟨v, hv⟩ := hinverse
    have hunit : q ∣ 2*z*u - 1 := by
      refine ⟨v + 2*b*u, ?_⟩
      grind
    refine ⟨z + u*r*q^(i+1), ⟨b + u*r*q^i, ?_⟩, ?_⟩
    · simp only [Int.pow_succ]
      grind
    · exact lift_one_digit q z y target u r i hunit hr

/-- The 5-adic condition in the primitive Sun construction has a square
root at all precisions. This includes target = 25^k - 9 for positive k. -/
theorem square_root_at_five (target : Int) (h : 5 ∣ target - 1) (i : Nat) :
    ∃ z : Int, z % 5 = 1 ∧ z^2 % (5 : Int)^(i+1) = target % (5 : Int)^(i+1) := by
  have base : (5 : Int) ∣ target - ((1 : Int)^2 + 0^2) := by simpa using h
  obtain ⟨z, hz, hn⟩ := lift_binary_norm 5 1 0 target 3 (by decide) base i
  refine ⟨z, ?_, ?_⟩
  · exact emod_eq_of_dvd_sub hz
  · simpa using (emod_eq_of_dvd_sub hn).symm

/-- For every positive selector depth k+1, choose the second free
coordinate so that 9+z² equals 25^(k+1) modulo the *next* power of 5.
This imposes valuation exactly 2(k+1) in the CRT construction. -/
theorem construction_at_five (k : Nat) :
    ∃ z : Int, z % 5 = 1 ∧
      (9 + z^2) % (5 : Int)^(2*(k+1)+1) =
        (25 : Int)^(k+1) % (5 : Int)^(2*(k+1)+1) := by
  have base : (5 : Int) ∣ (25 : Int)^(k+1) - 9 - ((1 : Int)^2 + 0^2) := by
    refine ⟨5*(25 : Int)^k - 2, ?_⟩
    simp only [Int.pow_succ]
    grind
  obtain ⟨z, hz, ⟨b, hb⟩⟩ :=
    lift_binary_norm 5 1 0 ((25 : Int)^(k+1) - 9) 3 (by decide) base (2*(k+1))
  refine ⟨z, emod_eq_of_dvd_sub hz, emod_eq_of_dvd_sub ⟨-b, ?_⟩⟩
  grind

end SunPrimitiveLocalLift

#print axioms SunPrimitiveLocalLift.square_digit
#print axioms SunPrimitiveLocalLift.lift_one_digit
#print axioms SunPrimitiveLocalLift.lift_binary_norm
#print axioms SunPrimitiveLocalLift.square_root_at_five
#print axioms SunPrimitiveLocalLift.construction_at_five
