import AllLines

namespace W9061577.LocalLines

/-- Two positive gcds reduce the entire family of original square-pyramidal
congruences to two finite tests on the single polynomial `t^3 - t`. -/
theorem two_moduli_iff (n A B u v : ℤ) (hM : 0 < Int.gcd u v)
    (hD : 0 < Int.gcd (u+v) (A+B+1)) :
    allCongruences n A B u v ↔
      (∃ t : ℤ, (Int.gcd u v : ℤ) ∣ t^3-t-baseTarget n A B) ∧
      (∃ t : ℤ, (Int.gcd (u+v) (A+B+1) : ℤ) ∣ t^3-t-24*n) := by
  constructor
  · intro h
    exact ⟨(necessary n A B u v h _ hM).1 (Int.gcd_dvd_left ..) (Int.gcd_dvd_right ..),
      (necessary n A B u v h _ hD).2 (Int.gcd_dvd_left ..) (Int.gcd_dvd_right ..)⟩
  · rintro ⟨⟨t,ht⟩,⟨s,hs⟩⟩
    apply from_tests
    intro p _
    constructor
    · intro hu hv
      exact ⟨t,dvd_trans (Int.dvd_coe_gcd hu hv) ht⟩
    · intro hsum hoff
      exact ⟨s,dvd_trans (Int.dvd_coe_gcd hsum hoff) hs⟩

/-- A primitive parametrization leaves a single finite target-dependent test. -/
theorem primitive_line_iff (n A B u v : ℤ) (hM : Int.gcd u v = 1)
    (hD : 0 < Int.gcd (u+v) (A+B+1)) :
    allCongruences n A B u v ↔
      ∃ t : ℤ, (Int.gcd (u+v) (A+B+1) : ℤ) ∣ t^3-t-24*n := by
  have hpos : 0 < Int.gcd u v := by omega
  rw [two_moduli_iff n A B u v hpos hD, hM]
  simp

private theorem no_root_five : ¬∃ t : ℤ, (5:ℤ) ∣ t^3-t-24*8782 := by
  rintro ⟨t,ht⟩
  have bad : ∀ z : ZMod 5, z^3-z-24*8782 ≠ 0 := by decide
  apply bad (t:ZMod 5)
  rw [show (24 : ZMod 5)*8782=210768 by decide]
  simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mpr ht

/-- For the actual target the second gcd is allowed to vanish. In that case
the signed midpoint is identically zero, and reduction at five rejects it. -/
theorem target_two_moduli_iff (A B u v : ℤ) (hM : 0 < Int.gcd u v) :
    allCongruences 8782 A B u v ↔
      (∃ t : ℤ, (Int.gcd u v : ℤ) ∣ t^3-t-baseTarget 8782 A B) ∧
      (∃ t : ℤ, (Int.gcd (u+v) (A+B+1) : ℤ) ∣ t^3-t-24*8782) := by
  by_cases hD : 0 < Int.gcd (u+v) (A+B+1)
  · exact two_moduli_iff 8782 A B u v hM hD
  have hzero : Int.gcd (u+v) (A+B+1) = 0 := by omega
  obtain ⟨hsum,hoff⟩ := Int.gcd_eq_zero_iff.mp hzero
  constructor
  · intro h
    exact False.elim (no_root_five ((necessary 8782 A B u v h 5 (by decide)).2
      (by rw [hsum]; exact dvd_zero _) (by rw [hoff]; exact dvd_zero _)))
  · rintro ⟨_,t,ht⟩
    rw [hzero] at ht
    exact False.elim (no_root_five ⟨t,dvd_trans (by exact dvd_zero (5:ℤ)) ht⟩)

end W9061577.LocalLines
