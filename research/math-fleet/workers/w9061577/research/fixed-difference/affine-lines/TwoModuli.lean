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

end W9061577.LocalLines
