import C0
import C1
import C2
import C3
import RectangleProof

namespace SunA154258.HardRectangle
theorem prime_0 : C0.p.Prime := prime_of_squares (k := 369) C0.prime_shape.1 C0.prime_shape.2 C0.size_bound C0.repeated_squaring

theorem exact_49_even : boundedRep C0.n 49 ∧ ¬boundedRep C0.n 48 := by
  constructor
  · refine ⟨C0.p,3,49,prime_0,?_,by decide,by decide,by decide,by decide,?_,?_⟩
    · decide +kernel
    · simp only [← fastFib_eq]; decide +kernel
    · simpa only [fastFib_eq] using C0.winning_shift
  · exact exclude_covered C0.finite_cover

#print axioms exact_49_even

theorem prime_1 : C1.p.Prime := prime_of_squares (k := 386) C1.prime_shape.1 C1.prime_shape.2 C1.size_bound C1.repeated_squaring

theorem exact_49_odd : boundedRep C1.n 49 ∧ ¬boundedRep C1.n 48 := by
  constructor
  · refine ⟨C1.p,2,49,prime_1,?_,by decide,by decide,by decide,by decide,?_,?_⟩
    · decide +kernel
    · simp only [← fastFib_eq]; decide +kernel
    · simpa only [fastFib_eq] using C1.winning_shift
  · exact exclude_covered C1.finite_cover

#print axioms exact_49_odd

theorem prime_2 : C2.p.Prime := prime_of_squares (k := 667) C2.prime_shape.1 C2.prime_shape.2 C2.size_bound C2.repeated_squaring

theorem exact_73_even : boundedRep C2.n 73 ∧ ¬boundedRep C2.n 72 := by
  constructor
  · refine ⟨C2.p,3,73,prime_2,?_,by decide,by decide,by decide,by decide,?_,?_⟩
    · decide +kernel
    · simp only [← fastFib_eq]; decide +kernel
    · simpa only [fastFib_eq] using C2.winning_shift
  · exact exclude_covered C2.finite_cover

#print axioms exact_73_even

theorem prime_3 : C3.p.Prime := prime_of_squares (k := 623) C3.prime_shape.1 C3.prime_shape.2 C3.size_bound C3.repeated_squaring

theorem exact_73_odd : boundedRep C3.n 73 ∧ ¬boundedRep C3.n 72 := by
  constructor
  · refine ⟨C3.p,2,73,prime_3,?_,by decide,by decide,by decide,by decide,?_,?_⟩
    · decide +kernel
    · simp only [← fastFib_eq]; decide +kernel
    · simpa only [fastFib_eq] using C3.winning_shift
  · exact exclude_covered C3.finite_cover

#print axioms exact_73_odd

end SunA154258.HardRectangle
