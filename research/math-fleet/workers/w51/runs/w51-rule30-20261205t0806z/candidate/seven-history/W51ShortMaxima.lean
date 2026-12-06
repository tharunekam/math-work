import W51ShortComplete
import W51ResetSmallMaxima

/-! The certified eighteen-cell deadline attains its first eight extrema. -/
namespace W51.ShortMaxima
open W51.ResetExtremalCost

theorem exact_eight : maximum 1=9 ∧ maximum 2=18 ∧ maximum 3=27 ∧ maximum 4=36 ∧
    maximum 5=44 ∧ maximum 6=53 ∧ maximum 7=62 ∧ maximum 8=70 :=
  ⟨first_three.1,first_three.2.1,first_three.2.2,W51.ResetSmallMaxima.four,
    W51.ResetSmallMaxima.five_through_eight W51.ShortComplete.law⟩

#print axioms exact_eight
end W51.ShortMaxima
