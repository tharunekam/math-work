import Mathlib

namespace W9061577.Plus263Prime47

abbrev K := ZMod 47

def form (a b c d e s t : K) : K :=
  a*s^4 + b*s^3*t + c*s^2*t^2 + d*s*t^3 + e*t^4

theorem units_and_generators :
    (5:K)^14=27 ∧ (5:K)^24=42 ∧ (5:K)^34=34 ∧ (5:K)^42=37 ∧
    (5:K)^23 = -1 ∧ (5:K)^2 ≠ 1 ∧ (14*19-11*1 : ZMod 23) ≠ 0 := by
  decide +kernel

theorem three_embeddings :
    (27:K)^3*34 = 24^6 ∧ (42:K)^3*37 = 37^6 ∧
    (23:K)^3*9 = 44*25^6 ∧ (25:K)^3*10 = 43*22^6 := by
  decide +kernel

theorem exclude4 : ∀ s t : K, form 38 3 21 21 23 s t = 1 →
    ((9*s-25*t)^3*(9*s-30*t))^2 ≠ (44*(9*s-41*t)^6)^2 := by
  unfold form
  decide +kernel

theorem exclude9 : ∀ s t : K, form 8 14 45 32 24 s t = 1 →
    ((39*s-27*t)^3*(39*s-23*t))^2 ≠ (43*(39*s-46*t)^6)^2 := by
  unfold form
  decide +kernel

end W9061577.Plus263Prime47
