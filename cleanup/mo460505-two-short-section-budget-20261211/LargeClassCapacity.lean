import Mathlib

namespace MO460505.LargeClassCapacity

/-- Two large planes cannot share more than one neither-labelled chart. -/
theorem overlap_budget (E U u v o a b : ℤ)
    (he : 1 ≤ E ∧ E ≤ 2) (hu : U ≤ E+3)
    (ho : o ≤ 1) (ha : a ≤ E) (hb : b ≤ E)
    (hunion : u+v-o ≤ U) (h1 : 5 ≤ u+a) (h2 : 5 ≤ v+b) :
    E=2 ∧ U=5 ∧ u=3 ∧ v=3 ∧ o=1 ∧ a=2 ∧ b=2 := by
  omega

/-- A single quadruple leaves at most five or six triples. -/
theorem large_class_pair_bounds (n1 n2 n3 D : ℤ)
    (h1 : 0 ≤ n1) (h2 : 0 ≤ n2) (h3 : 0 ≤ n3)
    (ht : 4+n1+2*n2+3*n3=45) (hd : D=6+n2+3*n3) :
    (n3≤5 → D≤34) ∧ (n3≤6 → D≤35) := by
  constructor <;> intro h <;> omega

/-- Saturation would contradict the sharpened mass-nine defect count. -/
theorem q86_no_saturation (U X b L : ℤ)
    (hu : U≤4) (hb : b≤3) (hl : 0≤L)
    (hdef : 3*U+2*X≤22)
    (hrigid : U=4 → b=2 ∧ X≤4) :
    180+L ≠ 123+9*U+3*X+3*b := by
  intro hm
  have hU : U=4 := by omega
  obtain ⟨hb', hx⟩ := hrigid hU
  omega

/-- Non-saturation and 45 indexed hosts exclude the value 44. -/
theorem q86_no_quadruple_bound (n1 n2 n3 D : ℤ)
    (h1 : 0≤n1) (h2 : 0≤n2) (h3 : 0≤n3)
    (ht : n1+2*n2+3*n3=45) (hd : D=n2+3*n3)
    (hn : D≠45) : D≤43 := by
  omega

/-- The saturated q=87 moment forces one line-pair of triple classes. -/
theorem q87_saturation_structure (U X L : ℤ)
    (hu : U≤7) (hx : 0≤X) (hl : 0≤L)
    (hdef : 3*U+2*X≤21)
    (h5 : U≠5) (h6 : U≠6)
    (hm : 180+L=126+9*U+3*X) :
    U=7 ∧ X=0 ∧ L=9 := by
  omega

end MO460505.LargeClassCapacity

#print axioms MO460505.LargeClassCapacity.overlap_budget
#print axioms MO460505.LargeClassCapacity.large_class_pair_bounds
#print axioms MO460505.LargeClassCapacity.q86_no_saturation
#print axioms MO460505.LargeClassCapacity.q86_no_quadruple_bound
#print axioms MO460505.LargeClassCapacity.q87_saturation_structure
