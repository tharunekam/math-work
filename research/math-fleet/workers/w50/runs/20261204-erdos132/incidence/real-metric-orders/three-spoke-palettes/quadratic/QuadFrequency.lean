import QuadAbstract
import QuadFinite
import QuadCoverage

namespace Erdos132.QuadraticPalette
open Finset Erdos132.PlanarGram
open OMA.S_erdos_132 (pairMultiplicity)

theorem ordered_bound (A : Finset Plane) (values : HasPalette A) (d : K)
    (grade : checked d=true) :
    (A.offDiag.filter (fun e => scaled e.1 e.2=ev d)).card ≤ 2*A.card :=
  ordered_bound_with A values d (budget_of_search grade)

theorem frequency (A : Finset Plane) (values : HasPalette A) (d : K)
    (grade : checked d=true) (r : ℝ) (hr : 2*r^2=ev d) :
    pairMultiplicity A r ≤ A.card :=
  frequency_with A values d (budget_of_search grade) r hr

theorem quadratic_extremes (A : Finset Plane)
    (values : ∀ x∈A, ∀ y∈A, x≠y →
      2*(dist x y)^2∈([2-Real.sqrt 3,1,2,2+Real.sqrt 3,6] : List ℝ)) :
    pairMultiplicity A (Real.sqrt ((2-Real.sqrt 3)/2)) ≤ A.card ∧
    pairMultiplicity A (Real.sqrt ((2+Real.sqrt 3)/2)) ≤ A.card :=
  extremes_with A (budget_of_search low_checked) (budget_of_search high_checked) values

#print axioms ordered_bound
#print axioms frequency
#print axioms quadratic_extremes
end Erdos132.QuadraticPalette
