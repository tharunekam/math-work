import QuadFrequency
import QuadCharge

namespace Erdos132.QuadraticPalette
open Finset Erdos132.PlanarGram
open OMA.S_erdos_132 (pairMultiplicity)

theorem scaled_bound (A : Finset Plane) (d : K) (grade : checked d=true)
    (c r : ℝ) (cp : 0<c) (square : c^2*(2*r^2)=ev d)
    (realizes : ∀ x∈A, ∀ y∈A, x≠y →
      ∃ t∈palette, c^2*scaled x y=ev t) :
    (A.offDiag.filter (fun e => dist e.1 e.2=r)).card≤2*A.card :=
  scaled_bound_with A d (fun S pal => ordered_bound S pal d grade) c r cp square realizes

theorem partitioned {ι : Type*} (A : Finset Plane) (region : Plane→ι)
    (d : K) (grade : checked d=true) (c r : ℝ) (cp : 0<c)
    (square : c^2*(2*r^2)=ev d)
    (same : ∀ x∈A, ∀ y∈A, dist x y=r → region x=region y)
    (realizes : ∀ x∈A, ∀ y∈A, x≠y → region x=region y →
      ∃ t∈palette, c^2*scaled x y=ev t) :
    pairMultiplicity A r ≤ A.card :=
  partitioned_with A region d (fun S pal => ordered_bound S pal d grade) c r cp
    square same realizes

#print axioms scaled_bound
#print axioms partitioned
end Erdos132.QuadraticPalette
