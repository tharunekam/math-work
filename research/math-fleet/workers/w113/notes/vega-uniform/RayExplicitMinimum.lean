prelude
import C00PrimitiveGuard

namespace VegaRayPolicies.ExplicitMinimum
open VegaC00Primitive

/-- The physical weights at t = 26/41, with common denominator 82. -/
def capacity (i : Nat) : Nat := Nat.add 4 (Nat.mul 6 (capacity0 i))

/-- One half of the original weighted Vega graph, in the original flat vertex order. -/
def numerator : Nat → Nat
  | 0 => 10
  | 1 => 4
  | 4 => 4
  | 6 => 10
  | 7 => 1
  | 9 => 4
  | 10 => 4
  | 11 => 4
  | _ => 0

noncomputable def unordered (x : Nat → Nat) : Nat :=
  tabulateSum 13 (fun i => tabulateSum 13 (fun j =>
    choose (both (Nat.ble (Nat.succ i) j) (edge i j)) (Nat.mul (x i) (x j))))

theorem normalized_capacity : Eq (tabulateSum 13 capacity) 82 := rfl
theorem fits_all_vertices : Eq (every 13 (fun i => Nat.ble (numerator i) (capacity i))) true := rfl
theorem exact_half_mass : Eq (tabulateSum 13 numerator) 41 := rfl
theorem original_unordered_numerator : Eq (unordered numerator) 82 := rfl

end VegaRayPolicies.ExplicitMinimum
#print axioms VegaRayPolicies.ExplicitMinimum.normalized_capacity
#print axioms VegaRayPolicies.ExplicitMinimum.fits_all_vertices
#print axioms VegaRayPolicies.ExplicitMinimum.exact_half_mass
#print axioms VegaRayPolicies.ExplicitMinimum.original_unordered_numerator
