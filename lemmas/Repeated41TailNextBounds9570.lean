import Repeated41TailNext9570
import Repeated41Tail1913StructuralBounds

namespace Repeated41TailNext9570
open Repeated41Tail1913Structure

/-- On the repeated-41 branch every nontrivial divisor of the odd half-exponent
is at least 1931 and the full exponent is at least 3862. -/
theorem structural_bounds {a : Nat} {ordinary : Nat → Prop} (L : Laws (a/2) ordinary)
    (ha : a%4=2) (h20 : a%20≠10) (h28 : a%28≠14) (h64 : 64≤a) (h3 : ¬3∣a) :
    (∀ d, d∣a/2 → 2≤d → 1931≤d) ∧ 3862≤a := by
  have earlier := Repeated41Tail1913.structural_bounds L ha h20 h28 h64 h3
  have after := raise_to_1931 L earlier.1 (fun _ hd => Repeated41Tail1913.classes_of_laws L ha h20 hd)
  refine ⟨after, ?_⟩
  have h := after (a/2) (Nat.dvd_refl _) (by omega)
  omega

end Repeated41TailNext9570

#print axioms Repeated41TailNext9570.structural_bounds
