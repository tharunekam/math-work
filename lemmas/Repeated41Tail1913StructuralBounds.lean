import Repeated41Tail1913Original
import Repeated41Tail1913Classes

namespace Repeated41Tail1913
open Repeated41TailRows Repeated41Tail1913Structure

/-- On the repeated-41 branch, the scalar modular restrictions and the
ordinary supplier laws force the full 3826 lower bound. -/
theorem structural_bounds {a : Nat} {ordinary : Nat → Prop} (L : Laws (a/2) ordinary)
    (ha : a%4=2) (h20 : a%20≠10) (h28 : a%28≠14) (h64 : 64≤a) (h3 : ¬3∣a) :
    (∀ d, d∣a/2 → 2≤d → 1913≤d) ∧ 3826≤a :=
  from_original L ha h20 h28 h64 h3 (fun _ hd => classes_of_laws L ha h20 hd)

end Repeated41Tail1913
