import Repeated41Tail1913
import Repeated41Tail1913ClosedLucas
import Repeated41Tail1523

namespace Repeated41Tail1913
open Repeated41TailPratt Repeated41Tail1913Structure

/-- Specialize the original 1523 theorem and discharge every old and new
row semantically from the same ordinary support and supplier closure. -/
theorem from_original {a : Nat} {ordinary : Nat → Prop} (L : Laws (a/2) ordinary)
    (ha : a % 4 = 2) (h20 : a % 20 ≠ 10)
    (h28 : a % 28 ≠ 14) (h64 : 64 ≤ a) (h3 : ¬ 3 ∣ a)
    (classes : ∀ d, d ∣ a/2 → d%8=1 ∨ d%8=3) :
    (∀ d, d ∣ a/2 → 2 ≤ d → 1913 ≤ d) ∧ 3826 ≤ a := by
  have earlier := Repeated41Tail1523.exponent_lower Repeated41Tail1913Primes.closedLucas ha h20 h28 h64 h3 classes
    (fun r hr => Repeated41Tail1913Structure.row_excludes L r hr)
  exact bounds L (by omega) earlier.1 classes

end Repeated41Tail1913
