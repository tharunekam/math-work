prelude
import lemmas.SunInertCompanion
import lemmas.SunInertOffsetArithmetic

/-! A fixed-input cutoff for exact odd inert valuations of a restricted residual. -/
namespace SunInertOffsetObstructions
open PrimitiveSelector SunInertCompanion

/-- An inert prime never divides the offset, even with arbitrary first root. -/
theorem avoids_offset {p : Nat} (pr : PrimeByDivisors p) (inert : p%4=3) (x c d : Nat) :
    ¬p ∣ x^2+(2^c*5^d)^2 :=
  SunInertOffsetArithmetic.avoids_offset pr inert x c d (primeBinaryNormCoordinates pr inert)

/-- Every obstructing prime avoids the fixed input at arbitrary normalization. -/
theorem avoids_input {p r n x c d t : Nat} (h : Obstructs p r)
    (split : n=(x^2+(2^c*5^d)^2)+t*r) : ¬p∣n :=
  SunInertOffsetArithmetic.avoids_input h (fun v => v) (primeBinaryNormCoordinates h.1 h.2.1) split

/-- A bad valuation yields two bad primes avoiding the input and separated by
at least four, whose product divides the positive residual. -/
theorem paired_iff {r n x c d t : Nat} (hr : r%4=1)
    (split : n=(x^2+(2^c*5^d)^2)+t*r) :
    (∃ p, Obstructs p r) ↔ ∃ p q, p+4≤q ∧ Obstructs p r ∧ Obstructs q r ∧
      p*q∣r ∧ ¬p∣n ∧ ¬q∣n :=
  SunInertOffsetArithmetic.paired_iff (fun _ h => h.2.1) (fun _ h => avoids_input h split)
    (fun _ h => companion hr h)

/-- It suffices to inspect primes outside the input satisfying p(p+4) ≤ r. -/
theorem quadratic_iff {r n x c d t : Nat} (hr : r%4=1)
    (split : n=(x^2+(2^c*5^d)^2)+t*r) :
    (∃ p, Obstructs p r) ↔ ∃ p, ¬p∣n ∧ p*(p+4)≤r ∧ Obstructs p r :=
  SunInertOffsetArithmetic.quadratic_iff hr (fun _ h => h.2.1) (fun _ h => avoids_input h split)
    (fun _ h => companion hr h)

end SunInertOffsetObstructions
