prelude
import RamseyPaleyCompression
import Init.Data.Int.Lemmas

namespace Erdos77PaleyHandle

open Erdos77PaleyCompression

/-- An integral circulant representation, padded by two independent blocks. -/
def base (k : Nat) : Int := ([77,44,-8,-8,44] : List Int)[k%5]?.getD 0

def row (i j : Nat) : Int :=
  if i < 5 then (if j < 5 then base (j+5-i) else 0)
  else if i = 5 then (if 5 ≤ j && j < 10 then base j else 0)
  else if i = 6 then (if 10 ≤ j && j < 15 then base j else 0)
  else 0

def handle (j : Nat) : Int := if j < 5 then 9929 else 149 * base j
def dot (f g : Nat → Int) : Int := ((List.range 15).map (fun j => f j * g j)).sum

/-- Constant lengths, constant handle projection, and exact zeros for every
nonconfusable pair. The integral ratios are certified without rounding. -/
theorem finite_gram_certificate :
    dot handle handle = 5*9929^2 + 2*149^2*9929 ∧
    (List.range 7).all (fun i =>
      decide (dot (row i) (row i) = 9929) &&
      decide (dot handle (row i) = 9929*149) &&
      (List.range 7).all (fun j => smallHit i j || decide (dot (row i) (row j) = 0))) = true ∧
    (5*9929 + 2*149^2 : Nat) = 94047 ∧ (149^2 : Nat) = 22201 := by
  decide +kernel

/-- The rational approximation is a strict improvement on 17/4. -/
theorem handle_rate_comparison :
    (94047 : Nat)*4 < 17*22201 ∧ 4*22201 < 94047 ∧
    (94047-2*22201)^2 - 5*22201^2 = 204020 := by
  decide +kernel

end Erdos77PaleyHandle
#print axioms Erdos77PaleyHandle.finite_gram_certificate
#print axioms Erdos77PaleyHandle.handle_rate_comparison
