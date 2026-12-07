prelude
import Init.Data.Nat.Lemmas
import Init.Data.Bool
import Init.Tactics
import Init.Omega

namespace Erdos77OddAtomic

/-- A fourth-order integer lower bound for the conditional second moment,
scaled by the fifth power of the common marginal denominator. -/
def boxValid (i : Nat) : Bool :=
  let d := 4000^10
  let r := i^10
  let b := (3999-i)^10
  let low := 603*r*d^3 + 181503*r^2*d^2 + 36361101*r^3*d + 5454165150*r^4
  decide (d^5 < b*(d^4+1287*low))

def boxPrefix : Nat → Bool
  | 0 => true
  | n+1 => boxPrefix n && boxValid (2000+n)

theorem boxPrefix_sound {n i : Nat} (h : boxPrefix n = true) (hi : i < n) :
    boxValid (2000+i) = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [boxPrefix, Bool.and_eq_true] at h
    by_cases last : i = n
    · subst i
      exact h.2
    · exact ih h.1 (by omega)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem all_box_checks : boxPrefix 600 = true := by decide +kernel

/-- All 600 closed rational boxes used for the k = 5 uniform-bias window. -/
theorem every_box {i : Nat} (lo : 2000 ≤ i) (hi : i < 2600) : boxValid i = true := by
  have := boxPrefix_sound (i := i-2000) all_box_checks (by omega)
  simpa only [show 2000+(i-2000)=i by omega] using this

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem five_star_endpoint :
    (20^10-13^10)^881 ≤ 7^10*(20^10)^880 := by decide +kernel

end Erdos77OddAtomic

#print axioms Erdos77OddAtomic.boxPrefix_sound
#print axioms Erdos77OddAtomic.all_box_checks
#print axioms Erdos77OddAtomic.every_box
#print axioms Erdos77OddAtomic.five_star_endpoint
