prelude
import RamseyPaleyTensor

namespace Erdos77PaleyTensor

open Erdos77PaleyBase

/-- Round after each coordinate is marginalized. -/
def roundedCap : Nat → Nat → Nat
  | 0, K => K
  | s+1, K => (9 * roundedCap s K) / 2

theorem rounded_tensor_cap (s K : Nat) (f : List Nat → Nat) (cap : BlockCap s K f) :
    wordSum outside s f ≤ roundedCap s K := by
  induction s generalizing f with
  | zero => exact cap
  | succ s ih =>
    let m (v : Nat) := wordSum outside s (fun t => f (v::t))
    have obj : wordSum outside (s+1) f = total outside m :=
      word_comm outside outside s (fun v t => f (v::t))
    have hb (i : Nat) : total (fiber i) m = wordSum outside s (restrictSum i f) :=
      (word_comm outside (fiber i) s (fun v t => f (v::t))).symm
    have h := Nat.le_trans (one_factor m) (total_mono charged _ (fun _ => roundedCap s K)
      (fun i hi => by rw [hb]; exact ih _ (cap i hi)))
    rw [total_const] at h
    change 2 * total outside m ≤ 9 * roundedCap s K at h
    rw [obj]
    change total outside m ≤ (9 * roundedCap s K) / 2
    omega

/-- A one-point cap on every witness square permits at most eighteen outsider
pairs. The single division in the fractional tensor bound yields twenty. -/
theorem square_cap_one (f : List Nat → Nat) (h : BlockCap 2 1 f) :
    wordSum outside 2 f ≤ 18 :=
  rounded_tensor_cap 2 1 f h

/-- Linear list-size examples with genuine improvement from intermediate
rounding (the previous unrounded numerator at s=3 permits 273). -/
theorem cubic_cap_three (f : List Nat → Nat) (h : BlockCap 3 3 f) :
    wordSum outside 3 f ≤ 261 :=
  rounded_tensor_cap 3 3 f h

end Erdos77PaleyTensor

#print axioms Erdos77PaleyTensor.rounded_tensor_cap
#print axioms Erdos77PaleyTensor.square_cap_one
#print axioms Erdos77PaleyTensor.cubic_cap_three
