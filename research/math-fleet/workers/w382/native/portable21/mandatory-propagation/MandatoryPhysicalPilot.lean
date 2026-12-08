import MandatoryPhysical

namespace OMA.Erdos142Mandatory.Erdos142Interval90.MandatoryCapacity
open OMA.Erdos142Mandatory.FourTermInterval
open OMA.Erdos142Mandatory.Erdos142Interval90.PhysicalDecision
open OMA.Erdos142Mandatory.Erdos142Interval90.ImplicitTwelve

def left : Nat := 2^5 ||| 2^25
def possible : Nat := 2^45 ||| 2^65
def board : Nat := left ||| possible

/-- Only the number of available right sites is used in this ground example. -/
def one (w : Nat) := decide (count w.testBit 45 45 ≤ 1)

theorem one_sound : Sound 1 one := by
  intro s b _ support ok
  have upper := count_mono (s:=s) (t:=b.testBit) 45 45 (fun i _ hi hit=>support i (by omega) hit)
  exact Nat.le_trans upper (of_decide_eq_true ok)

set_option maxRecDepth 16384 in
theorem both_forced : certify one board possible 45 = possible := by decide +kernel

/-- The selected sites 5 and 25, together with both mandatory sites 45 and 65, form a 4-AP. -/
set_option maxRecDepth 16384 in
theorem example_check : step (fun _ _=>false) left board possible = true := by decide +kernel

theorem example_bound {s : Nat → Bool} (free : Free s 90) (held : Known s left)
    (support : Supports s board) : count s 45 45 ≤ 1 := by
  apply certified_step (proposed:=possible) (cut:=one) (next:=fun _ _=>false) one_sound free held support
  · intro _ _ _ _ no
    cases no
  · rw [both_forced]
    exact example_check

/-- A single forced site is already enough if the continuation receives all of its physical bans. -/
set_option maxRecDepth 16384 in
theorem first_propagates :
    let forced := certify one board (2^45) 45
    let joined := left ||| forced
    let remaining := board &&& permitted joined
    forced = 2^45 ∧ joined &&& forbidden joined 29 = 0 ∧ remaining.testBit 65 = false ∧
      one remaining = true ∧ step (fun _ a=>one a) left board forced = true := by decide +kernel

theorem example_by_propagation {s : Nat → Bool} (free : Free s 90) (held : Known s left)
    (support : Supports s board) : count s 45 45 ≤ 1 := by
  apply certified_step (proposed:=2^45) (cut:=one) (next:=fun _ a=>one a) one_sound free held support
  · intro _ available _ allowed yes
    exact one_sound s available free allowed yes
  · exact first_propagates.2.2.2.2

#print axioms first_propagates
#print axioms example_by_propagation
#print axioms both_forced
#print axioms example_check
#print axioms example_bound
end OMA.Erdos142Mandatory.Erdos142Interval90.MandatoryCapacity
