prelude
import BinarySwitched
import BinarySwitchGram
import BinaryTriplePatterns

namespace Erdos77BinarySwitch
open Erdos77Binary

def fullBlue (t : Nat) (u v w x : Cube (dim t)) : Prop :=
  color t u x = false ∧ color t v x = false ∧ color t w x = false

private theorem blue_iff (t : Nat) (u x : Cube (dim t)) :
    color t u x = false ↔ quadratic t u = (quadratic t x ^^ dot (dim t) u x) := by
  unfold color
  cases quadratic t u <;> cases quadratic t x <;> cases dot (dim t) u x <;> decide

private theorem fullBlue_fiber (t : Nat) (u v w : Cube (dim t)) :
    mass (dim t) (fullBlue t u v w) = total (dim t) (fun x =>
      joint (quadratic t u) (quadratic t v) (quadratic t w)
        (quadratic t x ^^ dot (dim t) u x) (quadratic t x ^^ dot (dim t) v x)
        (quadratic t x ^^ dot (dim t) w x)) := by
  apply congrArg (total (dim t))
  funext x
  change @ite Int (fullBlue t u v w x) (Classical.propDecidable _) 1 0 = _
  unfold joint
  by_cases h : fullBlue t u v w x
  · rw [if_pos h,if_pos ⟨(blue_iff _ _ _).mp h.1,(blue_iff _ _ _).mp h.2.1,(blue_iff _ _ _).mp h.2.2⟩]
  · rw [if_neg h,if_neg (fun e => h ⟨(blue_iff _ _ _).mpr e.1,(blue_iff _ _ _).mpr e.2.1,
      (blue_iff _ _ _).mpr e.2.2⟩)]

private theorem unsigned_row_sum (t : Nat) (u : Cube (dim t)) :
    total (dim t) (row t (quadratic t u) u) = (2:Int)^t := by
  change total _ (fun x => phase (quadratic t u)*character t u x) = _
  rw [sum_scale,quadratic_walsh]
  cases quadratic t u <;> simp [phase]

/-- Every distinct triple, with no assumptions on its three internal colors,
has one of two exact full-cube, all-blue fiber sizes. -/
theorem blue_fiber_two_sizes (t : Nat) (u v w : Cube (dim t)) (huv : u≠v) (huw : u≠w) (hvw : v≠w) :
    8*mass (dim t) (fullBlue t u v w)=(2:Int)^(dim t)+2*(2:Int)^t ∨
    8*mass (dim t) (fullBlue t u v w)=(2:Int)^(dim t)+4*(2:Int)^t := by
  let s := (quadratic t u ^^ quadratic t v) ^^ quadratic t w
  let z := add (dim t) (add (dim t) u v) w
  have h:=switched_raw_sum t u v w huv huw hvw (quadratic t u) (quadratic t v) (quadratic t w)
  rw [←fullBlue_fiber,unsigned_row_sum,unsigned_row_sum,unsigned_row_sum] at h
  change 8*mass (dim t) (fullBlue t u v w) = (2:Int)^(dim t)+(2:Int)^t+(2:Int)^t+(2:Int)^t+
      total (dim t) (row t s z) at h
  have two : total (dim t) (row t s z)=(2:Int)^t ∨ total (dim t) (row t s z)= -((2:Int)^t) :=
    walsh_two_values t s z
  rcases two with hp|hn <;> omega

/-- All triples of actual vertices have a square-root blue surplus, with at most
four full-cube points lost from excluding the origin and the pinned vertices. -/
theorem blue_surplus_all_triples (t : Nat) (u v w : Cube (dim t))
    (hu : u≠origin _) (hv : v≠origin _) (hw : w≠origin _)
    (huv : u≠v) (huw : u≠w) (hvw : v≠w) :
    (2:Int)^(dim t)+2*(2:Int)^t-32 ≤ 8*mass (dim t)
      (fun x => Edge t false u x ∧ Edge t false v x ∧ Edge t false w x) := by
  have d := mass_puncture_four (dim t) (fullBlue t u v w)
    (fun x => Edge t false u x ∧ Edge t false v x ∧ Edge t false w x) (origin _) u v w
    (fun _ h hx xu xv xw =>
      ⟨⟨hu,hx,Ne.symm xu,h.1⟩,⟨hv,hx,Ne.symm xv,h.2.1⟩,⟨hw,hx,Ne.symm xw,h.2.2⟩⟩)
  have nn : 0 ≤ (2:Int)^t := Int.pow_nonneg (by decide)
  rcases blue_fiber_two_sizes t u v w huv huw hvw with e|e <;> omega

/-- Starting at 1,024 ambient points, all triples beat the unbiased one-eighth count
in the same all-blue color pattern. -/
theorem blue_overflow_all_triples (t : Nat) (ht : 5≤t) (u v w : Cube (dim t))
    (hu : u≠origin _) (hv : v≠origin _) (hw : w≠origin _)
    (huv : u≠v) (huw : u≠w) (hvw : v≠w) :
    (2:Int)^(dim t) < 8*mass (dim t) (fun x => Edge t false u x ∧ Edge t false v x ∧ Edge t false w x) := by
  have lo : (32:Int)≤(2:Int)^t := Int.ofNat_le.mpr (Nat.pow_le_pow_of_le (a:=2) (by decide) ht)
  have z:=blue_surplus_all_triples t u v w hu hv hw huv huw hvw
  omega

/-- For three distinct rows the all-blue cell is determined by their signed triple correlation. -/
theorem blue_by_correlation (t : Nat) (u v w : Cube (dim t)) (huv : u≠v) (huw : u≠w) (hvw : v≠w) :
    8*mass (dim t) (fullBlue t u v w)=(2:Int)^(dim t)+3*(2:Int)^t+
      total (dim t) (fun x => entry t u x*entry t v x*entry t w x) := by
  have h:=switched_raw_sum t u v w huv huw hvw (quadratic t u) (quadratic t v) (quadratic t w)
  rw [←fullBlue_fiber,unsigned_row_sum,unsigned_row_sum,unsigned_row_sum] at h
  have val (s : Bool) (z : Cube (dim t)) : total (dim t) (row t s z)=
      phase s*(phase (quadratic t z)*(2:Int)^t) := by
    change total _ (fun x => phase s*character t z x)=_
    rw [sum_scale,quadratic_walsh]
  rw [val] at h
  rw [triple_correlation]
  omega

end Erdos77BinarySwitch

#print axioms Erdos77BinarySwitch.blue_fiber_two_sizes
#print axioms Erdos77BinarySwitch.blue_surplus_all_triples
#print axioms Erdos77BinarySwitch.blue_overflow_all_triples
#print axioms Erdos77BinarySwitch.blue_by_correlation
