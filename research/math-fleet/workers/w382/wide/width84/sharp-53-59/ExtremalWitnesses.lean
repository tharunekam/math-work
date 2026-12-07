import SharpExterior5359

namespace Erdos142Interval90.ExtremalWitnesses
open FourTermInterval FourTermInterval.Extrema
open Erdos142Interval90.SparseMidpoint (Known clean clean_of_known extend_known)
open Erdos142Interval90.SharpExterior5359 (required absent)

def words : List Nat := [
  1065562339821419693248791477,
  1066024945548925089402504117,
  1066024945584390936467923893,
  1066024945584390936468046773,
  1066024945584390936468054453,
  1066996438249579566853288629,
  1066996438249579566853317301,
  1066996438249579566853366453]

def avoids (w : Nat) : Bool :=
  (List.range 90).all fun i => (List.range' 1 29).all fun d =>
    decide (90 ≤ i+3*d) || !(w.testBit i && w.testBit (i+d) && w.testBit (i+2*d) && w.testBit (i+3*d))

def pins (w : Nat) : Bool :=
  (List.range 90).all fun i =>
    (!required.testBit i || w.testBit i) && (!absent.testBit i || !w.testBit i)

def maximal (w : Nat) : Bool :=
  (List.range 90).all fun i => w.testBit i || !clean 90 (w ||| 2^i)

set_option maxHeartbeats 0
set_option maxRecDepth 131072

/-- Exact finite checks include every one of the 400 possible single-site insertions. -/
theorem all_eight : words.length = 8 ∧ words.Nodup ∧
    words.all (fun w => avoids w && (decide (count w.testBit 0 90 = 40) && (pins w && maximal w))) = true := by
  decide +kernel

theorem all_free_and_attain {w : Nat} (member : w ∈ words) :
    Free w.testBit 90 ∧ count w.testBit 0 90 = 40 ∧ pins w = true := by
  have row := List.all_eq_true.mp all_eight.2.2 w member
  obtain ⟨safe,other⟩ := Bool.and_eq_true.mp row
  obtain ⟨total,remaining⟩ := Bool.and_eq_true.mp other
  refine ⟨?_,of_decide_eq_true total,(Bool.and_eq_true.mp remaining).1⟩
  intro i d pos within a b c e
  have atI := List.all_eq_true.mp safe i (List.mem_range.mpr (by omega))
  have atD := List.all_eq_true.mp atI d (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  simp [show ¬90≤i+3*d by omega,a,b,c,e] at atD

/-- A progression-free superset agrees with an extremal witness on every physical site. -/
theorem each_is_maximal {w : Nat} (member : w ∈ words) {s : Nat → Bool}
    (free : Free s 90) (known : Known s 90 w) : ∀ i < 90, s i = w.testBit i := by
  have row := List.all_eq_true.mp all_eight.2.2 w member
  have locked := (Bool.and_eq_true.mp (Bool.and_eq_true.mp (Bool.and_eq_true.mp row).2).2).2
  intro i hi
  cases bit : w.testBit i with
  | true => exact (known i bit).2
  | false =>
    have h := List.all_eq_true.mp locked i (List.mem_range.mpr hi)
    have no : clean 90 (w ||| 2^i) = false := by simpa [bit] using h
    apply Bool.eq_false_iff.mpr
    intro on
    exact Bool.noConfusion (no.symm.trans (clean_of_known free (extend_known known hi on)))

end Erdos142Interval90.ExtremalWitnesses
