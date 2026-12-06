import Ends93

/-! A 29-point triple-free set on 93 cells would have red endpoints, a blue midpoint,
and one of two exact pairs of half cardinalities after reflection. -/
namespace Green17Upper.Ends93
open Segments Quota92

def rev93 (f : Nat → Bool) (i : Nat) := f (92-i)

theorem reverse93_free {f : Nat → Bool} (free : NoAP f 93) : NoAP (rev93 f) 93 := by
  intro a d dp lim ra rb rc
  apply free (92-(a+2*d)) d dp (by omega) rc
  · rwa [show 92-(a+2*d)+d=92-(a+d) by omega]
  · rwa [show 92-(a+2*d)+2*d=92-a by omega]

theorem reverse93_tally (f : Nat → Bool) (i n : Nat) (inside : i+n ≤ 93) :
    tally (rev93 f) i n = tally f (93-(i+n)) n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    change (if f (92-i) then 1 else 0) + tally (rev93 f) (i+1) n = tally f (93-(i+(n+1))) (n+1)
    have step := join_tally f (93-(i+(n+1))) n 1
    rw [ih _ (by omega),step]
    rw [show 93-(i+1+n)=93-(i+(n+1)) by omega,
        show 93-(i+(n+1))+n=92-i by omega]
    simp [tally,Nat.add_comm]


set_option maxHeartbeats 0 in
theorem upper_of_two (short : Short46) (old : WindowBound 92 28)
    (a16 : halves 16 13=false) (a15 : halves 15 14=false) : WindowBound 93 28 := by
  intro f hf
  have oriented (g : Nat → Bool) (free : NoAP g 93)
      (order : tally g 47 46≤tally g 0 46) : tally g 0 93≤28 := by
    apply Nat.le_of_not_gt
    intro large
    have cap (s : Nat) (room : s+92≤93) : tally g s 92≤28 := by
      have val := old _ (Pair.shift free s 92 room)
      simpa only [shift_tally,Nat.add_zero] using val
    have small (s : Nat) (room : s+46≤93) : tally g s 46≤16 := by
      have val := short _ (Pair.shift free s 46 room)
      simpa only [shift_tally,Nat.add_zero] using val
    have h0 := cap 0 (by decide)
    have h1 := cap 1 (by decide)
    have join0 : tally g 0 93=tally g 0 1+tally g 1 92 := join_tally g 0 1 92
    have join1 : tally g 0 93=tally g 0 92+tally g 92 1 := join_tally g 0 92 1
    have first : g 0=true := by
      cases v : g 0
      · have t : tally g 0 1=0 := by simp [tally,v]
        omega
      · rfl
    have last : g 92=true := by
      cases v : g 92
      · have t : tally g 92 1=0 := by simp [tally,v]
        omega
      · rfl
    have center : g 46=false := by
      cases v : g 46
      · rfl
      · exact (free 0 46 (by decide) (by decide) first v last).elim
    have mid : tally g 46 1=0 := by simp [tally,center]
    have a : tally g 0 47=tally g 0 46+tally g 46 1 := join_tally g 0 46 1
    have b : tally g 0 93=tally g 0 47+tally g 47 46 := join_tally g 0 47 46
    have L := small 0 (by decide)
    have R := small 47 (by decide)
    by_cases bigger : 16≤tally g 0 46
    · have good := forced_complete g free 16 13 first last bigger (by omega)
      exact Bool.noConfusion (a16.symm.trans good)
    · have good := forced_complete g free 15 14 first last (by omega) (by omega)
      exact Bool.noConfusion (a15.symm.trans good)
  by_cases order : tally f 47 46≤tally f 0 46
  · exact oriented f hf order
  · have left : tally (rev93 f) 0 46=tally f 47 46 := reverse93_tally f 0 46 (by decide)
    have right : tally (rev93 f) 47 46=tally f 0 46 := reverse93_tally f 47 46 (by decide)
    have all : tally (rev93 f) 0 93=tally f 0 93 := reverse93_tally f 0 93 (by decide)
    rw [←all]
    exact oriented _ (reverse93_free hf) (by omega)

#print axioms upper_of_two
end Green17Upper.Ends93
