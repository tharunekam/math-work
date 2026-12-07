import WindowPlanes
import DirectTwelve

namespace Erdos142Interval90.WindowPlanes
open Erdos142Interval90.TruthColumns

theorem assemble_at (stride : Nat) (row : Nat → Nat) (depth base w : Nat)
    (positive : 0 < stride) (room : w < stride*2^depth) :
    (assemble stride row depth base).testBit w = (row (base+w/stride)).testBit (w%stride) := by
  have small : w/stride < 2^depth :=
    (Nat.div_lt_iff_lt_mul positive).2 (by simpa only [Nat.mul_comm] using room)
  have atBit := assemble_get stride row depth base (w/stride) (w%stride) small (Nat.mod_lt _ positive)
  have reconstruct : stride*(w/stride) + w%stride = w :=
    (Nat.add_comm _ _).trans (Nat.mod_add_div w stride)
  rwa [reconstruct] at atBit

theorem replicate_at (stride bits depth w : Nat) (positive : 0 < stride) (room : w < stride*2^depth) :
    (replicate stride bits depth).testBit w = bits.testBit (w%stride) := by
  rw [replicate_eq stride bits depth 0]
  exact assemble_at stride (fun _ => bits) depth 0 w positive room

theorem inner_slice (w stride width : Nat) (ps : 0 < stride) (pw : 0 < width) :
    (w % (stride*width))/stride = (w/stride)%width := by
  let inner := w % (stride*width)
  let outer := w / (stride*width)
  have below : inner < stride*width := Nat.mod_lt _ (Nat.mul_pos ps pw)
  have little : inner/stride < width :=
    (Nat.div_lt_iff_lt_mul ps).2 (by simpa only [Nat.mul_comm] using below)
  have split : inner + stride*(width*outer) = w := by
    simpa only [inner,outer,Nat.mul_assoc] using Nat.mod_add_div w (stride*width)
  have quotient : w/stride = inner/stride + width*outer := by
    calc
      w/stride = (inner+stride*(width*outer))/stride := congrArg (fun t => t/stride) split.symm
      _ = inner/stride+width*outer := Nat.add_mul_div_left _ _ ps
  show inner/stride = (w/stride)%width
  rw [quotient,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt little]

def localPlane (width start len bit : Nat) : Nat :=
  let stride := 2^start
  let row := fun m => if (DirectTwelve.cap m).testBit bit then 2^stride-1 else 0
  replicate (2^(start+len)) (assemble stride row len 0) (width-(start+len))

theorem localPlane_at (width start len bit w : Nat) (fits : start+len ≤ width) (room : w < 2^width) :
    (localPlane width start len bit).testBit w = (DirectTwelve.cap ((w >>> start)%2^len)).testBit bit := by
  have span : 2^(start+len) = 2^start*2^len := Nat.pow_add 2 start len
  have whole : 2^(start+len)*2^(width-(start+len)) = 2^width := by
    rw [←Nat.pow_add,show start+len+(width-(start+len))=width by omega]
  have positive : 0 < 2^(start+len) := Nat.pow_pos (by decide)
  have rest := Nat.mod_lt w positive
  have inside : w%2^(start+len) < 2^start*2^len := by rwa [←span]
  have sub : (w%2^(start+len))/2^start=(w>>>start)%2^len := by
    rw [Nat.shiftRight_eq_div_pow,span]
    exact inner_slice _ _ _ (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  unfold localPlane
  rw [replicate_at _ _ _ _ (Nat.pow_pos (by decide)) (by rwa [whole])]
  rw [assemble_at _ _ _ _ _ (Nat.pow_pos (by decide)) inside,Nat.zero_add,sub]
  have start_pos : 0 < 2^start := Nat.pow_pos (by decide)
  have below := Nat.mod_lt (w%2^(start+len)) start_pos
  cases value : (DirectTwelve.cap ((w>>>start)%2^len)).testBit bit <;>
    simp [value,Nat.testBit_two_pow_sub_one,below]

def four (f : Nat → Nat) : List Nat := [f 0, f 1, f 2, f 3]

private theorem recover4 (m : Nat) (small : m < 16) :
    (if m.testBit 0 then 1 else 0) + 2*((if m.testBit 1 then 1 else 0) +
    2*((if m.testBit 2 then 1 else 0) + 2*(if m.testBit 3 then 1 else 0))) = m := by
  have options : m=0 ∨ m=1 ∨ m=2 ∨ m=3 ∨ m=4 ∨ m=5 ∨ m=6 ∨ m=7 ∨ m=8 ∨ m=9 ∨
      m=10 ∨ m=11 ∨ m=12 ∨ m=13 ∨ m=14 ∨ m=15 := by omega
  rcases options with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst m <;> decide

theorem four_value (i m : Nat) (f : Nat → Nat) (small : m < 16)
    (bits : ∀ b, b < 4 → (f b).testBit i = m.testBit b) : value i (four f) = m := by
  simpa only [four,value,bits 0 (by decide),bits 1 (by decide),bits 2 (by decide),bits 3 (by decide),
    Nat.mul_zero,Nat.add_zero] using recover4 m small

theorem local_value (width start len w : Nat) (fits : start+len ≤ width) (room : w < 2^width) :
    value w (four (localPlane width start len)) = DirectTwelve.cap ((w>>>start)%2^len) := by
  apply four_value
  · exact Nat.mod_lt _ (by decide : 0 < 16)
  · intro b _
    exact localPlane_at _ _ _ _ _ fits room

#print axioms local_value
end Erdos142Interval90.WindowPlanes
