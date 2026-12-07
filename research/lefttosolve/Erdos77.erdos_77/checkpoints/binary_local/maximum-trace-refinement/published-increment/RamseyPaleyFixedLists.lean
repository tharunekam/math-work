prelude
import RamseyPaleyTensor
import Init.Data.Nat.Lemmas

namespace Erdos77PaleyFixedLists

open Erdos77PaleyBase Erdos77PaleyTensor

def priced : List Nat := [2,4,5,6,9,10,11,12,15]
def size (i : Nat) : Nat := ((fiber i).filter (fun x => priced.contains x)).length

def volume : List Nat → Nat
  | [] => 1
  | i::is => size i * volume is

theorem one_moment (t : Nat) :
    total (List.range 10) (fun i => size i ^ t) = 9*2^t + 1 := by
  change 2^t+(2^t+(2^t+(2^t+(2^t+(2^t+(2^t+(2^t+(1^t+(2^t+0))))))))) = 9*2^t+1
  simp only [Nat.one_pow]
  omega

/-- Sum of the t-th powers of the sizes of the restricted witness rectangles. -/
theorem block_moment (s t : Nat) :
    wordSum (List.range 10) s (fun is => volume is ^ t) = (9*2^t+1)^s := by
  induction s with
  | zero => simp [wordSum,volume]
  | succ s ih =>
    have step (is : List Nat) : total (List.range 10) (fun i => volume (i::is)^t) =
        (9*2^t+1)*(volume is)^t := by
      calc
        _ = total (List.range 10) (fun i => volume is^t * size i^t) := by
          apply congrArg (total (List.range 10))
          funext i
          exact (Nat.mul_pow _ _ _).trans (Nat.mul_comm _ _)
        _ = _ := by rw [total_scale,one_moment,Nat.mul_comm]
    calc
      _ = wordSum (List.range 10) s (fun is => (9*2^t+1)*(volume is)^t) :=
        congrArg (wordSum (List.range 10) s) (funext step)
      _ = _ := by rw [word_scale, ih, Nat.pow_succ, Nat.mul_comm]

theorem twelve_list_slack :
    106^12*(9*2^13+1) + 3149776092290802933130335881 = 25^12*9^13 ∧
    5*25^2 < (106-2*25)^2 := by decide +kernel

end Erdos77PaleyFixedLists

#print axioms Erdos77PaleyFixedLists.one_moment
#print axioms Erdos77PaleyFixedLists.block_moment
#print axioms Erdos77PaleyFixedLists.twelve_list_slack
