prelude
import RamseyPaleyTensor

namespace Erdos77PaleyTensor

open Erdos77PaleyBase

/-- A zero-one point mass giving an exact dual witness for every tensor power. -/
def retained (v : Nat) : Nat :=
  if [2,4,5,6,9,10,11,12,15].contains v then 1 else 0

def packing : List Nat → Nat
  | [] => 1
  | v::t => retained v*packing t

private theorem scale_right (A : List Nat) (f : Nat → Nat) (c : Nat) :
    total A (fun v => f v*c)=total A f*c := by
  calc
    _ = total A (fun v => c*f v) := congrArg (total A) (funext (fun v => Nat.mul_comm (f v) c))
    _ = c*total A f := total_scale A f c
    _ = _ := Nat.mul_comm _ _

theorem packed_one : total outside retained=9 ∧
    (List.range 10).all (fun i => decide (total (fiber i) retained≤2))=true := by decide +kernel

theorem packing_mass (s : Nat) : wordSum outside s packing=9^s := by
  induction s with
  | zero => rfl
  | succ s ih =>
    calc
      _ = wordSum outside s (fun t => 9*packing t) := by
        apply congrArg (wordSum outside s)
        funext t
        change total outside (fun v => retained v*packing t)=9*packing t
        rw [scale_right,packed_one.1]
      _ = 9*(wordSum outside s packing) := word_scale outside s packing 9
      _ = 9^(s+1) := by rw [ih,Nat.pow_succ,Nat.mul_comm 9 (9^s)]

/-- Sum of the point masses in the Cartesian support indexed by a word
of old witness indices. This definition includes all ten witnesses, even
those given zero optimum primal weight. -/
def blockSum : List Nat → (List Nat → Nat) → Nat
  | [],f => f []
  | i::I,f => blockSum I (restrictSum i f)

private theorem block_scale (I : List Nat) (f : List Nat → Nat) (c : Nat) :
    blockSum I (fun t => c*f t)=c*blockSum I f := by
  induction I generalizing f with
  | nil => rfl
  | cons i I ih =>
    change blockSum I (fun t => total (fiber i) (fun v => c*f (v::t))) =
      c*blockSum I (restrictSum i f)
    simpa only [total_scale,restrictSum] using ih (restrictSum i f)

theorem packing_in_every_block (I : List Nat) (valid : ∀ i, i∈I → i∈List.range 10) :
    blockSum I packing ≤ 2^I.length := by
  induction I with
  | nil => exact Nat.le_refl _
  | cons i I ih =>
    have top : total (fiber i) retained≤2 := of_decide_eq_true
      (List.all_eq_true.mp packed_one.2 i (valid i (List.Mem.head _)))
    have next := ih (fun j hj => valid j (List.Mem.tail i hj))
    calc
      _ = blockSum I (fun t => total (fiber i) retained*packing t) := by
        apply congrArg (blockSum I)
        funext t
        exact scale_right _ retained (packing t)
      _ = total (fiber i) retained*blockSum I packing := block_scale I packing _
      _ ≤ 2*(2^I.length) := Nat.mul_le_mul top next
      _ = _ := by rw [List.length_cons,Nat.pow_succ,Nat.mul_comm 2 (2^I.length)]

theorem packing_is_indicator (t : List Nat) : packing t=0 ∨ packing t=1 := by
  induction t with
  | nil => exact Or.inr rfl
  | cons v t ih =>
    rcases ih with h|h
    · exact Or.inl (by simp only [packing,h,Nat.mul_zero])
    · rw [packing,h,Nat.mul_one]
      unfold retained
      split <;> simp


end Erdos77PaleyTensor
#print axioms Erdos77PaleyTensor.packed_one
#print axioms Erdos77PaleyTensor.packing_mass
#print axioms Erdos77PaleyTensor.packing_in_every_block
#print axioms Erdos77PaleyTensor.packing_is_indicator
