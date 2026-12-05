import XorArithmetic

namespace EricksonXorArithmetic

def valid (k code : Nat) : Prop :=
  let n := code%64
  let a := code/64%16
  let b := code/1024%8
  let e := code/8192%8
  let d := code/65536
  4*a+6*b+7*e+8*d ≤ n ∧ k+3*a+8*b+14*e+21*d=n*(n-1)/2

instance (k code : Nat) : Decidable (valid k code) := by unfold valid; infer_instance

theorem apply_code {k code : Nat} (ok : valid k code) : Realizable k :=
  ⟨_,_,_,_,_,ok⟩

structure PosBlock where
  start : Nat
  words : Array Nat
  checked : ((List.range words.size).all fun i =>
    if start+i ∈ bad then true else decide (valid (start+i) words[i]!)) = true

theorem block_witness (b : PosBlock) {i : Nat} (small : i<b.words.size)
    (outside : b.start+i ∉ bad) : Realizable (b.start+i) := by
  have h := List.all_eq_true.mp b.checked i (List.mem_range.mpr small)
  apply apply_code (code:=b.words[i]!)
  exact of_decide_eq_true (by simpa [outside] using h)

def ineligible (n : Nat) : Bool :=
  (List.range 7).all fun a => (List.range 5).all fun b => (List.range 4).all fun e =>
    (List.range 4).all fun d =>
      if 4*a+6*b+7*e+8*d ≤ n then decide (n*(n-1)/2-(3*a+8*b+14*e+21*d) ∉ bad)
      else true


end EricksonXorArithmetic
