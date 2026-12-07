module
public import RedSpokeTrial
public section

namespace Erdos132.NineMaskEncoding

open Erdos132.RedMask

@[expose] def encodeBits : (n : Nat)→(Fin n→Fin 2)→Nat
  | 0,_ => 0
  | n+1,f => (f 0).val+2*encodeBits n (fun i => f i.succ)

theorem bits_bound (n : Nat) (f : Fin n→Fin 2) : encodeBits n f<2^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    have below := ih (fun i => f i.succ)
    have bit := (f 0).isLt
    simp only [encodeBits,Nat.pow_succ]
    omega

theorem decode_bit (n : Nat) (f : Fin n→Fin 2) (i : Fin n) :
    (encodeBits n f/2^i.val)%2=(f i).val := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [encodeBits,Fin.val_zero,Nat.pow_zero,Nat.div_one,
        Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (f 0).isLt]
    · have div2 : ((f 0).val+2*encodeBits n (fun i => f i.succ))/2 =
          encodeBits n (fun i => f i.succ) := by
        rw [Nat.add_mul_div_left _ _ (by decide : 0<2),Nat.div_eq_of_lt (f 0).isLt]
        exact Nat.zero_add _
      simpa only [encodeBits,Fin.val_succ,Nat.pow_succ,Nat.mul_comm (2^j.val) 2,
        ←Nat.div_div_eq_div_mul,div2] using ih (fun i => f i.succ) j

@[expose] def mask (n : Nat) (w : Nat) : Nat :=
  encodeBits n (fun i => if digit5 w i.val=4 then 1 else 0)

theorem mask_bound (n w : Nat) : mask n w<2^n := bits_bound _ _

theorem bit_correct (n w : Nat) (i : Fin n) :
    ((mask n w/2^i.val)%2==1)=(digit5 w i.val==4) := by
  unfold mask
  rw [decode_bit]
  by_cases h : digit5 w i.val=4 <;> simp [h]

theorem weight (n w : Nat) : redCount n (mask n w)=(radialProfile n w).red := by
  change ((List.range n).filter _).length = ((List.range n).map fun i => (digit5 w i).val).count 4
  rw [List.count_eq_length_filter,List.filter_map,List.length_map]
  apply congrArg List.length
  apply List.filter_congr
  intro i hi
  have same := bit_correct n w ⟨i,List.mem_range.mp hi⟩
  change ((mask n w/2^i)%2==1)=((digit5 w i).val==4)
  change ((mask n w/2^i)%2==1)=(digit5 w i==4) at same
  rw [same]
  by_cases h : digit5 w i=4
  · simp [h]
  · have diff : (digit5 w i).val≠4 := fun e => h (Fin.ext e)
    simp [h,diff]

end Erdos132.NineMaskEncoding
#print axioms Erdos132.NineMaskEncoding.bits_bound
#print axioms Erdos132.NineMaskEncoding.decode_bit
#print axioms Erdos132.NineMaskEncoding.weight
