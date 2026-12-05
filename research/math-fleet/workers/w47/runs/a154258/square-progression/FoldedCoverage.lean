module
prelude
public import ResidueCover
public import FiftyBase
import Init.Omega
import Init.RCases

@[expose] public section
namespace A154258.SquareProgression
open A154258.FiftyCore

def reduceBlocks (m : Nat) : Nat → Nat → Nat → Nat
  | 0, _, P => P
  | k+1, d, P => reduceBlocks m k (d+d) (P ||| (P >>> (m*d)))

theorem reduceBlocks_witness {m k d P j : Nat}
    (bit : (reduceBlocks m k d P).testBit j = true) :
    ∃ p, P.testBit p = true ∧ p%m=j%m := by
  induction k generalizing d P j with
  | zero => exact ⟨j,bit,rfl⟩
  | succ k ih =>
    obtain ⟨y,hy,he⟩ := ih bit
    simp only [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftRight] at hy
    rcases hy with h | h
    · exact ⟨y,h,he⟩
    · exact ⟨_,h,by simpa only [Nat.add_comm y, Nat.mul_comm m, Nat.add_mul_mod_self_left,
        Nat.mul_add_mod_self_left, Nat.mul_add_mod_self_right, Nat.add_mul_mod_self_right] using he⟩

def squareRows : List (Nat × Nat) :=
  (List.range 71).map (fun i => (i+2, (fibPair (i+2)).1^2))

def squareCover (P m : Nat) : Nat :=
  sumResidues m (reduceBlocks m 14 1 P) squareRows

def coverCheck (P m : Nat) : Bool :=
  decide (squareCover P m &&& (2^m-1) = 2^m-1)

theorem fromCheck {P m r : Nat} (hr : r<m) (full : coverCheck P m = true) :
    ∃ p t, P.testBit p = true ∧ 2 ≤ t ∧ t ≤ 72 ∧ (p+(fibPair t).1^2)%m=r := by
  have hf : squareCover P m &&& (2^m-1) = 2^m-1 := of_decide_eq_true full
  obtain ⟨row,member,j,_,hj,eq⟩ := sum_witness hr (coverage_bit hr hf)
  obtain ⟨p,hp,hmod⟩ := reduceBlocks_witness hj
  obtain ⟨i,hi,hrow⟩ := List.mem_map.mp member
  have hi' := List.mem_range.mp hi
  subst row
  refine ⟨p,i+2,hp,by omega,by omega,?_⟩
  change (j+(fibPair (i+2)).1^2)%m=r at eq
  simpa only [← Nat.mod_add_mod p m, hmod, Nat.mod_add_mod] using eq

end A154258.SquareProgression
#print axioms A154258.SquareProgression.reduceBlocks_witness
#print axioms A154258.SquareProgression.fromCheck
