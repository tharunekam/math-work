module
prelude
public import CrossingScaleGeometry

@[expose] public section
namespace Erdos41.CrossingWeightedSum
open CrossingBoxes CrossingScaleGeometry

def total (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => total f n+f n

theorem family_total {α : Type} (ys : Nat → List α) (L : Nat) :
    (family (List.range L) ys).length=total (fun j => (ys j).length) L := by
  induction L with
  | zero => simp [family,total]
  | succ n ih =>
    rw [List.range_succ]
    change ((List.range n++[n]).flatMap (fun j => (ys j).map (fun t => (j,t)))).length=_
    rw [List.flatMap_append,List.length_append]
    change (family (List.range n) ys).length+_=_
    simp [ih,total]

theorem combine (keep weight : Nat → Nat) (L X K : Nat)
    (each : ∀j,j<L → X≤keep j+K*weight j) :
    L*X≤total keep L+K*total weight L := by
  induction L with
  | zero => simp [total]
  | succ n ih =>
    have prev := ih (fun j hj => each j (by omega))
    have now := each n (by omega)
    rw [Nat.succ_mul,total,total,Nat.mul_add]
    omega

def weight (L M j : Nat) := width L M j*offsets L j

theorem geometric_step (L M j : Nat) (lt : j<L) : 4*weight L M (j+1)=weight L M j := by
  have exp : L-j=(L-(j+1))+1 := by omega
  dsimp only [weight,width,offsets]
  rw [exp,Nat.pow_succ 4 j,Nat.pow_succ 16 (L-(j+1))]
  grind only

theorem geometric_sum (L M : Nat) : total (weight L M) L≤2*weight L M 0 := by
  have telescope (n : Nat) (le : n≤L) :
      total (weight L M) n+2*weight L M n≤2*weight L M 0 := by
    induction n with
    | zero => simp [total]
    | succ n ih =>
      have prev := ih (by omega)
      have step := geometric_step L M n (by omega)
      rw [total]
      omega
  have sum := telescope L (Nat.le_refl L)
  omega

theorem volume_eq (L M : Nat) : volume L M=base L M*weight L M 0 := by
  dsimp only [volume,weight,width,offsets]
  rw [Nat.pow_zero,Nat.mul_one,Nat.sub_zero,Nat.mul_assoc]

theorem weight_pos {L M : Nat} (mp : 0<M) : 0<weight L M 0 :=
  Nat.mul_pos (positive mp _) (Nat.pow_pos (by decide : 0<16))

end Erdos41.CrossingWeightedSum
#print axioms Erdos41.CrossingWeightedSum.geometric_sum
#print axioms Erdos41.CrossingWeightedSum.combine
