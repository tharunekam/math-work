module
prelude
public import GeometricCeilingOffset

@[expose] public section
namespace Erdos41.GeometricCeilingTail
open GeometricCeilingOffset FiniteOffsetDiagonals

private theorem next (A B E d : Nat) (room : 2*(d+1)≤E) :
    A^2*weight A B E (d+1)=B^2*weight A B E d := by
  have up : B^(2*(d+1))=B^2*B^(2*d) := by rw [←Nat.pow_add]; congr 1; omega
  have down : A^(E-2*d)=A^2*A^(E-2*(d+1)) := by rw [←Nat.pow_add]; congr 1; omega
  unfold weight
  rw [up,down]
  grind

private theorem telescope (a b : Nat) (ab : a≤b) (y : Nat → Nat) (M J : Nat)
    (next : ∀d<M,b*y (d+1)=a*y d) :
    (b-a)*(((List.range (M+1)).map (fun d => J*(orientations d*y d))).sum)+
      2*a*J*y M=(b+a)*J*y 0 := by
  let c := b-a
  have split : a+c=b := by dsimp only [c]; omega
  induction M with
  | zero =>
    simp only [List.range_succ,List.range_zero,List.nil_append,List.map_cons,List.map_nil,
      List.sum_cons,List.sum_nil,Nat.add_zero,orientations,if_true,Nat.one_mul]
    change c*(J*y 0)+2*a*J*y 0=(b+a)*J*y 0
    rw [←split]
    grind
  | succ M ih =>
    have prev := ih (fun d hd => next d (by omega))
    have step := next M (Nat.lt_succ_self M)
    have use : (b-a)*(J*(2*y (M+1)))+2*a*J*y (M+1)=2*a*J*y M := by
      calc
        _ = 2*J*((a+c)*y (M+1)) := by change c*_+_=_; grind
        _ = 2*J*(a*y M) := by rw [split,step]
        _ = _ := by grind
    rw [List.range_succ,List.map_append,List.sum_append]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,
      orientations,Nat.succ_ne_zero,if_false] at *
    rw [Nat.mul_add, Nat.add_assoc, use]
    exact prev

theorem bound (A B E J M : Nat) (ordered : B≤A) (room : 2*M≤E) :
    (A^2-B^2)*(((List.range (M+1)).map (fun d => J*(orientations d*weight A B E d))).sum)
      ≤(A^2+B^2)*J*A^E := by
  have eqn := telescope (B^2) (A^2) (Nat.pow_le_pow_left ordered 2) (weight A B E)
    M J (fun d hd => next A B E d (by omega))
  have z : weight A B E 0=A^E := by simp [weight]
  rw [z] at eqn
  omega

end Erdos41.GeometricCeilingTail
#print axioms Erdos41.GeometricCeilingTail.bound
