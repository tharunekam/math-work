import Std

namespace EricksonFamily

/-- The second parameter counts distinct internal colors on n vertices.
Each block changes the rainbow count by its stated deficit. -/
def Spec (n k : Nat) : Prop :=
  ∃ a b e d : Nat, 4*a+6*b+7*e+8*d ≤ n ∧
    k+3*a+8*b+14*e+21*d = n*(n-1)/2

def triangle (n : Nat) : Nat := n*(n-1)/2

theorem triangle_succ (n : Nat) : triangle (n+1) = triangle n+n := by
  cases n with
  | zero => rfl
  | succ v =>
    change (v+1+1)*(v+1)/2 = (v+1)*v/2+(v+1)
    have alg : (v+1+1)*(v+1)=(v+1)*v+2*(v+1) := by
      calc
        _ = v*(v+1)+2*(v+1) := by rw [show v+1+1=v+2 by omega,Nat.add_mul]
        _ = _ := by rw [Nat.mul_comm v (v+1)]
    rw [alg]
    omega

theorem triangle_sum (n m : Nat) :
    triangle (n+m) = triangle n + triangle m + n*m := by
  induction m with
  | zero => simp [triangle]
  | succ m ih =>
    rw [Nat.add_succ,triangle_succ,ih,triangle_succ,Nat.mul_succ]
    omega

theorem spec_rainbow (n : Nat) : Spec n (triangle n) :=
  ⟨0,0,0,0,by simp,by simp [triangle]⟩

theorem spec_join {n k m l : Nat} (left : Spec n k) (right : Spec m l) :
    Spec (n+m) (k+l+n*m) := by
  obtain ⟨a,b,e,d,cap,eq⟩ := left
  obtain ⟨a',b',e',d',cap',eq'⟩ := right
  have total := triangle_sum n m
  unfold triangle at total
  refine ⟨a+a',b+b',e+e',d+d',?_,?_⟩ <;> simp only [Nat.mul_add] <;> omega

end EricksonFamily
