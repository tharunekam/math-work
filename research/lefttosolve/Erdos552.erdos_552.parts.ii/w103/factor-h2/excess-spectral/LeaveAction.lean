import LeaveMatrix

/-! Apply the graph identities to integral vectors. -/
namespace Ramsey552.LeaveAction
open EdgePentagons RegularOrders HostDeletion LeaveMatrix

def act {n : Nat} (A : Mat n) (f : Fin n→Int) (v : Fin n) := sumF (fun z=>A v z*f z)

theorem scale {n : Nat} (A : Mat n) (f : Fin n→Int) (c : Int) (v : Fin n) :
    act A (fun z=>c*f z) v=c*act A f v := by
  unfold act
  rw [←sum_left_mul]
  congr 1;funext z;grind

private theorem right_scale {n : Nat} (c : Int) (f : Fin n→Int) :
    sumF f*c=sumF (fun i=>f i*c) := by
  rw [Int.mul_comm,←sum_left_mul];congr 1;funext i;rw [Int.mul_comm]

theorem composition {n : Nat} (A B : Mat n) (f : Fin n→Int) (v : Fin n) :
    act (mul A B) f v=act A (act B f) v := by
  unfold act mul
  simp only [right_scale]
  rw [sum_exchange]
  congr 1;funext u
  rw [←sum_left_mul]
  congr 1;funext z;grind

theorem commute_vector {n k : Nat} (G : Graph (Fin n)) (reg : Degree G k) (f : Fin n→Int)
    (v : Fin n) : act (entry G) (act (inc G) f) v=act (inc G) (act (entry G) f) v := by
  rw [←composition,←composition]
  have matrices : mul (entry G) (inc G)=mul (inc G) (entry G) :=
    funext (fun x=>funext (fun y=>(commute G reg x y).symm))
  rw [matrices]

theorem identity_vector {n k : Nat} (G : Graph (Fin n)) (reg : Degree G k) (f : Fin n→Int)
    (v : Fin n) :
    act (inc G) (act (inc G) f) v+act (entry G) f v=sumF f+((k:Int)-1)*f v := by
  rw [←composition]
  unfold act
  rw [←sum_add]
  have pt (z : Fin n) : mul (inc G) (inc G) v z*f z+entry G v z*f z=
      f z+(if z=v then ((k:Int)-1)*f v else 0) := by
    rw [←Int.add_mul,identity G reg]
    by_cases e:z=v
    · subst z;simp [Int.add_mul]
    · simp [e,Ne.symm e]
  simp only [pt,sum_add,marker]

#print axioms commute_vector
#print axioms identity_vector
end Ramsey552.LeaveAction
