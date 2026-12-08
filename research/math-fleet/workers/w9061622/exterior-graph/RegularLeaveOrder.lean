module
public import RawSquareDegrees
import all RawSquareDegrees
@[expose] public section
namespace Erdos552.RawSquareHost
open ExteriorGraph
variable {n k : Nat}

/-- The number of vertices sharing no common neighbor with any fixed vertex
of a k-regular C4-free graph is determined by its order and degree. -/
theorem regular_leave_count (G : Graph n) (regular : ∀ v, degree G v=k) (u : Fin n) :
    k*k+finiteSum (leave G u)+1=n+k := by
  have row := congrArg (fun M => finiteSum (M u)) (host_square G)
  change finiteSum (fun v =>
    (product (adjacency G) (adjacency G) u v+leave G u v)+(if u=v then 1 else 0))=
    finiteSum (fun v => 1+(if u=v then degree G u else 0)) at row
  have delta (c : Nat) : finiteSum (fun v => if u=v then c else 0)=c := by
    simpa only [eq_comm] using select_sum u c
  simp only [sum_add,delta,sum_const,Nat.mul_one,regular] at row
  have walks : finiteSum (fun v => product (adjacency G) (adjacency G) u v)=k*k := by
    unfold product
    rw [sum_swap]
    have collapse (w : Fin n) :
        finiteSum (fun v => adjacency G u w * adjacency G w v) = k*adjacency G u w := by
      rw [sum_scale]
      change adjacency G u w*degree G w=_
      rw [regular,Nat.mul_comm]
    rw [sum_congr collapse,sum_scale]
    change k*degree G u=k*k
    rw [regular]
  rw [walks] at row
  exact row

/-- A whole four-cycle in the leave of a regular host can occur only at
order k(k−1)+3. This also applies to even k. -/
theorem regular_square_order (G : Graph n) (regular : ∀ v, degree G v=k) (S : Square G) :
    n+k=k*k+3 := by
  have row := regular_leave_count G regular (S.core 0)
  have two : finiteSum (leave G (S.core 0))=2 := by
    rw [sum_congr (leave_row S 0),sum_add,sum_delta,sum_delta]
  omega

#print axioms regular_leave_count
#print axioms regular_square_order
end Erdos552.RawSquareHost
