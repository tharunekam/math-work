import LeaveDegree

/-! At the equality order in the two-path bound, the zero-codegree leave is empty. -/
namespace Ramsey552.EndpointLeave
open CutIncidence EdgePentagons RegularOrders HostDeletion LeaveMatrix

private theorem totalMono (n : Nat) (f g : Nat→Int) (h : ∀ i<n, f i≤g i) :
    total n f ≤ total n g := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    have lo := ih (fun i hi => h i (by omega))
    have hi := h n (by omega)
    simp only [total]; omega

private theorem sumMono {n : Nat} {f g : Fin n→Int} (h : ∀i,f i≤g i) :
    sumF f≤sumF g := by
  apply totalMono
  intro i hi; simp only [dif_pos hi]; exact h _

theorem no_leave {p n : Nat} (size : n=p*p+p+1) (G : Graph (Fin n))
    (reg : Degree G (p+1)) (i j : Fin n) : entry G i j=0 := by
  classical
  have mass := LeaveDegree.leave_total G reg i
  have ns : (n:Int)=(p:Int)*p+p+1 := by
    rw [size,Int.natCast_add,Int.natCast_add,Int.natCast_mul]
    rfl
  have ds : ((p+1:Nat):Int)=(p:Int)+1 := by omega
  rw [ns,ds] at mass
  have zero : sumF (entry G i)=0 := by
    rw [Int.add_mul,Int.mul_add,Int.one_mul,Int.mul_one] at mass; omega
  have nonneg (v : Fin n) : 0≤entry G i v := by unfold entry; split <;> decide
  have lower : entry G i j ≤ sumF (entry G i) := by
    rw [←marker j (entry G i j)] at ⊢
    apply sumMono
    intro v
    by_cases same : v=j
    · subst v;simp
    · simp only [if_neg same]; exact nonneg v
  have lowerZero := nonneg j
  omega

#print axioms no_leave
end Ramsey552.EndpointLeave
