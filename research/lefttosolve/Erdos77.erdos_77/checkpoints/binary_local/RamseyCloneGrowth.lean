prelude
import RamseyCloneCyclic

namespace Erdos77CloneBarrier

open Erdos77ExtensionRows (Table Mask size Monochrome)

/-- The old graph may change and be relabeled at every scale. -/
def CyclicStep (k n m : Nat) : Prop := ∃ (G : Table) (A B p d : Mask),
  Circulant n G ∧ Monochrome n G true A ∧ size n A=k ∧
  Monochrome n G false B ∧ size n B=k ∧ SafeLift n k G p d true ∧
  SafeLift n k G p d false ∧ m=n+size n p

theorem step_ratio {k n m : Nat} (pos : 0<k) (step : CyclicStep k n m) :
    k*m≤(k+2)*n := by
  obtain ⟨G,A,B,p,d,cyclic,red,ra,blue,bb,Rs,Bs,sz⟩:=step
  have gain:=circulant_gain n k G A B p d pos cyclic red ra blue bb Rs Bs
  rw [sz,Nat.mul_add,Nat.add_mul,Nat.two_mul]; omega

/-- Integer form of the exact telescoping product of the factors (k+2)/k. -/
theorem telescope (N : Nat→Nat) (a : Nat) (positive : 0<a)
    (step : ∀k,a≤k → k*N (k+1)≤(k+2)*N k) (t : Nat) :
    a*(a+1)*N (a+t)≤(a+t)*(a+t+1)*N a := by
  induction t with
  | zero => exact Nat.le_refl _
  | succ t ih =>
    let k:=a+t
    have p:0<k:=by dsimp [k]; omega
    have h:=step k (by dsimp [k]; omega)
    change a*(a+1)*N (k+1)≤(k+1)*(k+2)*N a
    apply Nat.le_of_mul_le_mul_left (c:=k) _ p
    calc
      k*(a*(a+1)*N (k+1))=a*(a+1)*(k*N (k+1)) := Nat.mul_left_comm _ _ _
      _ ≤ a*(a+1)*((k+2)*N k) := Nat.mul_le_mul_left _ h
      _ = (k+2)*(a*(a+1)*N k) := Nat.mul_left_comm _ _ _
      _ ≤ (k+2)*(k*(k+1)*N a) := Nat.mul_le_mul_left _ ih
      _ = k*((k+1)*(k+2)*N a) := by
        rw [Nat.mul_assoc k (k+1) (N a),Nat.mul_left_comm (k+2) k,
          Nat.mul_left_comm (k+2) (k+1),Nat.mul_assoc (k+1) (k+2)]

/-- Throughout a series of cyclic one-step twin extensions, doubling the
forbidden size parameter can multiply the graph order by at most four. -/
theorem cyclic_doubling_bound (N : Nat→Nat) (a : Nat) (positive : 0<a)
    (steps : ∀k, a≤k → k<a+a → CyclicStep k (N k) (N (k+1))) :
    N (a+a)≤4*N a := by
  let capped : Nat→Nat := fun k => if k≤a+a then N k else N (a+a)
  have each (k : Nat) (le:a≤k) : k*capped (k+1)≤(k+2)*capped k := by
    by_cases before:k<a+a
    · have left:k+1≤a+a:=by omega
      have right:k≤a+a:=by omega
      simpa [capped,left,right] using step_ratio (by omega : 0<k) (steps k le before)
    · by_cases last:k=a+a
      · subst k
        have no:¬a+a+1≤a+a:=by omega
        simp only [capped,if_neg no,if_pos (Nat.le_refl _)]
        exact Nat.mul_le_mul_right _ (by omega)
      · have one:¬k+1≤a+a:=by omega
        have two:¬k≤a+a:=by omega
        simp only [capped,if_neg one,if_neg two]
        exact Nat.mul_le_mul_right _ (by omega)
  have upper:=telescope capped a positive each a
  have here:a≤a+a:=by omega
  simp only [capped,if_pos (Nat.le_refl _),if_pos here] at upper
  apply Nat.le_of_mul_le_mul_left (c:=a*(a+1)) _ (Nat.mul_pos positive (by omega))
  calc
    a*(a+1)*N (a+a)≤(a+a)*(a+a+1)*N a := upper
    _ ≤ (2*a)*(2*(a+1))*N a := by
      rw [Nat.two_mul a]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
    _ = a*(a+1)*(4*N a) := by
      change (2*a)*(2*(a+1))*N a=a*(a+1)*((2*2)*N a)
      simp only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]

end Erdos77CloneBarrier

#print axioms Erdos77CloneBarrier.step_ratio
#print axioms Erdos77CloneBarrier.telescope
#print axioms Erdos77CloneBarrier.cyclic_doubling_bound
