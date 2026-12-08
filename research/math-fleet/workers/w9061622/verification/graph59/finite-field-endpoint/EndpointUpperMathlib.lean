import EndpointTrace
import EndpointLeave
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Exclude a (p+1)-regular quadrilateral-free graph at the projective order. -/
namespace Ramsey552.EndpointUpperMathlib
open EdgePentagons RegularOrders HostDeletion
open scoped BigOperators

private theorem sum_total (n : ℕ) (f : ℕ → ℤ) :
    CutIncidence.total n f = ∑ i : Fin n, f i.val := by
  induction n with
  | zero => simp [CutIncidence.total]
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [CutIncidence.total,ih,Fin.val_castSucc,Fin.val_last]

private theorem sum_native {n : ℕ} (f : Fin n → ℤ) : sumF f=∑ i,f i := by
  rw [sumF,sum_total]
  apply Finset.sum_congr rfl
  intro i _
  simp only [dif_pos i.isLt]

private noncomputable def adjacent {n p : ℕ} (G : Graph (Fin n)) : Matrix (Fin n) (Fin n) (ZMod p) :=
  fun i j => (inc G i j : ℤ)

/-- The finite-field trace obstruction applies to the actual graph at equality in the
two-path bound. The adjacency square and its constant row sums are both derived. -/
theorem exclude {p n : ℕ} [Fact p.Prime] (order : n=p*p+p+1) (G : Graph (Fin n)) :
    ¬ Degree G (p+1) := by
  classical
  intro reg
  let A := adjacent (p:=p) G
  let J := EndpointTrace.ones (Fin n) p
  have sq (i j : Fin n) : (A^2) i j =
      ((LeaveMatrix.mul (inc G) (inc G) i j : ℤ) : ZMod p) := by
    rw [pow_two,Matrix.mul_apply,LeaveMatrix.mul,sum_native,Int.cast_sum]
    apply Finset.sum_congr rfl
    intro v _
    change ((inc G i v : ℤ) : ZMod p) * ((inc G v j : ℤ) : ZMod p) = _
    rw [Int.cast_mul]
  have square : A^2=J := by
    ext i j
    rw [sq]
    have iden := LeaveMatrix.identity G reg i j
    rw [EndpointLeave.no_leave order G reg i j,Int.add_zero] at iden
    rw [iden]
    change ((1 + (if i=j then ((p+1 : ℕ) : ℤ)-1 else 0) : ℤ) : ZMod p)=1
    by_cases e : i=j <;> simp [e,Nat.cast_add]
  have stable : A*J=J := by
    ext i j
    have row : sumF (inc G i) = ((p+1 : ℕ) : ℤ) := HostDegrees.degree_fin G reg i
    rw [sum_native] at row
    rw [Matrix.mul_apply]
    change (∑ v : Fin n, ((inc G i v : ℤ) : ZMod p)*1)=1
    simp only [mul_one, ← Int.cast_sum, row, Nat.cast_add, Nat.cast_one]
    rw [Int.cast_add, Int.cast_natCast, Int.cast_one, ZMod.natCast_self, zero_add]
  have zero : Matrix.trace A=0 := by
    unfold Matrix.trace
    apply Finset.sum_eq_zero
    intro i _
    change ((inc G i i : ℤ) : ZMod p)=0
    simp [inc,G.loopless i]
  exact (EndpointTrace.at_order order A square stable) zero

#print axioms exclude
end Ramsey552.EndpointUpperMathlib
