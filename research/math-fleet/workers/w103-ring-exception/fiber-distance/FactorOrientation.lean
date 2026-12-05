import DenseTable
import Init.Data.Nat.Sqrt.Lemmas

/-! The two factors of a finite table can be oriented so that its smaller
color set controls repeated columns. -/
namespace Ramsey552.FactorOrientation

private theorem le_sqrt {a q : Nat} (sq : a*a≤q) : a≤q.sqrt := by
  by_cases bound : a≤q.sqrt
  · exact bound
  · have step : q.sqrt.succ≤a := by omega
    have above := Nat.mul_self_le_mul_self step
    have below := Nat.lt_succ_sqrt q
    omega

/-- Use the larger of two factors as the row colors. Both orientations are
legal whenever twice the number of rows exceeds the ring size and the
available overlap exceeds the square root of the ring size. -/
theorem orient {q r s t k : Nat} (size : r*s=q) (r2 : 2≤r) (s2 : 2≤s)
    (rows : q<2*t) (columns : t+q.sqrt<2*k) :
    (r<t ∧ t+s<2*k) ∨ (s<t ∧ t+r<2*k) := by
  by_cases small : s≤r
  · have half := Nat.mul_le_mul_left r s2
    have sq := Nat.mul_le_mul_right s small
    have root : s≤q.sqrt := le_sqrt (by omega)
    left
    rw [Nat.mul_comm r 2] at half
    omega
  · have small' : r≤s := by omega
    have half := Nat.mul_le_mul_right s r2
    have sq := Nat.mul_le_mul_left r small'
    have root : r≤q.sqrt := le_sqrt (by omega)
    right
    omega

/-- An available square-table rectangle is forced for either orientation
of the two factor colorings under the square-root density bound. -/
theorem witness {R : Type u} {q r s t k : Nat} (size : r*s=q) (r2 : 2≤r) (s2 : 2≤s)
    (rows : q<2*t) (columns : t+q.sqrt<2*k)
    (zero : R) (add sub : R→R→R) (left : ∀ x, add zero x=x)
    (restore : ∀ x y, add (sub x y) y=x) (table : Fin t→Fin t→R)
    (E : Fin t→Fin t→Prop) [DecidableRel E] (A : Fin t→Fin r) (B : Fin t→Fin s)
    (forward : ∀ i j u v, A i=A j → B u=B v →
      sub (table j u) (table i u)=sub (table j v) (table i v))
    (backward : ∀ i j u v, B i=B j → A u=A v →
      sub (table j u) (table i u)=sub (table j v) (table i v))
    (degree : ∀ i, k≤(List.finRange t).countP (fun j=>decide (E i j))) :
    ∃ x y z w : DenseTable.Vertex t R, x≠y ∧ z≠w ∧
      DenseTable.Adj add table E x z ∧ DenseTable.Adj add table E y z ∧
      DenseTable.Adj add table E x w ∧ DenseTable.Adj add table E y w := by
  rcases orient size r2 s2 rows columns with h|h
  · exact DenseTable.witness zero add sub left restore table E A B forward h.1 h.2 degree
  · exact DenseTable.witness zero add sub left restore table E B A backward h.1 h.2 degree

#print axioms orient
#print axioms witness
end Ramsey552.FactorOrientation
