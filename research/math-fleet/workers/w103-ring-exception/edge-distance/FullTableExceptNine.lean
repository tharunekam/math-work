import FullTableHalf

/-! The half-order degree bound for full rings has a single small
exceptional cardinality, 9. -/
namespace Ramsey552.FullTableExceptNine

private theorem small_alternatives {q r s k : Nat} (size : r*s=q) (hr : 2≤r) (hs : 2≤s)
    (small : s≤r) (order : q<18) (exception : q≠9) (dense : q+2<2*k) :
    (r<q ∧ q+s<2*k) ∨ (2*r<q ∧ q+3*s<3*k) := by
  have sq := Nat.mul_le_mul_right s small
  have cap : s≤4 := by
    by_cases h:s≤4
    · exact h
    · have bound:=Nat.mul_self_le_mul_self (by omega : 5≤s)
      omega
  by_cases two:s=2
  · subst s
    rw [Nat.mul_comm r 2] at size
    left;omega
  by_cases three:s=3
  · subst s
    rw [Nat.mul_comm r 3] at size
    right;omega
  · have four : s=4 := by omega
    subst s
    rw [Nat.mul_comm r 4] at size
    have sixteen : q=16 := by omega
    right;omega

private theorem small_oriented {R : Type u} {q r s k : Nat} (size : r*s=q) (hr : 2≤r) (hs : 2≤s)
    (small : s≤r) (order : q<18) (exception : q≠9) (density : q+2<2*k)
    (zero : R) (add sub : R→R→R) (left : ∀ x,add zero x=x) (restore : ∀ x y,add (sub x y) y=x)
    (table : Fin q→Fin q→R) (E : Fin q→Fin q→Prop) [DecidableRel E] (A : Fin q→Fin r) (B : Fin q→Fin s)
    (forward : ∀ i j u v, A i=A j → B u=B v → sub (table j u) (table i u)=sub (table j v) (table i v))
    (degree : ∀ i,k≤(List.finRange q).countP (fun j=>decide (E i j))) :
    ∃ x y z w : DenseTable.Vertex q R, x≠y ∧ z≠w ∧
      DenseTable.Adj add table E x z ∧ DenseTable.Adj add table E y z ∧
      DenseTable.Adj add table E x w ∧ DenseTable.Adj add table E y w := by
  rcases small_alternatives size hr hs small order exception density with pair|triple
  · exact DenseTable.witness zero add sub left restore table E A B forward pair.1 pair.2 degree
  · obtain ⟨i,j,u,v,ij,uv,a,b,iu,ju,iv,jv⟩:=ColoredTriple.rectangle E A B triple.1 triple.2 degree
    exact DenseTable.lift zero add sub left restore table E ij uv iu ju iv jv (forward i j u v a b)

/-- For the full table the bound q+2<2k works at all orders except nine,
including q=16. -/
theorem witness {R : Type u} {q r s k : Nat} (size : r*s=q) (hr : 2≤r) (hs : 2≤s)
    (exception : q≠9) (density : q+2<2*k)
    (zero : R) (add sub : R→R→R) (left : ∀ x,add zero x=x) (restore : ∀ x y,add (sub x y) y=x)
    (table : Fin q→Fin q→R) (E : Fin q→Fin q→Prop) [DecidableRel E] (A : Fin q→Fin r) (B : Fin q→Fin s)
    (forward : ∀ i j u v, A i=A j → B u=B v → sub (table j u) (table i u)=sub (table j v) (table i v))
    (backward : ∀ i j u v, B i=B j → A u=A v → sub (table j u) (table i u)=sub (table j v) (table i v))
    (degree : ∀ i,k≤(List.finRange q).countP (fun j=>decide (E i j))) :
    ∃ x y z w : DenseTable.Vertex q R, x≠y ∧ z≠w ∧
      DenseTable.Adj add table E x z ∧ DenseTable.Adj add table E y z ∧
      DenseTable.Adj add table E x w ∧ DenseTable.Adj add table E y w := by
  by_cases large : 18≤q
  · exact FullTableHalf.witness size hr hs large density zero add sub left restore table E A B forward backward degree
  by_cases small : s≤r
  · exact small_oriented size hr hs small (by omega) exception density zero add sub left restore table E A B forward degree
  · have rev : s*r=q := by rw [Nat.mul_comm,size]
    exact small_oriented rev hs hr (by omega) (by omega) exception density zero add sub left restore table E B A backward degree

#print axioms witness
end Ramsey552.FullTableExceptNine
