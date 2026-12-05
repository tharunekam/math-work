import ColoredTriple

/-! At full order, one pair of rows suffices for two column colors, and
three rows suffice for all larger complementary factors. -/
namespace Ramsey552.FullTableHalf

private theorem alternatives {q r s k : Nat} (size : r*s=q) (r2 : 2≤r) (s2 : 2≤s)
    (small : s≤r) (order : 18≤q) (degree : q+2<2*k) :
    (r<q ∧ q+s<2*k) ∨ (2*r<q ∧ q+3*s<3*k) := by
  by_cases two:s=2
  · subst s
    rw [Nat.mul_comm r 2] at size
    left
    omega
  · have s3 : 3≤s := by omega
    have row := Nat.mul_le_mul_left r s3
    rw [Nat.mul_comm r 3] at row
    have square := Nat.mul_le_mul_right s small
    have six : 6*s≤q+6 := by
      by_cases lo:s≤4
      · omega
      by_cases five:s=5
      · subst s
        omega
      · have hs : 6≤s := by omega
        have mul := Nat.mul_le_mul_right s hs
        omega
    right
    omega

private theorem oriented {R : Type u} {q r s k : Nat} (size : r*s=q) (hr : 2≤r) (hs : 2≤s)
    (small : s≤r) (order : 18≤q) (density : q+2<2*k)
    (zero : R) (add sub : R→R→R) (left : ∀ x, add zero x=x)
    (restore : ∀ x y, add (sub x y) y=x) (table : Fin q→Fin q→R)
    (E : Fin q→Fin q→Prop) [DecidableRel E] (A : Fin q→Fin r) (B : Fin q→Fin s)
    (forward : ∀ i j u v, A i=A j → B u=B v →
      sub (table j u) (table i u)=sub (table j v) (table i v))
    (degree : ∀ i, k≤(List.finRange q).countP (fun j=>decide (E i j))) :
    ∃ x y z w : DenseTable.Vertex q R, x≠y ∧ z≠w ∧
      DenseTable.Adj add table E x z ∧ DenseTable.Adj add table E y z ∧
      DenseTable.Adj add table E x w ∧ DenseTable.Adj add table E y w := by
  rcases alternatives size hr hs small order density with pair|triple
  · exact DenseTable.witness zero add sub left restore table E A B forward pair.1 pair.2 degree
  · obtain ⟨i,j,u,v,ij,uv,ar,ac,iu,ju,iv,jv⟩ := ColoredTriple.rectangle E A B triple.1 triple.2 degree
    exact DenseTable.lift zero add sub left restore table E ij uv iu ju iv jv (forward i j u v ar ac)

/-- A factor-colored full table of order q≥18 has repeated common neighbors
once its minimum degree exceeds (q+2)/2. No assumption on label multiplicities
is needed. -/
theorem witness {R : Type u} {q r s k : Nat} (size : r*s=q) (hr : 2≤r) (hs : 2≤s)
    (order : 18≤q) (density : q+2<2*k)
    (zero : R) (add sub : R→R→R) (left : ∀ x, add zero x=x)
    (restore : ∀ x y, add (sub x y) y=x) (table : Fin q→Fin q→R)
    (E : Fin q→Fin q→Prop) [DecidableRel E] (A : Fin q→Fin r) (B : Fin q→Fin s)
    (forward : ∀ i j u v, A i=A j → B u=B v →
      sub (table j u) (table i u)=sub (table j v) (table i v))
    (backward : ∀ i j u v, B i=B j → A u=A v →
      sub (table j u) (table i u)=sub (table j v) (table i v))
    (degree : ∀ i, k≤(List.finRange q).countP (fun j=>decide (E i j))) :
    ∃ x y z w : DenseTable.Vertex q R, x≠y ∧ z≠w ∧
      DenseTable.Adj add table E x z ∧ DenseTable.Adj add table E y z ∧
      DenseTable.Adj add table E x w ∧ DenseTable.Adj add table E y w := by
  by_cases small:s≤r
  · exact oriented size hr hs small order density zero add sub left restore table E A B forward degree
  · have rev : s*r=q := by rw [Nat.mul_comm,size]
    exact oriented rev hs hr (by omega) order density zero add sub left restore table E B A backward degree

#print axioms witness
end Ramsey552.FullTableHalf
