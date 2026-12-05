import RingSharp
import FullTableHalf

namespace Ramsey552.RingFullHalf

/-- A full-fiber multiplication-table lift over any nonfield finite
commutative ring of order q≥18 with class minimum degree k and q+2<2k
contains two vertices with two common neighbors. -/
theorem nonfield {R : Type u} [CommRing R] [Fintype R] [Nontrivial R]
    (nf : ¬IsField R) {k : Nat} (order : 18≤Fintype.card R) (density : Fintype.card R+2<2*k)
    (L : Fin (Fintype.card R)→R) (E : Fin (Fintype.card R)→Fin (Fintype.card R)→Prop) [DecidableRel E]
    (degree : ∀ i, k≤(List.finRange (Fintype.card R)).countP (fun j=>decide (E i j))) :
    ∃ x y z w : DenseTable.Vertex (Fintype.card R) R, x≠y ∧ z≠w ∧
      DenseTable.Adj (·+·) (fun a b=>L a*L b) E x z ∧ DenseTable.Adj (·+·) (fun a b=>L a*L b) E y z ∧
      DenseTable.Adj (·+·) (fun a b=>L a*L b) E x w ∧ DenseTable.Adj (·+·) (fun a b=>L a*L b) E y w := by
  obtain ⟨a,nz,nu⟩ := RingColors.nonunit_of_not_isField nf
  obtain ⟨r,s,A,B,size,hr,hs,collision⟩ := RingSharp.factor_colors a nz nu
  have difference (x y u v : R) (h : (y-x)*(v-u)=0) : y*u-x*u=y*v-x*v := by
    apply sub_eq_zero.mp
    calc
      (y*u-x*u)-(y*v-x*v) = -((y-x)*(v-u)) := by ring
      _ = 0 := by rw [h,neg_zero]
  refine FullTableHalf.witness size hr hs order density (0:R) (·+·) (·-·)
    zero_add sub_add_cancel (fun i j=>L i*L j) E (fun i=>A (L i)) (fun i=>B (L i)) ?_ ?_ degree
  · exact fun i j u v hA hB=>difference _ _ _ _ (collision (L i) (L j) (L u) (L v) hA hB)
  · intro i j u v hB hA
    apply difference
    rw [mul_comm]
    exact collision (L u) (L v) (L i) (L j) hA hB

#print axioms nonfield
end Ramsey552.RingFullHalf
