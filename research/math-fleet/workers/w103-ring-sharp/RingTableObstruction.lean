import DenseTable
import RingColors
import ProjectiveFieldBarrier
import Mathlib.FieldTheory.Finite.Basic

/-! Full affine matching lifts over finite commutative rings in the degree bands
of Erdős 552(ii). Class edges and labels are arbitrary. -/
namespace Ramsey552.RingTableObstruction

/-- In a nonfield a dense complete-fiber lift contains a repeated pair of
common neighbors even when the labels and the retained class edges vary. -/
theorem nonfield {R : Type u} [CommRing R] [Fintype R] [Nontrivial R]
    (nf : ¬IsField R) {t k : Nat} (kt : k≤t) (tm : t≤Fintype.card R)
    (density : 3*Fintype.card R<4*k) (L : Fin t→R) (E : Fin t→Fin t→Prop) [DecidableRel E]
    (deg : ∀ i, k≤(List.finRange t).countP (fun j => decide (E i j))) :
    ∃ x y z w : DenseTable.Vertex t R, x≠y ∧ z≠w ∧
      DenseTable.Adj (·+·) (fun a b=>L a*L b) E x z ∧ DenseTable.Adj (·+·) (fun a b=>L a*L b) E y z ∧
      DenseTable.Adj (·+·) (fun a b=>L a*L b) E x w ∧ DenseTable.Adj (·+·) (fun a b=>L a*L b) E y w := by
  obtain ⟨r,s,row,col,hr,hs,rect⟩ := RingColors.of_not_isField nf
  exact DenseTable.witness (0:R) (·+·) (·-·) zero_add sub_add_cancel
    (fun a b=>L a*L b) E (fun i=>row (L i)) (fun i=>col (L i))
    (fun i j u v=>rect (L i) (L j) (L u) (L v)) (by omega) (by omega) deg

/-- Entire arbitrarily high scheduled degree bands exclude these lifts over
*every* nontrivial finite commutative ring, including every finite field. -/
theorem uncovered (a b c K : Nat) :
    ∃ k : Nat, K≤k ∧ 2≤k ∧ k%2=0 ∧ ∀ (n : Nat) (R : Type u) [CommRing R] [Fintype R] [Nontrivial R] (t : Nat),
      (k+c+1)^2≤n → n<(k+c+3)^2 → (k+1-a)*Fintype.card R≤n → n≤(Fintype.card R+b)^2 →
      k≤t → t≤Fintype.card R → ∀ (L : Fin t→R) (E : Fin t→Fin t→Prop) [DecidableRel E],
      (∀ i, k≤(List.finRange t).countP (fun j => decide (E i j))) →
      ∃ x y z w : DenseTable.Vertex t R, x≠y ∧ z≠w ∧
        DenseTable.Adj (·+·) (fun v h=>L v*L h) E x z ∧ DenseTable.Adj (·+·) (fun v h=>L v*L h) E y z ∧
        DenseTable.Adj (·+·) (fun v h=>L v*L h) E x w ∧ DenseTable.Adj (·+·) (fun v h=>L v*L h) E y w := by
  let threshold := K+a+(a+c+2)^2+3*(a+2*c+5)+1
  obtain ⟨k,large,two,even,none⟩ := ProjectiveFieldBarrier.uncovered a b c threshold
  dsimp only [threshold] at large
  refine ⟨k,by omega,two,even,?_⟩
  intro n R ring finite nontrivial t lo hi start stop kt tm L E inst deg
  have nf : ¬IsField R := by
    intro field
    letI : Field R := field.toField
    obtain ⟨p,_,e,hp,card⟩ := FiniteField.card' R
    exact none n (Fintype.card R) lo hi start stop p e (Nat.prime_def.mp hp) card
  have bound := ProjectiveFieldBarrier.field_range (by omega : a≤k) (by omega) lo hi start stop
  exact nonfield nf kt tm (by omega) L E deg

#print axioms nonfield
#print axioms uncovered
end Ramsey552.RingTableObstruction
