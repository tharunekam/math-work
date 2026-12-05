import EditedRows

/-! Stability for arbitrary adjacency relations: on uncorrupted matching
cells their prescribed edges need only be present. -/
namespace Ramsey552.EditedGraph
open Lean.Grind PrincipalColors GroupScalar FiniteGroupImages AffineTranslation

def Repeated (P:V→V→Prop):Prop:=∃ x y z w,x≠y ∧ z≠w ∧ P x z ∧ P y z ∧ P x w ∧ P y w

theorem obstruction {q t k d:Nat} {A:Type u} [IntModule A] (N:Numbering A q)
    (two:2≤q) (nonpower:∀ p,Prime p→∀ e,q≠p^e) (rows:Fin t→Morphism A) (L:Fin t→A)
    (r s:Fin t→A) (E H:Fin t→Fin t→Prop) [DecidableRel E] [DecidableRel H]
    (P:DenseTable.Vertex t A→DenseTable.Vertex t A→Prop)
    (many:q<2*t) (dense:2*t+q<4*(k-d))
    (degree:∀ i,k≤(List.finRange t).countP (fun j=>decide (E i j)))
    (errors:∀ i,(List.finRange t).countP (fun j=>decide (E i j) && !(decide (H i j)))≤d)
    (keep:∀ x y:DenseTable.Vertex t A,E x.1 y.1 → H x.1 y.1 →
      x.2+y.2=translate (fun i j=>(rows i).fn (L j)) r s x.1 y.1 → P x y):Repeated P := by
  let D (i j:Fin t):Prop:=E i j ∧ H i j
  have good (i:Fin t):k-d≤(List.finRange t).countP (fun j=>decide (D i j)) := by
    have pieces:=EditedRows.split_count (List.finRange t) (fun j=>decide (E i j)) (fun j=>decide (H i j))
    have bad:=errors i
    have count:=degree i
    have same:(fun j=>decide (D i j))=(fun j=>decide (E i j) && decide (H i j)) := by
      funext j;by_cases a:E i j <;> by_cases b:H i j <;> simp [D,a,b]
    rw [same];omega
  let T:=translate (fun i j=>(rows i).fn (L j)) r s
  have each {x y:DenseTable.Vertex t A} (h:DenseTable.Adj (·+·) T D x y):P x y :=
    keep x y h.1.1 h.1.2 h.2
  obtain ⟨x,y,z,w,xy,zw,xz,yz,xw,yw⟩:=HomRows.partial_bound N two nonpower rows L r s D many dense good
  exact ⟨x,y,z,w,xy,zw,each xz,each yz,each xw,each yw⟩

/-- In each selected band, an arbitrary graph relation has repeated common
neighbors if each class row preserves the specified matchings outside a
budget of d retained cells, where 4d+3(a+2c+5)<k. -/
theorem uncovered (a b c K:Nat):
    ∃ k,K≤k ∧ 2≤k ∧ k%2=0 ∧ ∀ (n q t d:Nat) (A:Type u) [IntModule A] (_N:Numbering A q),
      (k+c+1)^2≤n → n<(k+c+3)^2 → (k+1-a)*q≤n → n≤(q+b)^2 → k≤t → t≤q →
      4*d+3*(a+2*c+5)<k →
      ∀ (rows:Fin t→Morphism A) (L:Fin t→A) (r s:Fin t→A)
      (E H:Fin t→Fin t→Prop) [DecidableRel E] [DecidableRel H]
      (P:DenseTable.Vertex t A→DenseTable.Vertex t A→Prop),
      (∀ i,k≤(List.finRange t).countP (fun j=>decide (E i j))) →
      (∀ i,(List.finRange t).countP (fun j=>decide (E i j) && !(decide (H i j)))≤d) →
      (∀ x y:DenseTable.Vertex t A,E x.1 y.1 → H x.1 y.1 →
        x.2+y.2=translate (fun i j=>(rows i).fn (L j)) r s x.1 y.1 → P x y) → Repeated P := by
  let threshold:=K+a+(a+c+2)^2+3*(a+2*c+5)+1
  obtain ⟨k,large,two,even,none⟩:=ProjectiveFieldBarrier.uncovered a b c threshold
  dsimp only [threshold] at large
  refine ⟨k,by omega,two,even,?_⟩
  intro n q t d A _ N lo hi start stop kt tq budget rows L r s E H _ _ P degree edits keep
  have range:=ProjectiveFieldBarrier.field_range (by omega : a≤k) (by omega) lo hi start stop
  exact obstruction N (by omega) (fun p hp e=>none n q lo hi start stop p e hp) rows L r s E H P
    (by omega) (by omega) degree edits keep

#print axioms obstruction
#print axioms uncovered
end Ramsey552.EditedGraph
