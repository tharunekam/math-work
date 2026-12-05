import HomRows

/-! Stability of the one-sided obstruction under adversarial edits to entire
matching cells. Only edits on retained edges count toward the error budget. -/
namespace Ramsey552.EditedRows
open Lean.Grind PrincipalColors GroupScalar FiniteGroupImages AffineTranslation

theorem split_count (ls:List V) (P Q:V→Bool) :
    ls.countP P=ls.countP (fun x=>P x && Q x)+ls.countP (fun x=>P x && !(Q x)) := by
  induction ls with
  | nil=>simp
  | cons x ls ih=>cases a:P x <;> cases b:Q x <;> simp [a,b] at * <;> omega

private theorem transfer {A:Type u} [IntModule A] {F G:Fin t→Fin t→A} {E D:Fin t→Fin t→Prop}
    (keep:∀ i j,D i j→E i j ∧ F i j=G i j) (old:Witness F D):Witness G E := by
  have edge {x y:DenseTable.Vertex t A} (h:DenseTable.Adj (·+·) F D x y) : DenseTable.Adj (·+·) G E x y :=
    ⟨(keep _ _ h.1).1,h.2.trans (keep _ _ h.1).2⟩
  obtain ⟨x,y,z,w,xy,zw,xz,yz,xw,yw⟩:=old
  exact ⟨x,y,z,w,xy,zw,edge xz,edge yz,edge xw,edge yw⟩

def BadCount {A:Type u} [DecidableEq A] (F G:Fin t→Fin t→A) (E:Fin t→Fin t→Prop) [DecidableRel E] (i:Fin t):Nat :=
  (List.finRange t).countP (fun j=>decide (E i j) && !(decide (F i j=G i j)))

/-- Arbitrary entries may be edited independently, provided each retained
row has enough unchanged entries. The two row and column labels may differ. -/
theorem robust {q t k d:Nat} {A:Type u} [IntModule A] [DecidableEq A]
    (N:Numbering A q) (two:2≤q) (nonpower:∀ p,Prime p→∀ e,q≠p^e)
    (rows:Fin t→Morphism A) (L:Fin t→A) (r s:Fin t→A) (T:Fin t→Fin t→A)
    (E:Fin t→Fin t→Prop) [DecidableRel E] (many:q<2*t) (dense:2*t+q<4*(k-d))
    (degree:∀ i,k≤(List.finRange t).countP (fun j=>decide (E i j)))
    (errors:∀ i,BadCount (translate (fun a b=>(rows a).fn (L b)) r s) T E i≤d):Witness T E := by
  let F := translate (fun a b=>(rows a).fn (L b)) r s
  let D (i j:Fin t):Prop:=E i j ∧ F i j=T i j
  have retained (i:Fin t):k-d≤(List.finRange t).countP (fun j=>decide (D i j)) := by
    have pieces:=split_count (List.finRange t) (fun j=>decide (E i j)) (fun j=>decide (F i j=T i j))
    have bad:=errors i
    change (List.finRange t).countP (fun j=>decide (E i j) && !(decide (F i j=T i j)))≤d at bad
    have total:=degree i
    have same:(fun j=>decide (D i j))=(fun j=>decide (E i j) && decide (F i j=T i j)) := by
      funext j
      by_cases a:E i j <;> by_cases b:F i j=T i j <;> simp [D,a,b]
    rw [same]
    omega
  apply transfer (F:=F) (D:=D) (fun _ _ h=>h)
  exact HomRows.partial_bound N two nonpower rows L r s D many dense retained

/-- Across each scheduled band, even row-wise errors approaching one quarter
of k cannot eliminate all repeated common neighbors. -/
theorem uncovered (a b c K:Nat):
    ∃ k,K≤k ∧ 2≤k ∧ k%2=0 ∧ ∀ (n q t d:Nat) (A:Type u) [IntModule A] [DecidableEq A] (_N:Numbering A q),
      (k+c+1)^2≤n → n<(k+c+3)^2 → (k+1-a)*q≤n → n≤(q+b)^2 → k≤t → t≤q →
      4*d+3*(a+2*c+5)<k →
      ∀ (rows:Fin t→Morphism A) (L:Fin t→A) (r s:Fin t→A) (T:Fin t→Fin t→A)
      (E:Fin t→Fin t→Prop) [DecidableRel E],
      (∀ i,k≤(List.finRange t).countP (fun j=>decide (E i j))) →
      (∀ i,BadCount (translate (fun v h=>(rows v).fn (L h)) r s) T E i≤d) → Witness T E := by
  let threshold:=K+a+(a+c+2)^2+3*(a+2*c+5)+1
  obtain ⟨k,large,two,even,none⟩:=ProjectiveFieldBarrier.uncovered a b c threshold
  dsimp only [threshold] at large
  refine ⟨k,by omega,two,even,?_⟩
  intro n q t d A _ _ N lo hi start stop kt tq budget rows L r s T E _ degree edits
  have range:=ProjectiveFieldBarrier.field_range (by omega : a≤k) (by omega) lo hi start stop
  exact robust N (by omega) (fun p hp e=>none n q lo hi start stop p e hp) rows L r s T E
    (by omega) (by omega) degree edits

#print axioms robust
#print axioms uncovered
end Ramsey552.EditedRows
