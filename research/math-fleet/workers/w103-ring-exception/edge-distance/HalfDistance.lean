import LargePrimeRows
import LargePrimeWindow
import FiberDistance

/-! Quantitative loss of intact matching cells in arbitrary four-cycle-free
graphs, for every fixed proportion strictly below one half. -/
namespace Ramsey552.HalfDistance
open Lean.Grind PrincipalColors GroupScalar FiniteGroupImages AffineTranslation FiberDistance

theorem max_index {t B:Nat} (pos:0<t) (f:Fin t→Nat) (bound:∀ i,f i≤B):
    ∃ i,∀ j,f j≤f i := by
  obtain ⟨m,all,least⟩:=GroupScalar.least (P:=fun d=>∀ i,f i≤d) (bound:=B) bound
  by_cases zero:m=0
  · exact ⟨⟨0,pos⟩,fun j=>by have:=all j;omega⟩
  apply Classical.byContradiction
  intro none
  have small (i:Fin t):f i≤m-1:=by
    have top:=all i
    by_cases hit:f i=m
    · exact False.elim (none ⟨i,fun j=>hit ▸ all j⟩)
    · omega
  have bad:=least (m-1) small
  omega

/-- At some class, the number d of missing matching cells satisfies
    2 h d + (h+1)(a+2c+5) >= (h-1) k.
The multiplier h may be prescribed before choosing the whole even-degree band. -/
theorem uncovered (a b c h K:Nat) (twoh:2≤h):
    ∃ k,K≤k ∧ 2≤k ∧ k%2=0 ∧ ∀ (n q t:Nat) (A:Type) [IntModule A] (_N:Numbering A q),
      (k+c+1)^2≤n → n<(k+c+3)^2 → (k+1-a)*q≤n → n≤(q+b)^2 → k≤t → t≤q →
      ∀ (rows:Fin t→Morphism A) (L:Fin t→A) (r s:Fin t→A) (E:Fin t→Fin t→Prop) [DecidableRel E]
      (G:Fin n→Fin n→Prop) (f:DenseTable.Vertex t A→Fin n),
      Std.Symm G → Std.Irrefl G → ¬LiteralFour.HasFour G → (∀ x y,f x=f y→x=y) →
      (∀ i,k≤(List.finRange t).countP (fun j=>decide (E i j))) →
      ∃ i:Fin t,(h-1)*k≤2*h*losses (translate (fun v j=>(rows v).fn (L j)) r s) G f E i+(h+1)*(a+2*c+5) := by
  let C:=a+2*c+5
  obtain ⟨k,large,two,even,choose⟩:=LargePrimeWindow.uncovered a b c h (K+C+1)
  refine ⟨k,by omega,two,even,?_⟩
  intro n q t A _ N lo hi start stop kt tq rows L r s E _ G f sym irr free inj deg
  obtain ⟨range,p,big,hp,div,np⟩:=choose n q lo hi start stop
  have cap:q≤k+C:=by dsimp [C];omega
  let T:=translate (fun i j=>(rows i).fn (L j)) r s
  let H:=Intact T G f
  letI:DecidableRel H:=fun _ _=>Classical.propDecidable _
  let D (i j:Fin t):Prop:=E i j ∧ H i j
  have bound (i:Fin t):losses T G f E i≤t:=by
    unfold losses
    simpa only [List.length_finRange] using (List.countP_le_length (l:=List.finRange t) (p:=_))
  obtain ⟨i,mx⟩:=max_index (by omega : 0<t) (losses T G f E) bound
  let d:=losses T G f E i
  refine ⟨i,?_⟩
  change (h-1)*k≤2*h*d+(h+1)*C
  apply Nat.le_of_not_gt
  intro fail
  have hk:(h-1)*k+k=h*k:=by rw [←Nat.succ_mul, show (h-1).succ=h from by omega]
  have cd:(h+1)*C=h*C+C:=Nat.succ_mul h C
  have dk:d<k:=by
    by_cases safe:d<k
    · exact safe
    have mult:=Nat.mul_le_mul_left h (show k≤d by omega)
    have eq:2*h*d=2*(h*d):=by grind
    omega
  have retained (j:Fin t):k-d≤(List.finRange t).countP (fun v=>decide (D j v)):=by
    have pieces:=EditedRows.split_count (List.finRange t) (fun v=>decide (E j v)) (fun v=>decide (H j v))
    have total:=deg j
    have loss:=mx j
    change (List.finRange t).countP (fun v=>decide (E j v) && !(decide (H j v)))≤d at loss
    have eq:(fun v=>decide (D j v))=(fun v=>decide (E j v) && decide (H j v)):=by
      funext v;by_cases e:E j v <;> by_cases a:H j v <;> simp [D,e,a]
    rw [eq];omega
  have scaled:=Nat.mul_le_mul_left h (show t≤k+C by omega)
  rw [Nat.mul_add] at scaled
  have remain:(k-d)+d=k:=Nat.sub_add_cancel (by omega)
  have scaleEq:h*(2*(k-d))+2*h*d=2*(h*k):=by
    calc
      _=2*h*((k-d)+d):=by grind
      _=2*(h*k):=by rw [remain];grind
  have dense:h*t+q<h*(2*(k-d)):=by omega
  have w:=LargePrimeRows.witness N hp div np (by omega : h≤p) rows L r s D (by omega) dense retained
  apply free
  apply EditedFour.lift (DenseTable.Adj (·+·) T D) G sym irr f inj _ w
  intro v j edge
  exact edge.1.2 v.2 j.2 edge.2

#print axioms max_index
#print axioms uncovered
end Ramsey552.HalfDistance
