import DisruptedEdges
import DoublePrimeWindow
import HalfDistance

/-! Quantitative edit distance in individual directed matching incidences
from any four-cycle-free graph to a family of endomorphism-based lifts. -/
namespace Ramsey552.EdgeDistanceBand
open Lean.Grind PrincipalColors FiniteGroupImages AffineTranslation DisruptedEdges

theorem uncovered (a b c h K:Nat) (twoh:2≤h):
    ∃ k,K≤k ∧ 2≤k ∧ k%2=0 ∧ ∀ (n q t:Nat) (A:Type) [IntModule A] (_N:Numbering A q),
      (k+c+1)^2≤n → n<(k+c+3)^2 → (k+1-a)*q≤n → n≤(q+b)^2 → k≤t → t≤q →
      ∀ (rows:Fin t→Morphism A) (L:Fin t→A) (r s:Fin t→A) (E:Fin t→Fin t→Prop) [DecidableRel E]
      (G:Fin n→Fin n→Prop) (f:DenseTable.Vertex t A→Fin n),
      Std.Symm G → Std.Irrefl G → ¬LiteralFour.HasFour G → (∀ x y,f x=f y→x=y) →
      (∀ i,k≤(List.finRange t).countP (fun j=>decide (E i j))) →
      ∃ i:Fin t,(h-1)*(k*q)≤h*lost _N (translate (fun v j=>(rows v).fn (L j)) r s) G f E i+(a+2*c+5)*q := by
  let C:=a+2*c+5
  let g:=2*h
  obtain ⟨k,large,two,even,select⟩:=DoublePrimeWindow.uncovered a b c (g*g+2*g) (K+C+1)
  refine ⟨k,by omega,two,even,?_⟩
  intro n q t A _ N lo hi start stop kt tq rows L r s E _ G f sym irr free inj degree
  obtain ⟨range,p,v,big,pv,hp,hv,pd,vd⟩:=select n q lo hi start stop
  have cap:q≤k+C:=by dsimp [C];omega
  let T:=translate (fun i j=>(rows i).fn (L j)) r s
  have bound (i:Fin t):lost N T G f E i≤t*q:=by
    unfold lost
    simpa only [slots,EdgeGrid.size,List.length_finRange] using
      (List.countP_le_length (l:=slots t q) (p:=_))
  obtain ⟨i,mx⟩:=HalfDistance.max_index (by omega : 0<t) (lost N T G f E) bound
  let d:=lost N T G f E i
  refine ⟨i,?_⟩
  change (h-1)*(k*q)≤h*d+C*q
  have occupied (j:Fin t):k*q-d≤(slots t q).countP (fun z=>decide (E j z.1) && present N T G f j z):=by
    have pieces:=EditedRows.split_count (slots t q) (fun z=>decide (E j z.1)) (present N T G f j)
    have total:=Nat.mul_le_mul_right q (degree j)
    have cells:(slots t q).countP (fun z=>decide (E j z.1))=(List.finRange t).countP (fun u=>decide (E j u))*q:=by
      simpa only [slots,List.length_finRange] using EdgeGrid.row_count (List.finRange t) (List.finRange q) (fun u=>decide (E j u))
    rw [cells] at pieces
    have loss:=mx j
    change (slots t q).countP (fun z=>decide (E j z.1) && !(present N T G f j z))≤d at loss
    omega
  have many:q/v*(g-1)<t:=by
    have first:=Nat.mul_le_mul_left (q/v) (show 2*(g-1)≤v by omega)
    have second:=Nat.div_mul_le_self q v
    have eq:q/v*(2*(g-1))=2*(q/v*(g-1)):=by grind
    omega
  have high:=occupied_bound N hp hv (by omega : p≠v) pd vd many rows L r s E G f sym irr free inj occupied
  have a1:=Nat.mul_le_mul_right (q/p) (show g*g≤p by omega)
  have a2:=Nat.mul_div_le q p
  have a3:=Nat.mul_le_mul_left q (Nat.le_trans a1 a2)
  have eq:g*g*(q*(q/p))=q*(g*g*(q/p)):=by grind
  have capq:=Nat.mul_le_mul_right q cap
  have tq':=Nat.mul_le_mul_right q tq
  rw [Nat.add_mul] at capq
  have twice:g*(k*q-d)=2*(h*(k*q-d)):=by dsimp [g];grind
  have aggregate:h*(k*q-d)≤k*q+C*q:=by omega
  have finish:=Nat.mul_le_mul_left h (show k*q≤k*q-d+d by omega)
  rw [Nat.mul_add] at finish
  have hk:(h-1)*(k*q)+k*q=h*(k*q):=by rw [←Nat.succ_mul,show (h-1).succ=h from by omega]
  omega

#print axioms uncovered
end Ramsey552.EdgeDistanceBand
