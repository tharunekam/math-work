import EdgeDistanceBand
import SubsetOccupied

/-! On selected square-root bands, only a vanishing fraction of rows can
retain a positive fraction of their prescribed matching edges. -/
namespace Ramsey552.MostRowsDistance
open Lean.Grind PrincipalColors FiniteGroupImages AffineTranslation DisruptedEdges

theorem uncovered (a b c h K:Nat) (twoh:2≤h):
    ∃ k,K≤k ∧ 2≤k ∧ k%2=0 ∧ ∀ (n q t:Nat) (A:Type) [IntModule A] (N:Numbering A q),
      (k+c+1)^2≤n → n<(k+c+3)^2 → (k+1-a)*q≤n → n≤(q+b)^2 → k≤t → t≤q →
      ∀ (rows:Fin t→Morphism A) (L:Fin t→A) (r s:Fin t→A) (E:Fin t→Fin t→Prop) [DecidableRel E]
      (G:Fin n→Fin n→Prop) (f:DenseTable.Vertex t A→Fin n),
      Std.Symm G → Std.Irrefl G → ¬LiteralFour.HasFour G → (∀ x y,f x=f y→x=y) →
      (∀ i,k≤(List.finRange t).countP (fun j=>decide (E i j))) →
      h*(List.finRange t).countP (fun i=>decide (h*lost N
        (translate (fun v j=>(rows v).fn (L j)) r s) G f E i+(a+2*c+5)*q<(h-1)*(k*q)))≤t := by
  let C:=a+2*c+5
  let g:=2*h
  obtain ⟨k,large,two,even,select⟩:=DoublePrimeWindow.uncovered a b c (g*g+2*h*(g-1)) (K+C+1)
  refine ⟨k,by omega,two,even,?_⟩
  intro n q t A _ N lo hi start stop kt tq rows L r s E _ G f sym irr free inj degree
  obtain ⟨range,p,v,big,pv,hp,hv,pd,vd⟩:=select n q lo hi start stop
  have cap:q≤k+C:=by dsimp [C];omega
  let T:=translate (fun i j=>(rows i).fn (L j)) r s
  let bad (i:Fin t):=decide (h*lost N T G f E i+C*q<(h-1)*(k*q))
  let xs:=(List.finRange t).filter bad
  let d:=((k+C)*q)/h+1
  have hk:(h-1)*(k*q)+k*q=h*(k*q):=by
    rw [←Nat.succ_mul,show (h-1).succ=h from by omega]
  have full (i:Fin t) (hi:i∈xs):d≤(slots t q).countP (fun z=>decide (E i z.1) && present N T G f i z):=by
    have low:h*lost N T G f E i+C*q<(h-1)*(k*q):=of_decide_eq_true (List.mem_filter.mp hi).2
    have split:=EditedRows.split_count (slots t q) (fun z=>decide (E i z.1)) (present N T G f i)
    have cells:(slots t q).countP (fun z=>decide (E i z.1))=(List.finRange t).countP (fun u=>decide (E i u))*q:=by
      simpa only [slots,List.length_finRange] using EdgeGrid.row_count (List.finRange t) (List.finRange q) (fun u=>decide (E i u))
    rw [cells] at split
    let occ:=(slots t q).countP (fun z=>decide (E i z.1) && present N T G f i z)
    have slotbound:k*q≤occ+lost N T G f E i:=by
      have lower:=Nat.mul_le_mul_right q (degree i)
      change _≤(slots t q).countP _+(slots t q).countP _
      omega
    have scale:=Nat.mul_le_mul_left h slotbound
    rw [Nat.mul_add] at scale
    change ((k+C)*q)/h<occ
    apply (Nat.div_lt_iff_lt_mul (by omega : 0<h)).mpr
    rw [Nat.mul_comm occ h,Nat.add_mul]
    omega
  have limit:xs.length≤q/v*(g-1):=by
    apply Nat.le_of_not_gt
    intro many
    have result:=SubsetOccupied.occupied_bound N hp hv (by omega : p≠v) pd vd xs
      ((List.nodup_finRange t).filter _) many rows L r s E G f sym irr free inj full
    have a1:=Nat.mul_le_mul_right (q/p) (show g*g≤p by omega)
    have a2:=Nat.mul_div_le q p
    have a3:=Nat.mul_le_mul_left q (Nat.le_trans a1 a2)
    have eq:g*g*(q*(q/p))=q*(g*g*(q/p)):=by grind
    have capq:=Nat.mul_le_mul_right q cap
    have tq':=Nat.mul_le_mul_right q tq
    have twice:g*d=2*(h*d):=by dsimp [g];grind
    have too:(k+C)*q<d*h:=(Nat.div_lt_iff_lt_mul (by omega : 0<h)).mp (Nat.lt_succ_self _)
    rw [Nat.mul_comm d h] at too
    omega
  have scale:=Nat.mul_le_mul_left h limit
  have primebound:2*h*(g-1)≤v:=by omega
  have extra:=Nat.mul_le_mul_left (q/v) primebound
  have capv:=Nat.div_mul_le_self q v
  have order:q/v*(2*h*(g-1))=2*(h*(q/v*(g-1))):=by grind
  change h*(List.finRange t).countP bad≤t
  rw [List.countP_eq_length_filter]
  change h*xs.length≤t
  omega

#print axioms uncovered
end Ramsey552.MostRowsDistance
