import HalfDistance
import DoublePrimeWindow
import ClusterRows

/-! Arbitrarily near-total loss of matching cells in some class of every
injected endomorphism template in a quadrilateral-free graph, on entire bands. -/
namespace Ramsey552.NearlyAllDistance
open Lean.Grind PrincipalColors FiniteGroupImages AffineTranslation FiberDistance

/-- For each prescribed h ≥ 2, some row loses d retained matchings with
(h-1)k ≤ h d + (a+2c+5). Both h and the lower degree cutoff are arbitrary. -/
theorem uncovered (a b c h K:Nat) (twoh:2≤h):
    ∃ k,K≤k ∧ 2≤k ∧ k%2=0 ∧ ∀ (n q t:Nat) (A:Type) [IntModule A] (_N:Numbering A q),
      (k+c+1)^2≤n → n<(k+c+3)^2 → (k+1-a)*q≤n → n≤(q+b)^2 → k≤t → t≤q →
      ∀ (rows:Fin t→Morphism A) (L:Fin t→A) (r s:Fin t→A) (E:Fin t→Fin t→Prop) [DecidableRel E]
      (G:Fin n→Fin n→Prop) (f:DenseTable.Vertex t A→Fin n),
      Std.Symm G → Std.Irrefl G → ¬LiteralFour.HasFour G → (∀ x y,f x=f y→x=y) →
      (∀ i,k≤(List.finRange t).countP (fun j=>decide (E i j))) →
      ∃ i:Fin t,(h-1)*k≤h*losses (translate (fun v j=>(rows v).fn (L j)) r s) G f E i+(a+2*c+5) := by
  let C:=a+2*c+5
  let g:=2*h
  obtain ⟨k,large,two,even,select⟩:=DoublePrimeWindow.uncovered a b c (g*g+2*g) (K+C+1)
  refine ⟨k,by omega,two,even,?_⟩
  intro n q t A _ N lo hi start stop kt tq rows L r s E _ G f sym irr free inj degree
  obtain ⟨range,p,v,big,pv,hp,hv,pd,vd⟩:=select n q lo hi start stop
  have cap:q≤k+C:=by dsimp [C];omega
  let T:=translate (fun i j=>(rows i).fn (L j)) r s
  let H:=Intact T G f
  letI:DecidableRel H:=fun _ _=>Classical.propDecidable _
  let D (i j:Fin t):Prop:=E i j ∧ H i j
  have bound (i:Fin t):losses T G f E i≤t:=by
    unfold losses
    simpa only [List.length_finRange] using (List.countP_le_length (l:=List.finRange t) (p:=_))
  obtain ⟨i,mx⟩:=HalfDistance.max_index (by omega : 0<t) (losses T G f E) bound
  let d:=losses T G f E i
  refine ⟨i,?_⟩
  change (h-1)*k≤h*d+C
  have intact (j:Fin t):k-d≤(List.finRange t).countP (fun u=>decide (D j u)):=by
    have pieces:=EditedRows.split_count (List.finRange t) (fun u=>decide (E j u)) (fun u=>decide (H j u))
    have total:=degree j
    have loss:=mx j
    change (List.finRange t).countP (fun u=>decide (E j u) && !(decide (H j u)))≤d at loss
    have eq:(fun u=>decide (D j u))=(fun u=>decide (E j u) && decide (H j u)):=by
      funext u;by_cases e:E j u <;> by_cases a:H j u <;> simp [D,e,a]
    rw [eq];omega
  have freeT:¬Witness T D:=by
    intro bad
    apply free
    apply EditedFour.lift (DenseTable.Adj (·+·) T D) G sym irr f inj _ bad
    intro x y edge
    exact edge.1.2 x.2 y.2 edge.2
  have many:q/v*(g-1)<t:=by
    have first:=Nat.mul_le_mul_left (q/v) (show 2*(g-1)≤v by omega)
    have second:=Nat.div_mul_le_self q v
    have eq:q/v*(2*(g-1))=2*(q/v*(g-1)):=by grind
    omega
  have high:=ClusterRows.degree_bound N hp hv (by omega : p≠v) pd vd many rows L r s D intact freeT
  have one:=Nat.mul_le_mul_right (q/p) (show g*g≤p by omega)
  have scale:=Nat.mul_div_le q p
  have twice:g*(k-d)=2*(h*(k-d)):=by dsimp [g];grind
  have aggregate:h*(k-d)≤k+C:=by omega
  have finish:=Nat.mul_le_mul_left h (show k≤k-d+d by omega)
  rw [Nat.mul_add] at finish
  have hk:(h-1)*k+k=h*k:=by rw [←Nat.succ_mul,show (h-1).succ=h from by omega]
  omega

#print axioms uncovered
end Ramsey552.NearlyAllDistance
