import MostRowsDistance

/-! The proportions of exceptional rows and of surviving matching incidences
both tend to zero along a common sequence of square-root order bands. -/
namespace Ramsey552.GlobalEdgeDistance
open Lean.Grind PrincipalColors FiniteGroupImages AffineTranslation DisruptedEdges FamilyUnion

theorem aggregate (xs:List A) (loss:A→Nat) (h M C:Nat) (pos:0<h)
    (bound:h*xs.countP (fun i=>decide (h*loss i+C<M))≤xs.length):
    (h-1)*(xs.length*M)≤h*(h*sum xs loss+xs.length*C):=by
  let bad (i:A):=decide (h*loss i+C<M)
  have raw (ys:List A):ys.length*M≤h*sum ys loss+ys.length*C+ys.countP bad*M:=by
    induction ys with
    | nil=>simp [sum]
    | cons a ys ih=>
      change (ys.length+1)*M≤h*(loss a+sum ys loss)+(ys.length+1)*C+(a::ys).countP bad*M
      by_cases lt:h*loss a+C<M
      · have flag:bad a=true:=decide_eq_true lt
        simpa only [List.countP_cons,flag,if_true,Nat.add_mul,Nat.one_mul,Nat.mul_add] using
          (show ys.length*M+M≤h*loss a+h*sum ys loss+(ys.length*C+C)+(ys.countP bad*M+M) by omega)
      · have flag:bad a=false:=decide_eq_false lt
        simpa [List.countP_cons,flag,Nat.add_mul,Nat.mul_add] using
          (show ys.length*M+M≤h*loss a+h*sum ys loss+(ys.length*C+C)+ys.countP bad*M by omega)
  have all:=Nat.mul_le_mul_left h (raw xs)
  have control:=Nat.mul_le_mul_right M bound
  change h*xs.countP bad*M≤xs.length*M at control
  have cut:h*(xs.countP bad*M)=h*xs.countP bad*M:=by grind
  have offset:(h-1)*(xs.length*M)+xs.length*M=h*(xs.length*M):=by
    rw [←Nat.succ_mul,show (h-1).succ=h from by omega]
  rw [Nat.mul_add,cut] at all
  omega

theorem uncovered (a b c h K:Nat) (twoh:2≤h):
    ∃ k,K≤k ∧ 2≤k ∧ k%2=0 ∧ ∀ (n q t:Nat) (A:Type) [IntModule A] (N:Numbering A q),
      (k+c+1)^2≤n → n<(k+c+3)^2 → (k+1-a)*q≤n → n≤(q+b)^2 → k≤t → t≤q →
      ∀ (rows:Fin t→Morphism A) (L r s:Fin t→A) (E:Fin t→Fin t→Prop) [DecidableRel E]
      (G:Fin n→Fin n→Prop) (f:DenseTable.Vertex t A→Fin n),
      Std.Symm G → Std.Irrefl G → ¬LiteralFour.HasFour G → (∀ x y,f x=f y→x=y) →
      (∀ i,k≤(List.finRange t).countP (fun j=>decide (E i j))) →
      (h-1)^2*(t*(k*q))≤h^2*sum (List.finRange t) (lost N
        (translate (fun v j=>(rows v).fn (L j)) r s) G f E)+h*t*((a+2*c+5)*q):=by
  obtain ⟨k,large,two,even,all⟩:=MostRowsDistance.uncovered a b c h K twoh
  refine ⟨k,large,two,even,?_⟩
  intro n q t A _ N lo hi start stop kt tq rows L r s E _ G f sym irr free inj degree
  have cap:=all n q t A N lo hi start stop kt tq rows L r s E G f sym irr free inj degree
  let loss:=lost N (translate (fun v j=>(rows v).fn (L j)) r s) G f E
  have result:=aggregate (List.finRange t) loss h ((h-1)*(k*q)) ((a+2*c+5)*q)
    (by omega) (by simpa only [List.length_finRange] using cap)
  simp only [List.length_finRange] at result
  change _≤h^2*sum (List.finRange t) loss+_
  have left:(h-1)^2*(t*(k*q))=(h-1)*(t*((h-1)*(k*q))):=by grind
  have right:h^2*sum (List.finRange t) loss+h*t*((a+2*c+5)*q)
      =h*(h*sum (List.finRange t) loss+t*((a+2*c+5)*q)):=by grind
  rw [left,right]
  exact result

#print axioms aggregate
#print axioms uncovered
end Ramsey552.GlobalEdgeDistance
