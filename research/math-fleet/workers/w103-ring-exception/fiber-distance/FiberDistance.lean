import EditedFour

/-! A quantitative obstruction phrased directly as missing matchings in
an arbitrary quadrilateral-free graph on Fin n. -/
namespace Ramsey552.FiberDistance
open Lean.Grind PrincipalColors FiniteGroupImages AffineTranslation

def Intact {A:Type} [IntModule A] (T:Fin t→Fin t→A) (G:Fin n→Fin n→Prop)
    (f:DenseTable.Vertex t A→Fin n) (i j:Fin t):Prop :=
  ∀ x y:A,x+y=T i j→G (f (i,x)) (f (j,y))

noncomputable def losses {A:Type} [IntModule A] (T:Fin t→Fin t→A) (G:Fin n→Fin n→Prop)
    (f:DenseTable.Vertex t A→Fin n) (E:Fin t→Fin t→Prop) [DecidableRel E] (i:Fin t):Nat :=
  (List.finRange t).countP (fun j=>decide (E i j) && !(@decide (Intact T G f i j)
    (Classical.propDecidable _)))

/-- Some class of every embedded affine endomorphism pattern loses at
least ceil((k−3(a+2c+5))/4) of its retained perfect matchings. -/
theorem uncovered (a b c K:Nat):
    ∃ k,K≤k ∧ 3*(a+2*c+5)<k ∧ 2≤k ∧ k%2=0 ∧ ∀ (n q t:Nat) (A:Type) [IntModule A] (_N:Numbering A q),
      (k+c+1)^2≤n → n<(k+c+3)^2 → (k+1-a)*q≤n → n≤(q+b)^2 → k≤t → t≤q →
      ∀ (rows:Fin t→Morphism A) (L:Fin t→A) (r s:Fin t→A) (E:Fin t→Fin t→Prop) [DecidableRel E]
      (G:Fin n→Fin n→Prop) (f:DenseTable.Vertex t A→Fin n),
      Std.Symm G → Std.Irrefl G → ¬LiteralFour.HasFour G → (∀ x y,f x=f y→x=y) →
      (∀ i,k≤(List.finRange t).countP (fun j=>decide (E i j))) →
      ∃ i:Fin t,k≤4*losses (translate (fun a b=>(rows a).fn (L b)) r s) G f E i+3*(a+2*c+5) := by
  obtain ⟨k,large,two,even,force⟩:=EditedFour.uncovered a b c (K+3*(a+2*c+5)+1)
  refine ⟨k,by omega,by omega,two,even,?_⟩
  intro n q t A _ N lo hi start stop kt tq rows L r s E _ G f sym irr free inj degree
  let T:=translate (fun a b=>(rows a).fn (L b)) r s
  let H:=Intact T G f
  letI : DecidableRel H:=fun _ _=>Classical.propDecidable _
  let d:=(k-3*(a+2*c+5)-1)/4
  have budget:4*d+3*(a+2*c+5)<k:=by dsimp [d];omega
  apply Classical.byContradiction
  intro absent
  have bound (i:Fin t):losses T G f E i≤d := by
    have no:¬k≤4*losses T G f E i+3*(a+2*c+5):=fun h=>absent ⟨i,h⟩
    dsimp only [d];omega
  apply free
  exact force n q t d A N lo hi start stop kt tq budget rows L r s E H G f sym irr inj degree bound
    (fun x y _ whole edge=>whole x.2 y.2 edge)

#print axioms uncovered
end Ramsey552.FiberDistance
