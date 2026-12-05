import EditedGraph
import LiteralFour

/-! An edited matching-fiber pattern forces a literal four-cycle in any
finite simple graph containing its unedited matching edges. -/
namespace Ramsey552.EditedFour
open Lean.Grind PrincipalColors FiniteGroupImages AffineTranslation

theorem lift {V W:Type} (P:V→V→Prop) (G:W→W→Prop) (sym:Std.Symm G) (irr:Std.Irrefl G)
    (f:V→W) (inj:∀ x y,f x=f y→x=y) (incl:∀ x y,P x y→G (f x) (f y))
    (h:EditedGraph.Repeated P):LiteralFour.HasFour G := by
  apply Classical.byContradiction
  intro free
  obtain ⟨x,y,z,w,xy,zw,xz,yz,xw,yw⟩:=h
  have eq:=LiteralFour.unique_of_no_four sym irr free (fun e=>xy (inj _ _ e))
    (incl _ _ xz) (incl _ _ yz) (incl _ _ xw) (incl _ _ yw)
  exact zw (inj z w eq)

/-- The conclusion concerns an arbitrary simple graph on exactly Fin n
vertices. An injection locates the fiber-pattern vertices inside it. -/
theorem uncovered (a b c K:Nat):
    ∃ k,K≤k ∧ 2≤k ∧ k%2=0 ∧ ∀ (n q t d:Nat) (A:Type) [IntModule A] (_N:Numbering A q),
      (k+c+1)^2≤n → n<(k+c+3)^2 → (k+1-a)*q≤n → n≤(q+b)^2 → k≤t → t≤q →
      4*d+3*(a+2*c+5)<k →
      ∀ (rows:Fin t→Morphism A) (L:Fin t→A) (r s:Fin t→A)
      (E H:Fin t→Fin t→Prop) [DecidableRel E] [DecidableRel H]
      (G:Fin n→Fin n→Prop) (f:DenseTable.Vertex t A→Fin n),Std.Symm G → Std.Irrefl G →
      (∀ x y,f x=f y→x=y) →
      (∀ i,k≤(List.finRange t).countP (fun j=>decide (E i j))) →
      (∀ i,(List.finRange t).countP (fun j=>decide (E i j) && !(decide (H i j)))≤d) →
      (∀ x y:DenseTable.Vertex t A,E x.1 y.1 → H x.1 y.1 →
        x.2+y.2=translate (fun i j=>(rows i).fn (L j)) r s x.1 y.1 → G (f x) (f y)) →
      LiteralFour.HasFour G := by
  obtain ⟨k,large,two,even,all⟩:=EditedGraph.uncovered.{0} a b c K
  refine ⟨k,large,two,even,?_⟩
  intro n q t d A _ N lo hi start stop kt tq budget rows L r s E H _ _ G f sym irr inj degree errors keep
  let P (x y:DenseTable.Vertex t A):Prop:=G (f x) (f y)
  exact lift P G sym irr f inj (fun _ _ h=>h) (all n q t d A N lo hi start stop kt tq budget
    rows L r s E H P degree errors keep)

#print axioms lift
#print axioms uncovered
end Ramsey552.EditedFour
