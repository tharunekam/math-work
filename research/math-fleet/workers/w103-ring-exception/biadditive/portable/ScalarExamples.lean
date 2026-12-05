import BilinearTable
import ProductRingCore
import FieldWindowCore

/-! A nonsymmetric biadditive table on an order-twelve group with a
different, six-element fiber. -/
namespace Ramsey552.ScalarExamples
open Lean.Grind PrincipalColors BilinearTable

abbrev C:=Fin 2 × Fin 3
abbrev A:=Fin 2 × C
local instance : CommRing C:=ProductRingCore.structureOn (Fin 2) (Fin 3)
local instance : CommRing A:=ProductRingCore.structureOn (Fin 2) C

private def index (x:A):Fin 12:=⟨6*x.1.val+3*x.2.1.val+x.2.2.val,by
  have:=x.1.isLt;have:=x.2.1.isLt;have:=x.2.2.isLt;omega⟩
private def label (i:Fin 12):A:=(⟨(i.val/6)%2,Nat.mod_lt _ (by decide)⟩,
  ⟨(i.val/3)%2,Nat.mod_lt _ (by decide)⟩,⟨i.val%3,Nat.mod_lt _ (by decide)⟩)

def numbering:Numbering A 12 where
  value:=label
  index:=index
  left:=by decide
  right:=by
    have finite:∀ (a b:Fin 2) (c:Fin 3),label (index (a,b,c))=(a,b,c):=by decide
    rintro ⟨a,b,c⟩;exact finite a b c
def table:Map A C where
  value x y:=(x.1*y.2.1,x.2.2*y.2.2)
  add_left x y z:=by
    apply Prod.ext
    · change (x.1+y.1)*z.2.1=x.1*z.2.1+y.1*z.2.1;grind
    · change (x.2.2+y.2.2)*z.2.2=x.2.2*z.2.2+y.2.2*z.2.2;grind
  add_right x y z:=by
    apply Prod.ext
    · change x.1*(y.2.1+z.2.1)=x.1*y.2.1+x.1*z.2.1;grind
    · change x.2.2*(y.2.2+z.2.2)=x.2.2*y.2.2+x.2.2*z.2.2;grind

theorem nonsymmetric : ∃ x y:A,table.value x y≠table.value y x :=
  ⟨(1,0,0),(0,1,0),by decide⟩

theorem obstruction (L M:Fin 12→A) (E:Fin 12→Fin 12→Prop) [DecidableRel E]
    (degree:∀ i,8≤(List.finRange 12).countP (fun j=>decide (E i j))) : Repeated table L M E := by
  apply full_bound numbering (by decide) _ table L M E (by decide : 12+2<2*8) degree
  intro p hp d
  exact FieldWindowCore.coprime_split (u:=3) (v:=4) (by decide) (by decide) (by decide) hp

#print axioms nonsymmetric
#print axioms obstruction
end Ramsey552.ScalarExamples
