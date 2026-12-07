import PhysicalMinorCertificate

namespace Erdos132.PhysicalCensusLaws
open Erdos132.PhysicalMinorCertificate

abbrev V := Fin 10

def bitInt (b : Bool) : Int := if b then 1 else 0
def Star (E : V→V→Bool) := ∃c,∀a b,E a b=true→a=c ∨ b=c
abbrev Common (E : V→V→Bool) (p q : V) := {a : V // E p a=false ∧ E q a=false}

/-- These local statements concern the original labelled points of the
entire configuration. The determinant table may use repeated row or column
labels, so its lists of indices need no independence assumption. -/
structure Laws (E : V→V→Bool) : Prop where
  sym : ∀a b,E a b=E b a
  ir : ∀a,E a a=false
  minor_zero : ∀o : V,∀row col : Fin 5→V,∀tab : Nat→Nat→Int,
    (∀i j : Fin 5,tab i.val j.val=bitInt (E (row i) o)+
      bitInt (E (col j) o)-bitInt (E (row i) (col j)))→det5 tab%3=0
  four : ∀a b c d,E a b=true→E a c=true→E a d=true→E b c=true→E b d=true→E c d=true→False
  two : ∀a b c p q,a≠b→a≠c→b≠c→p≠q→E a b=false→E a c=false→E b c=false→
    (∀i,i=a ∨ i=b ∨ i=c→∀j,j=p ∨ j=q→E i j=true)→False
  common : ∀p q,p≠q→E p q=false→
    (∀a b c : Common E p q,E a.val b.val=true→E b.val c.val=true→E a.val c.val=true→False) ∧
    (∀a b c d : Common E p q,E a.val b.val=true→E c.val d.val=true→
      (E a.val c.val=true ∧ E b.val d.val=true) ∨ (E a.val d.val=true ∧ E b.val c.val=true))
  pendant : ∀a b c h,a≠b→a≠c→b≠c→b≠h→c≠h→
    (∀j,E a j=true↔j=h)→(∀j,E b j=true↔j=h)→(∀j,E c j=true↔j=h)→Star E

end Erdos132.PhysicalCensusLaws
