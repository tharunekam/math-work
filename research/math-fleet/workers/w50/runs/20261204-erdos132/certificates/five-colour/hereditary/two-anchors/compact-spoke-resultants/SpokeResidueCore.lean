import FourSpokeCertificateCore

namespace Erdos132.SpokeResidueCore
open Erdos132.IntegerPolynomialTape

def modValue (p u : Nat) : Row→Int
  | []=>0
  | c::r=>(c+(u:Int)*modValue p u r)%(p:Int)

def flatten (p u : Nat) (t : Table) : Row:=t.map (modValue p u)

def zeroList (p : Nat) (r : Row) : Bool:=r.all (fun x=>x%(p:Int)==0)

structure SmallDual where
  left : Row
  right : Row
  deriving Repr, Inhabited

def tested (p u : Nat) (f e : Table) (df : Nat) (w : SmallDual) : Bool :=
  let a:=flatten p u f
  let b:=flatten p u e
  decide (f.length≤df+1) && (decide (df≠0) &&
   (decide (modValue p u (f[df]?.getD [])%(p:Int)≠0) &&
    zeroList p (add (add (mul w.left a) (mul w.right b)) [-1])))

def trim (p : Nat) (a : Row) : Row:=clean (a.map (fun c=>c%(p:Int)))

def sh (n : Nat) (a : Row) : Row:=List.replicate n 0 ++ a

structure Step where
  r : Row
  left : Row
  right : Row
  deriving Inhabited

def subtractLead (p : Nat) (a b : Step) : Step :=
  let scaleA:=b.r.getLast?.getD 0
  let scaleB:= -(a.r.getLast?.getD 0)
  let gap:=a.r.length-b.r.length
  let combine:=fun u v=>trim p (add (scale scaleA u) (sh gap (scale scaleB v)))
  ⟨combine a.r b.r,combine a.left b.left,combine a.right b.right⟩

def reduce (p : Nat) : Nat→Step→Step→Step
  | 0,a,_=>a
  | fuel+1,a,b=>if b.r.isEmpty then a else if a.r.length<b.r.length then reduce p fuel b a
      else reduce p fuel (subtractLead p a b) b

def modularPower (p : Nat) : Nat→Int→Nat→Int
  | 0,_,_=>1
  | fuel+1,a,k=>if k=0 then 1 else
    let v:=modularPower p fuel ((a*a)%(p:Int)) (k/2)
    if k%2=1 then (v*a)%(p:Int) else v

/-- A bounded search for two tiny finite-field cofactors. The proof consumes
only a separately verified multiplication identity, even for arbitrary inputs. -/
def findDual (p u : Nat) (f e : Table) : SmallDual :=
  let a:=trim p (flatten p u f)
  let b:=trim p (flatten p u e)
  let v:=reduce p (2*(a.length+b.length)+8) ⟨a,[1],[]⟩ ⟨b,[],[1]⟩
  let inv:=modularPower p p (v.r.headD 0) (p-2)
  ⟨trim p (scale inv v.left),trim p (scale inv v.right)⟩

end Erdos132.SpokeResidueCore
