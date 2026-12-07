import SpokeResidueCore
namespace Erdos132.CompactSpokeChart
open Erdos132.FourSpokeTapeChart Erdos132.IntegerPolynomialTape Erdos132.SpokeResidueCore

inductive Evidence
  | center | unit
  | constant (removed : List Cut) (value : Row)
  | fourth (removed : List Cut) (g : Table) (site : Nat)
  deriving Repr, Inhabited

def accepted (m p u : Nat) (modulus : Row) (i j k : Nat) (e : Evidence) : Bool :=
  let F:=equation m i j k 0 i
  match e with
  | .center=>identical modulus (FourSpokeTapeChart.center m i j k) []
  | .unit=>identical modulus (outside m i j k) []
  | .constant cs c=>identical modulus F (times (cuts cs) [c]) &&
      decide (modValue p u c%(p:Int)≠0)
  | .fourth cs g t=>identical modulus F (times (cuts cs) g) &&
      (decide (t<m) && (List.range (m+m/2)).all (fun h=>
        let E:=equation m i j k t h
        tested p u g E (g.length-1) (findDual p u g E)))

def trimTop : Table→Table
  | []=>[]
  | r::t=>let v:=trimTop t; if r=[] ∧ v=[] then [] else r::v

def normalize (modulus : Row) (f : Table) : Table := trimTop (f.map (fun r=>
  clean (add r (neg (mul modulus (propose modulus r.length r))))))

def quotient (modulus : Row) (divisor : Table) : Nat→Table→Table
  | 0,_=>[]
  | fuel+1,f=>
    let a:=normalize modulus f
    if divisor=[] ∨ a.length<divisor.length then [] else
      let h:=List.replicate (a.length-divisor.length) [] ++ [a.getLast?.getD []]
      plus h (quotient modulus divisor fuel (minus a (times divisor h)))

def candidate (m : Nat) (modulus : Row) (i j k : Nat) (cs : List Cut) : Table :=
  cs.foldl (fun f c=>normalize modulus (quotient modulus (cut c) f.length f))
    (normalize modulus (equation m i j k 0 i))

inductive Claim
  | center | unit | constant (removed : List Cut) | fourth (removed : List Cut) (site : Nat)
  deriving Repr, Inhabited

def evidence (m : Nat) (modulus : Row) (i j k : Nat) : Claim→CompactSpokeChart.Evidence
  | .center=>.center
  | .unit=>.unit
  | .constant cs=>.constant cs ((candidate m modulus i j k cs).headD [])
  | .fourth cs t=>.fourth cs (candidate m modulus i j k cs) t

def checkedClaim (m p u : Nat) (modulus : Row) (i j k : Nat) (c : Claim) : Bool :=
  accepted m p u modulus i j k (evidence m modulus i j k c)

end Erdos132.CompactSpokeChart
