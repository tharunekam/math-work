module
prelude
public import Init
public section
namespace Erdos132.NonagonCandidateGraph

/-- Exact coefficients of 1,z,...,z^5 modulo z^6+z^3+1. Each listed
candidate and the nine roots have denominator one. -/
structure Z9 where
  a : Int
  b : Int
  c : Int
  d : Int
  e : Int
  f : Int
deriving BEq, DecidableEq, Repr

def sub (x y : Z9) : Z9 := ⟨x.a-y.a,x.b-y.b,x.c-y.c,x.d-y.d,x.e-y.e,x.f-y.f⟩
def mul (x y : Z9) : Z9 :=
  ⟨x.a*y.a - x.b*y.f - x.c*y.e - x.d*y.d - x.e*y.c + x.e*y.f - x.f*y.b + x.f*y.e,
   x.a*y.b + x.b*y.a - x.c*y.f - x.d*y.e - x.e*y.d - x.f*y.c + x.f*y.f,
   x.a*y.c + x.b*y.b + x.c*y.a - x.d*y.f - x.e*y.e - x.f*y.d,
   x.a*y.d + x.b*y.c - x.b*y.f + x.c*y.b - x.c*y.e + x.d*y.a - x.d*y.d - x.e*y.c - x.f*y.b,
   x.a*y.e + x.b*y.d + x.c*y.c - x.c*y.f + x.d*y.b - x.d*y.e + x.e*y.a - x.e*y.d - x.f*y.c,
   x.a*y.f + x.b*y.e + x.c*y.d + x.d*y.c - x.d*y.f + x.e*y.b - x.e*y.e + x.f*y.a - x.f*y.d⟩
def conjugate (x : Z9) : Z9 := ⟨x.a - x.d, -x.c, -x.b, -x.d, -x.c + x.f, -x.b + x.e⟩
def sq (x y : Z9) : Z9 := let u:=sub x y; mul u (conjugate u)

def vertices : List Z9 := [⟨1,0,0,0,0,0⟩,⟨0,1,0,0,0,0⟩,⟨0,0,1,0,0,0⟩,⟨0,0,0,1,0,0⟩,⟨0,0,0,0,1,0⟩,⟨0,0,0,0,0,1⟩,⟨-1,0,0,-1,0,0⟩,⟨0,-1,0,0,-1,0⟩,⟨0,0,-1,0,0,-1⟩]
def candidates : Array Z9 := #[
  ⟨0,0,0,0,0,0⟩,
  ⟨1,0,0,1,(-1),0⟩,
  ⟨0,1,0,0,1,(-1)⟩,
  ⟨1,0,1,1,0,1⟩,
  ⟨(-1),1,0,0,1,0⟩,
  ⟨0,(-1),1,0,0,1⟩,
  ⟨(-1),0,(-1),0,0,0⟩,
  ⟨0,(-1),0,(-1),0,0⟩,
  ⟨0,0,(-1),0,(-1),0⟩,
  ⟨0,0,0,(-1),0,(-1)⟩,
  ⟨1,1,0,1,1,0⟩,
  ⟨0,1,1,0,1,1⟩,
  ⟨(-1),0,1,0,0,1⟩,
  ⟨(-1),(-1),0,0,0,0⟩,
  ⟨0,(-1),(-1),0,0,0⟩,
  ⟨0,0,(-1),(-1),0,0⟩,
  ⟨0,0,0,(-1),(-1),0⟩,
  ⟨0,0,0,0,(-1),(-1)⟩,
  ⟨1,0,0,1,0,(-1)⟩,
  ⟨0,1,0,(-1),1,0⟩,
  ⟨0,0,1,0,(-1),1⟩,
  ⟨(-1),0,0,0,0,(-1)⟩,
  ⟨1,(-1),0,1,0,0⟩,
  ⟨0,1,(-1),0,1,0⟩,
  ⟨0,0,1,(-1),0,1⟩,
  ⟨(-1),0,0,0,(-1),0⟩,
  ⟨0,(-1),0,0,0,(-1)⟩,
  ⟨1,0,(-1),1,0,0⟩]
def candidate (i : Fin 28) : Z9 := candidates[i.val]'(by change i.val<28;exact i.isLt)
def hit (i : Fin 28) : List Z9 := vertices.map (sq (candidate i))
def base : List Z9 := ((vertices.flatMap (fun x=>vertices.map (sq x))).filter (fun x=>x!=⟨0,0,0,0,0,0⟩)).eraseDups
def accepts (i j : Fin 28) : Bool :=
  decide ((base++hit i++hit j++[sq (candidate i) (candidate j)]).eraseDups.length≤7)
def masks : Array Nat := #[0,264,528,34,68,136,272,544,66,132,264192,5120,10240,20480,40960,81920,163840,327680,132096,25165824,50331648,100663296,201326592,134742016,1572864,3145728,6291456,12582912]
def edge (i j : Fin 28) : Bool :=
  (masks[i.val]'(by change i.val<28;exact i.isLt)).testBit j.val

set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem base_card : base.length=4 := by decide
theorem pair_mask : ∀ i j : Fin 28, i≠j → (accepts i j=true ↔ edge i j=true) := by decide +kernel
theorem triangle_free : ∀ i j k : Fin 28, edge i j=true → edge j k=true → edge i k=false := by decide +kernel
theorem no_three (i j k : Fin 28) (ij : i≠j) (jk : j≠k) (ik : i≠k)
    (a : accepts i j=true) (b : accepts j k=true) : accepts i k=false := by
  have forbidden:=triangle_free i j k ((pair_mask i j ij).mp a) ((pair_mask j k jk).mp b)
  cases h : accepts i k with
  | false => rfl
  | true => exact Bool.noConfusion (forbidden.symm.trans ((pair_mask i k ik).mp h))


def addZ (x y : Z9) : Z9 := ⟨x.a+y.a,x.b+y.b,x.c+y.c,x.d+y.d,x.e+y.e,x.f+y.f⟩
def one : Z9 := ⟨1,0,0,0,0,0⟩
def zero : Z9 := ⟨0,0,0,0,0,0⟩
def root (j : Fin 9) : Z9 := vertices[j.val]'(by change j.val<9;exact j.isLt)
def label (j : Fin 4) : Z9 := sq one (root ⟨j.val+1,by omega⟩)
structure QuotientTriple where
  den : Z9
  left : Z9
  right : Z9
  old : Z9
deriving Repr

/-- Projective coordinates for the observer and its conjugate,
from distance differences to vertices 0,b,c. -/
def solve (b c : Fin 9) (i j k : Fin 4) : QuotientTriple :=
  let A:=sub one (conjugate (root b))
  let B:=sub one (root b)
  let C:=sub one (conjugate (root c))
  let E:=sub one (root c)
  let L:=sub (label j) (label i)
  let M:=sub (label k) (label i)
  ⟨sub (mul A E) (mul B C),sub (mul L E) (mul M B),sub (mul A M) (mul C L), label i⟩

def consistent (q : QuotientTriple) : Bool :=
  mul (sub q.left q.den) (sub q.right q.den) == mul q.old (mul q.den q.den)
def represents (q : QuotientTriple) (w : Z9) : Bool :=
  q.left==mul q.den w && q.right==mul q.den (conjugate w)
def evaluated (b c : Fin 9) (i j k : Fin 4) : Bool :=
  let q:=solve b c i j k
  (q.den!=zero) && (!consistent q || (vertices++candidates.toList).any (represents q))
theorem charts_cover : ∀b c : Fin 9, 0<b → b<c →
    ∀i j k : Fin 4, evaluated b c i j k=true := by decide +kernel

theorem closed_under_rotation : ∀j : Fin 9, ∀i : Fin 28,
    (vertices++candidates.toList).contains (mul (root j) (candidate i))=true := by decide +kernel

end Erdos132.NonagonCandidateGraph
#print axioms Erdos132.NonagonCandidateGraph.base_card
#print axioms Erdos132.NonagonCandidateGraph.pair_mask
#print axioms Erdos132.NonagonCandidateGraph.triangle_free
#print axioms Erdos132.NonagonCandidateGraph.no_three
#print axioms Erdos132.NonagonCandidateGraph.charts_cover
#print axioms Erdos132.NonagonCandidateGraph.closed_under_rotation
