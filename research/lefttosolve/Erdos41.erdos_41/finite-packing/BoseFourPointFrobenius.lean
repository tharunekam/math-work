module
prelude
public import Init

@[expose] public section
namespace Erdos41.BoseFourPointFrobenius

structure Pair where
  a : Nat
  b : Nat
deriving DecidableEq, Repr

structure Triple where
  a : Pair
  b : Pair
  c : Pair
deriving DecidableEq, Repr

structure Case where
  p : Nat
  quadratic : Bool
  f0 : Nat
  f1 : Nat
  parameter : Pair
  coeffs : Triple

def pairZero : Pair := ⟨0,0⟩
def pairOne : Pair := ⟨1,0⟩
def root : Triple := ⟨pairZero,pairOne,pairZero⟩
def one : Triple := ⟨pairOne,pairZero,pairZero⟩

def submod (p a b : Nat) : Nat := (a%p + p - b%p)%p
def plus (k : Case) (x y : Pair) : Pair := ⟨(x.a+y.a)%k.p,(x.b+y.b)%k.p⟩
def minus (k : Case) (x y : Pair) : Pair := ⟨submod k.p x.a y.a,submod k.p x.b y.b⟩
def times (k : Case) (x y : Pair) : Pair :=
  let t:=x.b*y.b
  ⟨submod k.p (x.a*y.a) (t*k.f0),submod k.p (x.a*y.b+x.b*y.a) (t*k.f1)⟩

def multiply (k : Case) (x y : Triple) : Triple :=
  let m:=times k
  let a:=plus k
  let s:=minus k
  let z4:=m x.c y.c
  let z3:=s (a (m x.b y.c) (m x.c y.b)) (m k.coeffs.c z4)
  let z2:=s (a (m x.a y.c) (a (m x.b y.b) (m x.c y.a))) (m k.coeffs.b z4)
  let z1:=s (a (m x.a y.b) (m x.b y.a)) (m k.coeffs.a z4)
  ⟨s (m x.a y.a) (m k.coeffs.a z3),s z1 (m k.coeffs.b z3),s z2 (m k.coeffs.c z3)⟩

/-- Fixed-length binary powering. The case receipts verify the bound on
the exponent as well as the powers and the denominator-free formula. -/
def binary (k : Case) (x : Triple) : Nat → Nat → Triple
  | 0,_ => one
  | fuel+1,e =>
    if e=0 then one else
      let z:=binary k x fuel (e/2)
      let sq:=multiply k z z
      if e%2=0 then sq else multiply k x sq

def size (k : Case) : Nat := if k.quadratic then k.p*k.p else k.p

def coefficientsValid (k : Case) : Prop :=
  let s:=k.parameter
  let s2:=times k s s
  let s3:=times k s s2
  let d:=plus k pairOne (plus k s (plus k s2 s3))
  d≠pairZero ∧ times k d k.coeffs.a=s3 ∧
    times k d k.coeffs.b=times k s2 (plus k s pairOne) ∧
    times k d k.coeffs.c=times k s (plus k pairOne (plus k s s2))

instance (k : Case) : Decidable (coefficientsValid k) := by
  unfold coefficientsValid
  infer_instance

def case0 : Case := ⟨7,false,0,0,⟨2,0⟩,⟨⟨1,0⟩,⟨5,0⟩,⟨0,0⟩⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem check0 : coefficientsValid case0 ∧ (size case0)^3<2^192 ∧
    binary case0 root 192 ((size case0)^3) =
    ⟨⟨3,0⟩,⟨2,0⟩,⟨3,0⟩⟩ ∧
    ⟨⟨3,0⟩,⟨2,0⟩,⟨3,0⟩⟩ ≠ root := by decide +kernel

def case1 : Case := ⟨13,false,0,0,⟨7,0⟩,⟨⟨7,0⟩,⟨8,0⟩,⟨10,0⟩⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem check1 : coefficientsValid case1 ∧ (size case1)^3<2^192 ∧
    binary case1 root 192 ((size case1)^3) =
    ⟨⟨2,0⟩,⟨12,0⟩,⟨0,0⟩⟩ ∧
    ⟨⟨2,0⟩,⟨12,0⟩,⟨0,0⟩⟩ ≠ root := by decide +kernel

def case2 : Case := ⟨102543251,false,0,0,⟨56099857,0⟩,⟨⟨28149099,0⟩,⟨86400128,0⟩,⟨53042209,0⟩⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem check2 : coefficientsValid case2 ∧ (size case2)^3<2^192 ∧
    binary case2 root 192 ((size case2)^3) =
    ⟨⟨22999492,0⟩,⟨73444429,0⟩,⟨65887378,0⟩⟩ ∧
    ⟨⟨22999492,0⟩,⟨73444429,0⟩,⟨65887378,0⟩⟩ ≠ root := by decide +kernel

def case3 : Case := ⟨102543251,false,0,0,⟨23355795,0⟩,⟨⟨18556476,0⟩,⟨80890878,0⟩,⟨80280397,0⟩⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem check3 : coefficientsValid case3 ∧ (size case3)^3<2^192 ∧
    binary case3 root 192 ((size case3)^3) =
    ⟨⟨85214798,0⟩,⟨17445048,0⟩,⟨91839746,0⟩⟩ ∧
    ⟨⟨85214798,0⟩,⟨17445048,0⟩,⟨91839746,0⟩⟩ ≠ root := by decide +kernel

def case4 : Case := ⟨102543251,true,42889320,79455653,⟨0,1⟩,⟨⟨7146815,78538686⟩,⟨37454632,71763898⟩,⟨1,24345432⟩⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem check4 : coefficientsValid case4 ∧ (size case4)^3<2^192 ∧
    binary case4 root 192 (size case4) =
    ⟨⟨0,0⟩,⟨1,0⟩,⟨0,0⟩⟩ ∧
    ⟨⟨0,0⟩,⟨1,0⟩,⟨0,0⟩⟩ = root := by decide +kernel

def case5 : Case := ⟨518296420223235061,false,0,0,⟨237007130716883313,0⟩,⟨⟨192297176149771660,0⟩,⟨477714428524006383,0⟩,⟨366581235772692078,0⟩⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem check5 : coefficientsValid case5 ∧ (size case5)^3<2^192 ∧
    binary case5 root 192 ((size case5)^3) =
    ⟨⟨495142834486298425,0⟩,⟨92867209586104803,0⟩,⟨448582796374066895,0⟩⟩ ∧
    ⟨⟨495142834486298425,0⟩,⟨92867209586104803,0⟩,⟨448582796374066895,0⟩⟩ ≠ root := by decide +kernel

end Erdos41.BoseFourPointFrobenius
#print axioms Erdos41.BoseFourPointFrobenius.check0
#print axioms Erdos41.BoseFourPointFrobenius.check1
#print axioms Erdos41.BoseFourPointFrobenius.check2
#print axioms Erdos41.BoseFourPointFrobenius.check3
#print axioms Erdos41.BoseFourPointFrobenius.check4
#print axioms Erdos41.BoseFourPointFrobenius.check5
