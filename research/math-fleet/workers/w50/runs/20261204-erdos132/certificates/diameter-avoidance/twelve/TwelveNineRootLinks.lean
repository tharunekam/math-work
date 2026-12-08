import Init
namespace Erdos132.TwelveNineRootLinks

/-- A rational squared-distance chart for nine labelled old points. Each
outside word uses three bits per spoke, lowest bits at old site zero. -/
structure Chart where
  root : Nat
  code : Nat
  old : List Int
  fresh : Int
  arms : List Nat
deriving Repr, DecidableEq

def edgePos (a b : Nat) : Nat := a*(17-a)/2+(b-a-1)

def core (q : Chart) (i j : Nat) : Int :=
  if i=j then 0 else q.old.getD ((q.code/8^(edgePos (min i j) (max i j)))%8) 0

def spoke (q : Chart) (w i : Nat) : Int := (q.old++[q.fresh]).getD ((w/8^i)%8) 0

def gram (q : Chart) : Int :=
  let a:=core q 0 1
  let c:=core q 0 2
  let t:=a+c-core q 1 2
  4*a*c-t*t

/-- The two-dimensional Gram projection yields this integral numerator for
the squared distance between two outsiders; the denominator is (gram q). -/
def link (q : Chart) (u v : Nat) : Int :=
  let a:=core q 0 1
  let c:=core q 0 2
  let t:=a+c-core q 1 2
  let h:=(spoke q u 0-spoke q u 1)-(spoke q v 0-spoke q v 1)
  let k:=(spoke q u 0-spoke q u 2)-(spoke q v 0-spoke q v 2)
  c*h*h-t*h*k+a*k*k

def squared (q : Chart) (u v w : Nat) (i j : Nat) : Int :=
  let arms := [u,v,w]
  if j<9 then (gram q)*core q i j
  else if i<9 then (gram q)*spoke q (arms.getD (j-9) 0) i
  else link q (arms.getD (i-9) 0) (arms.getD (j-9) 0)

def charts : List Chart := [
  ⟨5521,0x4924514ca4db44848b4402d0440,[7,3,1,4],9,[0x32814e2,0x264a113,0x14d029c]⟩,
  ⟨5524,0x6db61a0184db0d301b44a0d3288,[3,7,4,1],9,[0x45a660,0x20c9819,0x205910b,0x260425b,0x4ca2c4]⟩]

end Erdos132.TwelveNineRootLinks
