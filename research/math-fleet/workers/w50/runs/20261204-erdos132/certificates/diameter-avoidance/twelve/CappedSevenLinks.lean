import Init
namespace Erdos132.CappedSevenLinks

/-- A rational squared-distance chart for seven labelled old points. Each
outside word uses three bits per spoke, lowest bits at old site zero. -/
structure Chart where
  root : Nat
  code : Nat
  old : List Int
  fresh : Int
  arms : List Nat
deriving Repr, DecidableEq

def edgePos (a b : Nat) : Nat := a*(13-a)/2+(b-a-1)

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

def charts : List Chart := [
  ⟨5472,0x3288218480041000,[1,3,4,7],9,[0xa0611,0x23499,0x1012c2,0xc310a,0x5c2da]⟩,
  ⟨5472,0x3288218480041000,[1,3,4,7],12,[0x22619]⟩,
  ⟨5474,0x1682448080200200,[1,3,4,7],9,[0x846d1,0x1c099,0x108642,0xc38ca,0x6305a]⟩,
  ⟨5474,0x1682448080200200,[1,3,4,7],12,[0x144d9]⟩,
  ⟨5478,0x260349a6d3412240,[4,7,1,3],9,[0x59711,0xcb2a1,0x998ca,0xd425a,0xa08c,0x40454]⟩,
  ⟨5478,0x260349a6d3412240,[4,7,1,3],12,[0x4a404]⟩,
  ⟨5485,0x124b04b25961a440,[4,1,7,3],9,[0x142d1,0x22699,0x1350a,0x1a662,0xc148c,0xc8054]⟩,
  ⟨5485,0x124b04b25961a440,[4,1,7,3],12,[0xc9404]⟩,
  ⟨5485,0x124b04b25961a440,[4,1,7,3],13,[0xb4d4]⟩,
  ⟨5490,0x2492013482658448,[3,7,1,4],9,[0x432e0,0x5884a,0x1a312,0x834c4]⟩,
  ⟨5490,0x2492013482658448,[3,7,1,4],12,[0xb311]⟩,
  ⟨5490,0x2492013482658448,[3,7,1,4],13,[0x1940c]⟩,
  ⟨5491,0x2092699083698448,[3,7,1,4],9,[0xc291,0xd210b,0xc9813,0x81484]⟩,
  ⟨5492,0x36d86d8211682448,[3,4,7,1],9,[0xa4e0,0x5071a,0x54413,0x6209b,0xb684]⟩,
  ⟨5492,0x36d86d8211682448,[3,4,7,1],13,[0x43094,0x58424]⟩,
  ⟨5495,0x36d36d30d0293088,[4,7,3,1],13,[0x42661,0xa2cc,0x4a024]⟩,
  ⟨5495,0x36d36d30d0293088,[4,7,3,1],9,[0x136a1,0x8185a,0x11313,0x834cc]⟩,
  ⟨5498,0x36d84d061b243488,[3,7,4,1],9,[0x116a0,0x83859,0x9831b,0x13284]⟩,
  ⟨5498,0x36d84d061b243488,[3,7,4,1],13,[0x8820c]⟩,
  ⟨5499,0x36586c301a283488,[3,4,7,1],9,[0x94e0,0x4211a,0x42813,0x5c49b,0x9684]⟩,
  ⟨5499,0x36586c301a283488,[3,4,7,1],13,[0x504e2,0x50694]⟩,
  ⟨5501,0xb4530d329b488,[3,7,4,1],13,[0xc9900]⟩,
  ⟨5501,0xb4530d329b488,[3,7,4,1],9,[0x59660,0x1006c9,0x8b819,0x9910b,0x4b2c4]⟩,
  ⟨5503,0x36db0c80114c1688,[3,4,7,1],9,[0x1b2a0,0x624da,0x5081b,0x122c4]⟩,
  ⟨5503,0x36db0c80114c1688,[3,4,7,1],13,[0x426a4]⟩,
  ⟨5504,0x24886884116c1688,[4,3,1,7],9,[0xcb711,0xc40ca,0x528d3,0x810a3,0x8a65c]⟩,
  ⟨5504,0x24886884116c1688,[4,3,1,7],13,[0x5b2a3]⟩,
  ⟨5505,0x361a6da01a282688,[3,7,4,1],9,[0xb660,0x99819,0x8b10b,0x192c4]⟩,
  ⟨5505,0x361a6da01a282688,[3,7,4,1],13,[0x89024]⟩]

end Erdos132.CappedSevenLinks
