import Init
namespace Erdos132.ElevenEightRootLinks

/-- A rational squared-distance chart for eight labelled old points. Each
outside word uses three bits per spoke, lowest bits at old site zero. -/
structure Chart where
  root : Nat
  code : Nat
  old : List Int
  fresh : Int
  arms : List Nat
deriving Repr, DecidableEq

def edgePos (a b : Nat) : Nat := a*(15-a)/2+(b-a-1)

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
  if j<8 then (gram q)*core q i j
  else if i<8 then (gram q)*spoke q (arms.getD (j-8) 0) i
  else link q (arms.getD (i-8) 0) (arms.getD (j-8) 0)

def pairs : List (Nat×Nat) := (List.range 11).flatMap (fun i=>
  ((List.range 11).filter (fun j=>decide (i<j))).map (fun j=>(i,j)))

def counts (q : Chart) (u v w : Nat) (c : Nat) : Nat :=
  (pairs.map fun p=>squared q u v w p.1 p.2).count ((gram q)*q.old.getD c 0)

def allowed (q : Chart) (u v : Nat) : Bool :=
  (q.old++[q.fresh]).any fun d=>decide ((gram q)*d=link q u v)

def ruled (q : Chart) (u v w : Nat) : Bool :=
  u==v || v==w || w==u || !(allowed q u v && allowed q u w && allowed q v w) ||
    (List.range 4).any fun c=>decide (counts q u v w c≤11)

def check (q : Chart) : Bool := decide (0<(gram q)) &&
  (q.arms.all fun u=>q.arms.all fun v=>q.arms.all fun w=>ruled q u v w)

def charts : List Chart := [
  ⟨5507,0x6c2210282208288040000,[1,3,4,7],9,[0x8130d1,0x880699,0xe3242,0x11960a,0x65c0ca,0x6c885a]⟩,
  ⟨5507,0x6c2210282208288040000,[1,3,4,7],12,[0x8024d9]⟩,
  ⟨5508,0x4924514d32514d00ca040,[7,3,1,4],12,[0x2184a0]⟩,
  ⟨5508,0x4924514d32514d00ca040,[7,3,1,4],9,[0x2d04e2,0x689113,0x45a29c]⟩,
  ⟨5508,0x4924514d32514d00ca040,[7,3,1,4],13,[0x2c20cc]⟩,
  ⟨5509,0x1060069065a6194d2240,[1,7,3,4],9,[0x440311,0x4090a1,0x642843,0x60c40b,0x9004c]⟩,
  ⟨5515,0x49345160a69a281058088,[7,3,1,4],9,[0x6432a2,0x4cc413,0x29205c]⟩,
  ⟨5517,0x6db6930da0c34c149b088,[4,7,3,1],9,[0x8b6a1,0x41985a,0x99313,0x40b4cc]⟩,
  ⟨5518,0x6db6182d90186ca40b488,[3,4,7,1],9,[0x8a2e0,0x2c051a,0x284413,0x21a89b,0xcb284]⟩,
  ⟨5518,0x6db6182d90186ca40b488,[3,4,7,1],13,[0x213094]⟩,
  ⟨5519,0x6db61869a01869921b488,[3,7,4,1],9,[0x996a0,0x40b859,0x4c031b,0x8b284]⟩,
  ⟨5520,0x2492084482806d141a688,[3,1,4,7],9,[0x8b660,0x51b009,0x4c4659,0x4e02cb,0x992c4]⟩,
  ⟨5520,0x2492084482806d141a688,[3,1,4,7],13,[0x4406e4]⟩]

set_option maxRecDepth 100000
set_option maxHeartbeats 15000000

theorem all_checked : charts.all check=true := by decide +kernel

theorem ruled_of_mem {q : Chart} (listed : q∈charts) {u v w : Nat}
    (hu : u∈q.arms) (hv : v∈q.arms) (hw : w∈q.arms) : ruled q u v w=true := by
  have h := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp all_checked q listed)).2
  exact List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp h u hu) v hv) w hw

end Erdos132.ElevenEightRootLinks
#print axioms Erdos132.ElevenEightRootLinks.all_checked
#print axioms Erdos132.ElevenEightRootLinks.ruled_of_mem
