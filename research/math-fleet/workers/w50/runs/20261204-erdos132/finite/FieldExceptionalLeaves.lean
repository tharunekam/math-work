import Init
namespace Erdos132.FieldTables.Exceptional.Leaves

def digit (bits word i : Nat) := (word >>> (bits*i))%2^bits
def slot (n a b : Nat) : Nat := a*(2*n-a-1)/2+(b-a-1)
def smallEdge (n w i j : Nat) := digit 3 w (slot n (min i j) (max i j))
structure Diagram where
  n : Nat
  word : Nat
  stars : List Nat
  links : Nat
  deriving DecidableEq, Repr

def Diagram.size (d : Diagram) := d.n+d.stars.length
def Diagram.edge (d : Diagram) (i j : Nat) : Nat :=
  let a:=min i j
  let b:=max i j
  if b<d.n then smallEdge d.n d.word a b
  else if a<d.n then digit 3 (d.stars.getD (b-d.n) 0) a
  else digit 3 d.links (slot d.stars.length (a-d.n) (b-d.n))

structure Leaf where
  n : Nat
  k : Nat
  word : Nat
  sites : Nat
  colours : Nat
  deriving DecidableEq, Repr

def Leaf.site (s : Leaf) (i : Nat) := digit 4 s.sites i
def Leaf.colour (s : Leaf) (i : Nat) := digit 3 s.colours i

def Fits (d : Diagram) (s : Leaf) : Prop :=
  (∀ i : Fin s.n,s.site i.val<d.size) ∧
  (∀ i j : Fin s.n,s.site i.val=s.site j.val → i=j) ∧
  (∀ a : Fin s.k,s.colour a.val<5) ∧
  (∀ a b : Fin s.k,s.colour a.val=s.colour b.val → a=b) ∧
  ∀ i j : Fin s.n,i<j → d.edge (s.site i.val) (s.site j.val)=
      s.colour (smallEdge s.n s.word i.val j.val % s.k)

instance (d : Diagram) (s : Leaf) : Decidable (Fits d s) := by
  unfold Fits
  infer_instance

structure Circle where
  u : Nat
  v : Nat
  a : Nat
  b : Nat
  c : Nat
  r : Nat
  s : Nat
  deriving DecidableEq, Repr

def CircleFits (d : Diagram) (f : Circle) : Prop :=
  [f.u,f.v,f.a,f.b,f.c].Nodup ∧
  (∀ i∈[f.u,f.v,f.a,f.b,f.c],i<d.size) ∧
  (∀ i∈[f.a,f.b,f.c],d.edge f.u i=f.r ∧ d.edge f.v i=f.s)
instance (d : Diagram) (f : Circle) : Decidable (CircleFits d f) := by
  unfold CircleFits
  infer_instance

end Erdos132.FieldTables.Exceptional.Leaves
