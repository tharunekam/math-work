namespace Erdos132.IntersectingLineRows

structure Row where
  k : Int
  t : Int
  c : Int
  deriving Inhabited

structure Collision where
  larger : Nat
  smaller : Nat
  delta : Row
  deriving Inhabited

def edges (a b : Int) : Array Row :=
  #[⟨1,0,0⟩, ⟨a*a,0,0⟩, ⟨(a-1)*(a-1),0,0⟩, ⟨0,1,0⟩, ⟨0,b*b,0⟩,
    ⟨0,(b-1)*(b-1),0⟩, ⟨1,1,-2⟩, ⟨a*a,1,-2*a⟩,
    ⟨1,b*b,-2*b⟩, ⟨a*a,b*b,-2*a*b⟩]

def collisions (a b : Int) : List Collision :=
  let v := edges a b
  (List.range 10).flatMap fun i => (List.range i).map fun j =>
    let u := v[i]!
    let w := v[j]!
    ⟨i,j,⟨u.k-w.k,u.t-w.t,u.c-w.c⟩⟩

def parallel (r s : Row) : Bool :=
  r.k*s.t == r.t*s.k && r.t*s.c == r.c*s.t && r.c*s.k == r.k*s.c

def bothFirst (r s : Collision) : Bool := r.larger < 3 && s.larger < 3

def second (r : Collision) : Bool := 3 ≤ r.smaller && r.larger < 6

def distinguished (r s : Collision) : Bool :=
  (r.larger == s.larger && r.smaller == s.smaller) ||
  !(parallel r.delta s.delta) || bothFirst r s || (second r && second s)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem all_specialized_minors :
    (collisions 11 17).all (fun r => (collisions 11 17).all (distinguished r)) = true := by
  decide

end Erdos132.IntersectingLineRows

#print axioms Erdos132.IntersectingLineRows.all_specialized_minors
