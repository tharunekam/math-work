namespace Erdos132.TriangleFreeCounterexample

structure Site where
  x : Int
  y : Int
  color : Nat
  deriving DecidableEq

def sites : List Site :=
  [⟨8,11,0⟩,⟨7,3,1⟩,⟨3,10,2⟩,⟨10,6,1⟩,⟨4,2,0⟩,
   ⟨9,3,2⟩,⟨5,10,1⟩,⟨2,5,0⟩,⟨2,7,0⟩]

def squared (p q : Site) : Int := (p.x-q.x)^2+(p.y-q.y)^2

def ordered : List (Site × Site) := sites.flatMap fun p => sites.map fun q => (p,q)

def longCross (e : Site × Site) : Bool :=
  decide (e.1.color ≠ e.2.color ∧ 65 < squared e.1 e.2)

def maximumCross (e : Site × Site) : Bool :=
  decide (e.1.color ≠ e.2.color ∧ squared e.1 e.2=65)

def parity (p : Site) : Int := (p.x+p.y)%2

/-- The actual extremal graph is bipartite, yet ten unoriented
different-color pairs attain the heterochromatic diameter on nine sites. -/
theorem nine_sites_ten_pairs :
    sites.length=9 ∧
    (sites.map (fun p => (p.x,p.y))).Nodup ∧
    (ordered.filter longCross).length=0 ∧
    (ordered.filter maximumCross).length=20 ∧
    (ordered.filter (fun e => decide (squared e.1 e.2=65 ∧ parity e.1=parity e.2))).length=0 := by
  decide

end Erdos132.TriangleFreeCounterexample

#print axioms Erdos132.TriangleFreeCounterexample.nine_sites_ten_pairs
