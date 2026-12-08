import Std

namespace Erdos132.PathPolygons

/-- Integer homogeneous inequality A X + B Y ≤ C, in fixed scaled units. -/
structure Line where
  a : Int
  b : Int
  c : Int

structure Vertex where
  x : Int
  y : Int
  h : Int

structure Tangent where
  a : Nat
  b : Nat
  g : Nat

def scale : Nat := 10000000
def threshold : Nat := 15752000
def half : Nat := threshold/2
def lowerExtent : Nat := (threshold*threshold-scale*scale)/(2*threshold)
def upperExtent : Nat := scale-lowerExtent
def step : Nat := (upperExtent-lowerExtent+199)/200

private def upper : Tangent := ⟨1640,1281,2081⟩
private def radial : List Tangent := [⟨8,15,17⟩,⟨120,209,241⟩,⟨28,45,53⟩,⟨60,91,109⟩]

private def heightFloor (s : Nat) : Nat := Nat.sqrt (threshold*threshold-(half+s)*(half+s))

private def bottomLines (u v : Nat) (r : Tangent) : List Line :=
  let a : Int := r.a
  let b : Int := r.b
  let g : Int := r.g
  [⟨-a,-b,g*scale-a*u-b*heightFloor u⟩,⟨a,-b,g*scale-a*v-b*heightFloor v⟩]

def lines (i : Nat) : List Line :=
  let lo := lowerExtent+i*step
  let u := min (lo+step) upperExtent
  let v := scale-lo
  let w : Int := scale-half
  let a : Int := upper.a
  let b : Int := upper.b
  let g : Int := upper.g
  let cap := g*scale-a*half
  [⟨1,0,w⟩,⟨-1,0,w⟩,⟨a,b,cap⟩,⟨-a,b,cap⟩] ++ radial.flatMap (bottomLines u v)

private def pairs {α : Type} : List α → List (α × α)
  | [] => []
  | x::tail => (tail.map (fun y => (x,y))) ++ pairs tail

private def meet (p q : Line) : Option Vertex :=
  let h := p.a*q.b-p.b*q.a
  let x := p.c*q.b-p.b*q.c
  let y := p.a*q.c-p.c*q.a
  if h=0 then none
  else if h<0 then some ⟨-x,-y,-h⟩ else some ⟨x,y,h⟩

private def inside (s : List Line) (v : Vertex) : Bool :=
  s.all (fun l => decide (l.a*v.x+l.b*v.y ≤ l.c*v.h))

def vertices (i : Nat) : List Vertex :=
  let s := lines i
  ((pairs s).filterMap (fun p => meet p.1 p.2)).filter (inside s)

private def closePair (p q : Vertex) : Bool :=
  let dx := p.x*q.h-q.x*p.h
  let dy := p.y*q.h-q.y*p.h
  let delta : Int := threshold-scale
  let gap := delta*p.h*q.h
  decide (dx*dx+dy*dy < gap*gap)

def cellOK (i : Nat) : Bool :=
  let vs := vertices i
  decide (3≤vs.length) && (pairs vs).all (fun p => closePair p.1 p.2)

def blockOK (b : Nat) : Bool := (List.range 10).all (fun j => cellOK (10*b+j))

/-- Every supporting vector is a unit direction after division by its hypotenuse.
The radial tangent intercepts decrease throughout the covered parameter range. -/
theorem exact_constants :
    (upper::radial).all (fun r => decide (r.a*r.a+r.b*r.b=r.g*r.g))=true ∧
    radial.all (fun r => decide (r.a*threshold < r.b*(half+lowerExtent)))=true ∧
    lowerExtent+199*step < upperExtent ∧ upperExtent ≤ lowerExtent+200*step := by
  decide +kernel

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem block00 : blockOK 0=true := by decide +kernel
private theorem block01 : blockOK 1=true := by decide +kernel
private theorem block02 : blockOK 2=true := by decide +kernel
private theorem block03 : blockOK 3=true := by decide +kernel
private theorem block04 : blockOK 4=true := by decide +kernel
private theorem block05 : blockOK 5=true := by decide +kernel
private theorem block06 : blockOK 6=true := by decide +kernel
private theorem block07 : blockOK 7=true := by decide +kernel
private theorem block08 : blockOK 8=true := by decide +kernel
private theorem block09 : blockOK 9=true := by decide +kernel
private theorem block10 : blockOK 10=true := by decide +kernel
private theorem block11 : blockOK 11=true := by decide +kernel
private theorem block12 : blockOK 12=true := by decide +kernel
private theorem block13 : blockOK 13=true := by decide +kernel
private theorem block14 : blockOK 14=true := by decide +kernel
private theorem block15 : blockOK 15=true := by decide +kernel
private theorem block16 : blockOK 16=true := by decide +kernel
private theorem block17 : blockOK 17=true := by decide +kernel
private theorem block18 : blockOK 18=true := by decide +kernel
private theorem block19 : blockOK 19=true := by decide +kernel

/-- All 200 rational polygon computations, checked by the unextended Lean kernel. -/
theorem all_blocks (b : Fin 20) : blockOK b.val=true := by
  have bounds := b.isLt
  have choices : b.val=0 ∨ b.val=1 ∨ b.val=2 ∨ b.val=3 ∨ b.val=4 ∨ b.val=5 ∨ b.val=6 ∨ b.val=7 ∨ b.val=8 ∨ b.val=9 ∨ b.val=10 ∨ b.val=11 ∨ b.val=12 ∨ b.val=13 ∨ b.val=14 ∨ b.val=15 ∨ b.val=16 ∨ b.val=17 ∨ b.val=18 ∨ b.val=19 := by omega
  rcases choices with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · simpa only [h] using block00
  · simpa only [h] using block01
  · simpa only [h] using block02
  · simpa only [h] using block03
  · simpa only [h] using block04
  · simpa only [h] using block05
  · simpa only [h] using block06
  · simpa only [h] using block07
  · simpa only [h] using block08
  · simpa only [h] using block09
  · simpa only [h] using block10
  · simpa only [h] using block11
  · simpa only [h] using block12
  · simpa only [h] using block13
  · simpa only [h] using block14
  · simpa only [h] using block15
  · simpa only [h] using block16
  · simpa only [h] using block17
  · simpa only [h] using block18
  · simpa only [h] using block19

/-- Every feasible line intersection in every covered cell is separated from
every other one by less than 719/1250 in the original coordinate units. -/
theorem all_cells (i : Fin 200) : cellOK i.val=true := by
  have bound := i.isLt
  let b : Fin 20 := ⟨i.val/10,by omega⟩
  have h := all_blocks b
  change (List.range 10).all (fun j => cellOK (10*(i.val/10)+j))=true at h
  have hmem : i.val%10 ∈ List.range 10 := List.mem_range.mpr (Nat.mod_lt _ (by decide))
  have hit := (List.all_eq_true.mp h) _ hmem
  have index : 10*(i.val/10)+i.val%10=i.val := by omega
  simpa only [index] using hit

end Erdos132.PathPolygons

#print axioms Erdos132.PathPolygons.exact_constants
#print axioms Erdos132.PathPolygons.all_blocks
#print axioms Erdos132.PathPolygons.all_cells
