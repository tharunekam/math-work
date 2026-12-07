import Init

/-! The three triangular-lattice diagrams of Figure 1 in Xianglin Wei,
"Classification of Eleven-Point Five-Distance Sets in the Plane",
Ars Combinatoria 102 (2011), 505–515, p. 506. The fourth is a regular hendecagon.
The integer coordinates use a unit basis with an angle of 60 degrees. -/

namespace Erdos132.WeiElevenCounts

abbrev Point := Int × Int

def parent : List Point := [(1,0),(2,0),(3,0),(0,1),(1,1),(2,1),
  (3,1),(0,2),(1,2),(2,2),(0,3),(1,3)]

def sq (u v : Point) : Int :=
  let a := u.1-v.1
  let b := u.2-v.2
  a*a+a*b+b*b

def pairList : List Point → List Int
  | [] => []
  | p::ps => (ps.map (sq p))++pairList ps

def hist (del : Point) : List Nat :=
  let pairs := pairList (parent.erase del)
  ([1,3,4,7,9] : List Int).map (fun q => pairs.count q)

def rare (ns : List Nat) := (ns.filter (fun n => 0<n && n≤11)).length

theorem parent_counts : ([1,3,4,7,9] : List Int).map (fun d =>
    (pairList parent).count d)=[24,15,12,12,3] := by decide +kernel

theorem x1 : hist (1,0)=[21,13,10,9,2] := by decide +kernel
theorem x2 : hist (2,0)=[20,12,10,10,3] := by decide +kernel
theorem x3 : hist (1,1)=[18,12,10,12,3] := by decide +kernel

/-- A cyclic step and its reverse represent one regular-polygon distance.
The upper triangle visits each physical pair once. -/
def cyclicPairs : List Nat := (List.range 11).flatMap (fun i =>
  ((List.range 11).filter (fun j => i<j)).map (fun j => min (j-i) (11-(j-i))))

theorem x4 : ([1,2,3,4,5] : List Nat).map (fun j => cyclicPairs.count j)=[11,11,11,11,11] := by decide +kernel

theorem classes : [rare (hist (1,0)),rare (hist (2,0)),rare (hist (1,1)),
    rare (([1,2,3,4,5] : List Nat).map (fun j => cyclicPairs.count j))]=[3,3,2,5] := by decide +kernel

end Erdos132.WeiElevenCounts
#print axioms Erdos132.WeiElevenCounts.parent_counts
#print axioms Erdos132.WeiElevenCounts.x1
#print axioms Erdos132.WeiElevenCounts.x2
#print axioms Erdos132.WeiElevenCounts.x3
#print axioms Erdos132.WeiElevenCounts.x4
#print axioms Erdos132.WeiElevenCounts.classes
