import Init

namespace Erdos132.EightDistanceRankCharts

set_option maxRecDepth 200000
set_option maxHeartbeats 0

abbrev Point := Int × Int
inductive Rule
  | bisector (i j : Nat)
  | circle (o i j : Nat)
deriving Inhabited

def add (a b : Point) : Point := (a.1+b.1,a.2+b.2)
def sub (a b : Point) : Point := (a.1-b.1,a.2-b.2)
def scale (k : Int) (a : Point) : Point := (k*a.1,k*a.2)
def quarter (a : Point) : Point := (-a.2,a.1)
def norm (a : Point) : Int := a.1^2+a.2^2

def pairs (n : Nat) : List (Nat × Nat) :=
  (List.range n).flatMap fun i =>
    (List.range (n-(i+1))).map fun t => (i,i+1+t)

def rules (n : Nat) : List Rule :=
  (pairs n).map (fun ij => .bisector ij.1 ij.2) ++
  (List.range n).flatMap (fun o => (pairs n).map (fun ij => .circle o ij.1 ij.2))

def advance (B : List Point) (t : Int) : Rule → List Point
  | .bisector i j =>
      let a := B[i]!
      let b := B[j]!
      B.map (scale 2) ++ [add (add a b) (scale (2*t) (quarter (sub b a)))]
  | .circle o i j =>
      let v := sub B[j]! B[i]!
      let d := 1+t^2
      B.map (scale d) ++ [add (scale d B[o]!)
        (add (scale (1-t^2) v) (scale (2*t) (quarter v)))]

def palette (B : List Point) : List Int :=
  ((pairs B.length).map fun ij => norm (sub B[ij.1]! B[ij.2]!)).eraseDups

def noExtra (B : List Point) : Bool := Id.run do
  let L := palette B
  let p := B[0]!
  let a := B[1]!
  let b := B[2]!
  let A := scale 2 (sub a p)
  let E := scale 2 (sub b p)
  let h := A.1*E.2-A.2*E.1
  let Lh := L.map (fun v => v*h^2)
  let h2 := h^2
  let ps := B.map (scale h)
  let ca := norm a-norm p
  let cb := norm b-norm p
  if h == 0 || L.length != 8 || L.contains 0 then return false
  return L.all fun u => L.all fun v => L.all fun w =>
    let c := ca+u-v
    let d := cb+u-w
    let x : Point := (c*E.2-A.2*d,A.1*d-c*E.1)
    norm (sub x ps[0]!) != u*h2 || ps.any (fun z => !(Lh.contains (norm (sub x z))))

def core : List Point := [(0,0),(1,0),(12,31)]

def firstChart (i : Nat) : Bool :=
  let P := advance core 17 ((rules 3)[i]!)
  (palette P).length == 5 && (rules 4).all (fun r => noExtra (advance P 41 r))

theorem chart_0 : firstChart 0 = true := by decide +kernel
theorem chart_1 : firstChart 1 = true := by decide +kernel
theorem chart_2 : firstChart 2 = true := by decide +kernel
theorem chart_3 : firstChart 3 = true := by decide +kernel
theorem chart_4 : firstChart 4 = true := by decide +kernel
theorem chart_5 : firstChart 5 = true := by decide +kernel
theorem chart_6 : firstChart 6 = true := by decide +kernel
theorem chart_7 : firstChart 7 = true := by decide +kernel
theorem chart_8 : firstChart 8 = true := by decide +kernel
theorem chart_9 : firstChart 9 = true := by decide +kernel
theorem chart_10 : firstChart 10 = true := by decide +kernel
theorem chart_11 : firstChart 11 = true := by decide +kernel

theorem chart_counts : (rules 3).length=12 ∧ (rules 4).length=30 := by decide +kernel

#print axioms chart_0
#print axioms chart_1
#print axioms chart_2
#print axioms chart_3
#print axioms chart_4
#print axioms chart_5
#print axioms chart_6
#print axioms chart_7
#print axioms chart_8
#print axioms chart_9
#print axioms chart_10
#print axioms chart_11
#print axioms chart_counts
end Erdos132.EightDistanceRankCharts
