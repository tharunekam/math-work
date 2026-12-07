module
prelude
public import PolygonObserverIdentity
public section

namespace Erdos132.PolygonObserverIdentity
abbrev Vertex := P × P
def squareSites (q vx vy : P) : List Vertex :=
  [(q,[]),([],q),(scale (-1) q,[]),([],scale (-1) q),
   (vx,vy),(scale (-1) vy,vx),(scale (-1) vx,scale (-1) vy),(vy,scale (-1) vx)]
def hexCoefficients : List (Int×Int) := [(2,0),(1,1),(-1,1),(-2,0),(-1,-1),(1,-1)]
def hexSites (q vx vy : P) : List Vertex :=
  hexCoefficients.map (fun (a,b)=>(scale a q,scale b q)) ++
  hexCoefficients.map (fun (a,b)=>(minus (scale a vx) (scale (3*b) vy),plus (scale a vy) (scale b vx)))
def labels (hex : Bool) : List P :=
  if hex then
    let q : P := [1,0,3]
    [q,scale 3 q,scale 4 q] ++ ((hexSites q [1,0,-3] [0,2]).drop 6).map (fun v=>minus (scale 2 q) v.1)
  else
    let q : P := [1,0,1]
    let vx : P := [1,0,-1]
    let vy : P := [0,2]
    [scale 2 q,scale 4 q,plus (scale 2 q) (scale 2 vx),minus (scale 2 q) (scale 2 vx),
      plus (scale 2 q) (scale 2 vy),minus (scale 2 q) (scale 2 vy)]
def oldProduct (f : P→P) : List P→P
  | [] => [1]
  | l::ls => mul (f l) (oldProduct f ls)
structure Frame where
  normNumerator : P
  denominatorSquared : P
  first : P
  remaining : List Vertex
  spoke : Vertex→P→P

def frame (hex : Bool) (i j k : Nat) : Frame :=
  let q : P := if hex then [1,0,3] else [1,0,1]
  let vx : P := if hex then [1,0,-3] else [1,0,-1]
  let vy : P := [0,2]
  let c : Int := if hex then 12 else 4
  let s := scale c q
  let ls := labels hex
  let a := ls.getD i []
  let b := ls.getD j []
  let d := ls.getD k []
  let X := scale (if hex then 3 else 1) (minus b a)
  let Y := if hex then minus (plus (scale 3 a) b) (scale 4 d) else minus (plus a b) (scale 2 d)
  let sy : Int := if hex then 3 else 1
  let r := plus (mul X X) (scale sy (mul Y Y))
  let s2 := mul s s
  let v := if hex then hexSites q vx vy else squareSites q vx vy
  let other := if hex then (v.take 3).drop 2 ++ v.drop 4 else v.drop 3
  let spoke (w : Vertex) (l : P) :=
    minus (minus (plus r s2) (scale (if hex then 12 else 8)
      (plus (mul X w.1) (scale sy (mul Y w.2))))) (scale (c*c) (mul q l))
  ⟨r,s2,spoke (v.getD 0 ([],[])) a,other,spoke⟩

def problem (hex : Bool) (i j k : Nat) : P × List P :=
  let chart:=frame hex i j k
  (mul (minus chart.normNumerator chart.denominatorSquared) chart.normNumerator,
    chart.first :: chart.remaining.map (fun w=>oldProduct (chart.spoke w) (labels hex)))

end Erdos132.PolygonObserverIdentity
