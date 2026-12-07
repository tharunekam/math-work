import Init

/-! Author-supplied coordinates and angle indices are finite witnesses. For
a lattice sample we recompute every squared norm. For a regular sample the
labels are folded cyclic differences, with the radius inserted at step n/6.
The finite rows cover the classification cells described in the companion
note; the external classification itself is a separate mathematical input. -/
namespace Erdos132.SmallPhysicalFrequencies

abbrev Point := Int × Int

inductive Model where
  | triangular (points : List Point) (spectrum : List Int)
  | circular (order take : Nat) (center : Bool)
deriving Repr, DecidableEq

def sq (p q : Point) : Int :=
  let x := p.1-q.1
  let y := p.2-q.2
  x*x+x*y+y*y

def unordered {α β : Type} (f : α → α → β) : List α → List β
  | [] => []
  | v::vs => vs.map (f v) ++ unordered f vs

def labels : Model → List Nat
  | .triangular points spectrum => unordered (fun p q => spectrum.idxOf (sq p q)) points
  | .circular order take center =>
    let vertices := (List.range take).map some ++ (if center then [none] else [])
    unordered (fun i j => match i,j with
      | some a,some b =>
        let k := min (b-a) (order-(b-a))
        if center && order%6 != 0 && 6*k>order then k else k-1
      | _,_ => if order%6==0 then order/6-1 else order/6) vertices

def sites : Model → Nat
  | .triangular points _ => points.length
  | .circular _ take center => take+(if center then 1 else 0)

def pack (xs : List Nat) : Nat := xs.foldr (fun i w => i+8*w) 0

def histogram (k : Nat) (xs : List Nat) : List Nat := (List.range k).map (fun i => xs.count i)

def rare (n : Nat) (counts : List Nat) : Nat := (counts.filter (fun m => 0<m && m≤n)).length

structure Sample where
  n : Nat
  model : Model
  word : Nat
  counts : List Nat
  rareCount : Nat
  correct : (let xs := labels model
             decide (sites model=n ∧ xs.length=n*(n-1)/2 ∧ pack xs=word ∧
               histogram counts.length xs=counts ∧ counts.sum=xs.length ∧ rare n counts=rareCount))=true

set_option maxHeartbeats 0
set_option maxRecDepth 20000

end Erdos132.SmallPhysicalFrequencies
