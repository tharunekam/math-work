import PhysicalObserverRowCore

namespace Erdos132.ObserverPatterns
open Erdos132.RoundedInterval
open Erdos132.ObserverInterval (PointBox stride brackets metric)

structure Entry where
  word : Nat
  seed : Seed

structure Observer where
  word : Nat
  pos : PointBox
  rad : Box
  valid : Bool

def seedAgrees (F : Frame) (e : Entry) : Bool :=
  let t:=e.seed.indices
  let c:=e.seed.colors
  decide (t ∈ F.good) && (spoke e.word t.1==c.1 && spoke e.word t.2.1==c.2.1 &&
     spoke e.word t.2.2==c.2.2) &&
    (if e.seed.common then decide (c=(5,5,5)) else decide (c.1<5 ∧ c.2.1<5 ∧ c.2.2<5))

def makeObserver (F : Frame) (e : Entry) : Observer :=
  let p:=seedPoint F e.seed
  let measured:=vertices.map (fun i=>metric stride p (atPoint F i))
  let d:=vertices.foldl (fun u i=>if spoke e.word i=5 then brackets u (measured.getD i zero) else u) (radius F 5)
  ⟨e.word,p,d,seedAgrees F e && p.1.ok && p.2.ok && measured.all (fun b=>b.ok) && d.ok⟩

def bump (cs : List Nat) (i : Nat) : List Nat := cs.modify i Nat.succ

def initial (M : Model) : List Nat :=
  pairs.foldl (fun cs p=>bump cs (pairHue M p)) (List.replicate 6 0)

def addSpokes (cs : List Nat) (word : Nat) : List Nat :=
  vertices.foldl (fun n i=>bump n (spoke word i)) cs

def fits (cap : Nat) (counts : List Nat) : Bool := counts.all (fun n=>decide (n≤cap))

def finishEdges (F : Frame) (cap : Nat) (new : Observer)
    (continue : Box → List Nat → Bool) : List Observer → Box → List Nat → Bool
  | [], di, counts => continue di counts
  | old::others, di, counts =>
    let v:=metric stride new.pos old.pos
    (List.range 6).any (fun c=>
      let n:=bump counts c
      fits cap n &&
      (if c=5 then !disjoint v di && finishEdges F cap new continue others (brackets v di) n
       else !disjoint v (radius F c) && finishEdges F cap new continue others di n))

def tails {α : Type} : List α → List (α × List α)
  | [] => []
  | h::t => (h,t)::tails t

/-- Enumerate one row per distinct observer and test each edge against a
single shared diameter and the six actual multiplicity bounds. -/
def extend (F : Frame) (cap : Nat) : Nat → List Observer → List Observer → Box → List Nat → Bool
  | 0, _, _, _, _ => true
  | n+1, pool, prior, di, counts =>
    (tails pool).any (fun item=>
      let cand:=item.1
      let rest:=item.2
      let tally:=addSpokes counts cand.word
      decide (n≤rest.length) && !disjoint di cand.rad && fits cap tally &&
        finishEdges F cap cand
          (fun dd cs=>extend F cap n rest (cand::prior) dd cs) prior (brackets di cand.rad) tally)

def noCappedFive (M : Model) (entries : List Entry) : Bool :=
  let F:=frame M
  let all:=entries.map (makeObserver F)
  all.all (fun a=>a.valid) &&
    all.all (fun a=>all.all (fun b=>(metric stride a.pos b.pos).ok)) &&
    !extend F 15 5 all [] (radius F 5) (initial M)

def rowAndExtension (M : Model) (es : List Entry) : Bool :=
  rowCoverage M (es.map Entry.word) && noCappedFive M es

end Erdos132.ObserverPatterns
