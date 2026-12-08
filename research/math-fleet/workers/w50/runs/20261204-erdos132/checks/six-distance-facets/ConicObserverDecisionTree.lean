import ConicObserverPruningInputs

namespace Erdos132.ConicForest
open Erdos132.ConicGram (Family originalSite)
open Erdos132.ConicFrame (Diagram)
open Erdos132.ConicSpokes (Anchor Pencil anchor line)
open Erdos132.RealRootCover (Coeffs agree)

abbrev Leaf := Nat × Coeffs

inductive Tree where
  | reject
  | keep
  | split (children : List (List Step × Tree))

def known (bank : List Leaf) (k : Nat) (p : Coeffs) : Bool :=
  bank.any (fun q=>decide (q.1=k) && agree q.2 p)

def extend (k site label : Nat) : Nat := k+label*6^site

def finalKey (k : Nat) (labels : Nat → Nat) : List Nat → Nat
  | [] => k
  | n::ns => finalKey (extend k n (labels n)) labels ns

def gradeTree (F : Family) (C : Diagram) (A : Anchor) (bank : List Leaf) :
    List Nat → List Pencil → Nat → Coeffs → Tree → Bool
  | [], _, k, p, .keep => known bank k p
  | _, _, _, p, .reject => agree p [1]
  | n::ns, hist, k, p, .split cs =>
    (List.range 6).all (fun h=>
      let L:=line F C A n h
      let child:=cs.getD h ([],Tree.reject)
      steps (badList C) p (constraints A L hist) child.1 &&
        gradeTree F C A bank ns (hist++[L]) (extend k n h) (last p child.1) child.2)
  | _,_,_,_,_ => false

def anchorKey (F : Family) (i j k : Nat) : Nat :=
  extend (extend (extend 0 (originalSite F 0) i) (originalSite F 1) j) (originalSite F 2) k

structure ChartClaim where
  i : Nat
  j : Nat
  k : Nat
  other : List Nat
  start : Step
  paths : Tree
  bank : List Leaf

def chartGrade (F : Family) (C : Diagram) (T : ChartClaim) : Bool :=
  let A:=anchor C T.i T.j T.k
  checkStep (badList C) [] (initial A) T.start &&
  gradeTree F C A T.bank T.other [] (anchorKey F T.i T.j T.k) T.start.out T.paths

end Erdos132.ConicForest
