import BatchRoute

/-! Construct routing controls from variable-number bit planes. -/
namespace W40BitRoute

def comparisons (planes : List Nat) (lower shift : Nat) : Nat × Nat :=
  planes.foldl (fun (p : Nat × Nat) b =>
    let x := b &&& lower
    let y := (b >>> shift) &&& lower
    let different := x ^^^ y
    let same := lower ^^^ different
    ((p.1 &&& same) ||| (x &&& different), (p.2 &&& same) ||| (y &&& different))) (0,0)

def sortingStep (all ascending lower shift : Nat) (state : List Stage × List Nat) :
    List Stage × List Nat :=
  let cmp := comparisons state.2 lower shift
  let ctrl := (cmp.1 &&& ascending) ||| (cmp.2 &&& (all ^^^ ascending))
  let stage := (shift, ctrl ||| (ctrl <<< 1))
  (stage::state.1, state.2.map (fun x => switch x stage))

def makeSorting (levels all : Nat) (pattern : List Nat) (planes : List Nat) :
    List Stage × List Nat :=
  (List.range levels).foldl (fun state k =>
    ((List.range (k+1)).reverse).foldl (fun st j =>
      sortingStep all (pattern[k+1]?.getD 0) (pattern[j]?.getD 0) (2 <<< j) st) state)
    ([],planes)

def validCopies (all : Nat) (planes : List Nat) (j : Nat) : Stage :=
  let stride := 2 <<< j
  let init := all &&& (all <<< stride)
  let m := planes.foldl (fun m b => m ^^^ (m &&& (b ^^^ (b <<< stride)))) init
  (stride, m ||| (m <<< 1))

end W40BitRoute

namespace W40BitRoute

def lowStages (levels all : Nat) : List Nat :=
  (List.range levels).map (fun j => all / (2^(2 <<< j) + 1)) ++ [all]

def equalLabel (all key : Nat) (planes : List Nat) : Nat :=
  (planes.foldl (fun (state : Nat × Nat) b =>
    (state.1 &&& (if state.2 % 2 = 1 then b else all ^^^ b), state.2 / 2)) (all,key)).1

def prepare (levels nCopies all neg pad starts : Nat) (planes : List Nat) : Circuit × List Nat :=
  let route := makeSorting levels all (lowStages levels all) planes
  (⟨route.1.reverse, route.1, (List.range nCopies).map (validCopies all route.2),
    neg, pad, starts⟩, route.2)

def oneSeed (all : Nat) (sorted : List Nat) (units : List (Nat × Bool)) : Nat :=
  units.foldl (fun mask (k,b) =>
    mask ||| ((equalLabel all k sorted) <<< b.toNat)) 0

def batchSeeds (width all : Nat) (sorted : List Nat)
    (rows : List (List (Nat × Bool))) : Nat :=
  rows.foldr (fun row tail => oneSeed all sorted row ||| (tail <<< width)) 0

end W40BitRoute
