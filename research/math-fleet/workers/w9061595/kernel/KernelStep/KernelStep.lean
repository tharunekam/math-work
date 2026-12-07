import EnumCoverage
import Mathlib.Data.List.Sort

/-! The supplied sparse hints choose a vertex to individualize only when needed.
The resulting point order is a candidate witness. Its image is checked explicitly. -/
namespace E19Enum.KernelStep
open E19Enum

private def linksAt (s : State) (v : Nat) : List (Nat × Nat) := s.filterMap fun t =>
  let (a,b,c) := fastDecode t
  if v == a then some (b,c) else if v == b then some (a,c)
  else if v == c then some (a,b) else none

private def allLinks (s : State) : Array (List (Nat × Nat)) :=
  ((List.range 11).map (linksAt s)).toArray

private def pointSig (links : Array (List (Nat × Nat))) (color : Array Nat) (v : Nat) : Nat :=
  let ns := links[v]?.getD []
  let adjacent := (ns.map fun (x,y) =>
    let a := color[x]?.getD 0
    let b := color[y]?.getD 0
    min a b * 11 + max a b).insertionSort (fun a b : Nat => a ≤ b)
  let ss := adjacent.foldl (fun s k => s*128+k) 0
  ((color[v]?.getD 0)*6+ns.length) * (2^35) + ss * 2^(7*(5-ns.length))

private def groupsWith (value : Array Nat) (ids : List Nat) : List (List Nat) :=
  ids.foldr (fun i gs => match gs with
    | [] => [[i]]
    | g::rest =>
      if value[i]? == g.head?.bind (fun v => value[v]?) then (i::g)::rest
      else [i]::g::rest) []

private def splitOnce (links : Array (List (Nat × Nat))) (color : Array Nat) : List (List Nat) :=
  let sig := ((List.range 11).map (pointSig links color)).toArray
  let ids := (List.range 11).insertionSort (fun u v =>
    (sig[u]?.getD 0)*16+u ≤ (sig[v]?.getD 0)*16+v)
  groupsWith sig ids

private def colorOf (groups : List (List Nat)) : Array Nat :=
  (groups.zipIdx).foldl (fun cs (g,i) => g.foldl (fun a v => a.setIfInBounds v i) cs)
    (Array.replicate 11 0)

private def stable (links : Array (List (Nat × Nat))) : Nat → Array Nat → Nat → List (List Nat)
  | 0,c,_ => splitOnce links c
  | fuel+1,c,oldCount =>
    let gs := splitOnce links c
    if gs.length == oldCount then gs else stable links fuel (colorOf gs) gs.length

private def twins (s : State) (links : Array (List (Nat × Nat))) (u v : Nat) : Bool :=
  let lu := links[u]?.getD []
  lu.length == (links[v]?.getD []).length && lu.all fun (x,y) =>
    x == v || y == v || s.contains (idOf v x y)

private def ambiguous (s : State) (links : Array (List (Nat × Nat))) (g : List Nat) : Bool :=
  match g with
  | [] => false
  | u::us => us.any fun v => !(twins s links u v)

private def guideAux (s : State) (links : Array (List (Nat × Nat))) :
    Nat → Array Nat → Nat → Nat → List Nat
  | 0,_,_,_ => List.range 11
  | fuel+1,color,oldCount,hint =>
    let gs := stable links 11 color oldCount
    let g := gs.foldl (fun best block =>
      if ambiguous s links block && (best.isEmpty || block.length < best.length)
        then block else best) ([] : List Nat)
    if g.isEmpty then
      let order := gs.flatten
      (List.range 11).map fun i => order.idxOf i
    else
      let v := g[hint%11]?.getD 0
      guideAux s links fuel ((colorOf gs).setIfInBounds v gs.length) (gs.length+1) (hint/11)

/-- An actual vertex permutation is checked after this computation. -/
def guided (s : State) (hint : Nat) : List Nat :=
  guideAux s (allLinks s) 12 (Array.replicate 11 0) 1 hint

def sortedImage (p source : List Nat) : State :=
  (source.map (imageId p)).insertionSort (fun a b : Nat => a ≤ b)

theorem sortedImage_eq (p source : List Nat) : sortedImage p source = orderedImage p source := by
  exact (List.mergeSort_eq_insertionSort (fun a b : Nat => a ≤ b) _).symm

def explicitMatch (next : Array State) (source p : List Nat) (row : Nat) : Bool :=
  permutationOK p && (next[row]? == some (sortedImage p source))

theorem explicitMatch_sound {next : Array State} {source p : List Nat} {row : Nat}
    (h : explicitMatch next source p row = true) :
    permutationOK p = true ∧ next[row]? = some (orderedImage p source) := by
  simpa only [explicitMatch, Bool.and_eq_true, beq_iff_eq, sortedImage_eq] using h

def step (next : Array State) (s : State) (extra hint : Nat) : Bool :=
  let source := extra::s
  let p := guided source hint
  let target := sortedImage p source
  permutationOK p && (next[findRow next target]? == some target)

theorem step_sound {next : Array State} {s : State} {extra hint : Nat}
    (h : step next s extra hint = true) :
    ∃ (p : List Nat) (row : Nat), permutationOK p = true ∧
      next[row]? = some (orderedImage p (extra::s)) := by
  let p := guided (extra::s) hint
  let row := findRow next (sortedImage p (extra::s))
  exact ⟨p, row, explicitMatch_sound (show explicitMatch next (extra::s) p row = true from h)⟩

def rowCheck (next : Array State) (s : State) (hint : Nat → Nat) : Bool :=
  let used := occupied s
  (List.range 165).all fun t => (used &&& pairMask t != 0) || step next s t (hint t)

theorem rowCheck_sound {next : Array State} {s : State} {hint : Nat → Nat}
    (h : rowCheck next s hint = true) {t : Nat} (ht : t < 165) (valid : allowed s t = true) :
    ∃ (p : List Nat) (row : Nat), permutationOK p = true ∧ next[row]? = some (orderedImage p (t::s)) := by
  have hz : occupied s &&& pairMask t = 0 := by
    simpa only [allowed, ht, decide_true, Bool.true_and, beq_iff_eq] using valid
  have ha := List.all_eq_true.mp h t (List.mem_range.mpr ht)
  apply step_sound (hint := hint t)
  simpa [hz] using ha

end E19Enum.KernelStep

