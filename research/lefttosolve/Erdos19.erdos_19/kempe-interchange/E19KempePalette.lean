import E19TwoPassGreedy

namespace E19KempePalette
open E19TwoPassGreedy

def priorities : List (List Nat) :=
  [List.range 12,[10,5,1,8,0,4,9,2,7,11,6,3]]

private def meets (x y : Nat) : Bool := (x &&& y) != 0

private def available (rows : List Slot) (s : Slot) : Nat :=
  rows.foldl (fun d q =>
    if q.color < 12 && meets s.mask q.mask then d &&& (4095 ^^^ 2^q.color) else d) s.domain

private def select (rows : List Slot) : List Slot → Option (Slot × Nat × Nat)
  | [] => none
  | s :: rest =>
    let next := select rows rest
    if s.color != 12 then next else
      let d := available rows s
      let count := countBits 12 d
      match next with
      | none => some (s,d,count)
      | some other => if count ≤ other.2.2 then some (s,d,count) else some other

private def paired (a b : Nat) (s : Slot) : Bool := s.color == a || s.color == b

/-- Union of the point sets of the incident two-color components.
A strict iteration adds at least one of the twelve sites. -/
private def close (rows : List Slot) (a b : Nat) : Nat → Nat → Nat
  | 0,sites => sites
  | fuel+1,sites =>
    let more := rows.foldl (fun mask s =>
      if paired a b s && meets sites s.mask then mask ||| s.mask else mask) sites
    if more == sites then sites else close rows a b fuel more

private def paint (mask c : Nat) (q : Slot) : Slot :=
  if q.mask == mask then {q with color := c} else q

private def swapComponent (rows : List Slot) (chosen : Slot) (c alt : Nat) : Option (List Slot) :=
  if c == alt || !(chosen.domain.testBit c) then none else
    let seeds := rows.foldl (fun mask s =>
      if s.color == c && meets chosen.mask s.mask then mask ||| s.mask else mask) 0
    let sites := close rows c alt 12 seeds
    let selected := fun s => paired c alt s && meets sites s.mask
    let newColor := fun (s : Slot) => if s.color == c then alt else c
    let allowed := rows.all (fun s => !(selected s) ||
      (s.domain.testBit (newColor s) && !(meets chosen.mask s.mask && newColor s == c)))
    if allowed then
      some (rows.map (fun s => if selected s then {s with color := newColor s} else paint chosen.mask c s))
    else none

private def firstSuccess {α : Type} (attempt : Nat → Option α) : List Nat → Option α
  | [] => none
  | h :: t => match attempt h with
    | some x => some x
    | none => firstSuccess attempt t

private def fillWithInterchanges (priority : List Nat) : Nat → List Slot → Option (List Slot)
  | 0,rows => some rows
  | fuel+1,rows => do
    match select rows rows with
    | none => return rows
    | some (chosen,domain,_) =>
      let next ← match priority.find? domain.testBit with
        | some c => some (rows.map (paint chosen.mask c))
        | none => firstSuccess (fun c => firstSuccess (swapComponent rows chosen c) priority) priority
      fillWithInterchanges priority fuel next

def generate (large : List Nat) : Option Nat :=
  let full := E19Packed.keys large
  let ordinary := (full.take (full.length-12)).map initial
  match fill (List.range 12) ordinary.length ordinary with
  | some complete => some (word complete)
  | none =>
    let rec tryLists : List (List Nat) → Option Nat
      | [] => none
      | order :: rest =>
        match fillWithInterchanges order ordinary.length ordinary with
        | some complete => some (word complete)
        | none => tryLists rest
    tryLists priorities

def accepts (rows : List Nat) : Bool :=
  let large := ordered rows
  match generate large with
  | none => false
  | some code => E19Packed.Fast.quick 12 (large,code)

theorem sound {rows : List Nat} (checked : accepts rows = true) :
    ∃ code, rows.Perm (ordered rows) ∧ E19Packed.good 12 (ordered rows,code) = true := by
  cases got : generate (ordered rows) with
  | none => simp [accepts,got] at checked
  | some code =>
    have quick : E19Packed.Fast.quick 12 (ordered rows,code) = true := by
      simpa only [accepts,got] using checked
    exact ⟨code,(List.mergeSort_perm rows _).symm,E19Packed.Fast.quick_sound _ _ quick⟩

end E19KempePalette
#print axioms E19KempePalette.sound
