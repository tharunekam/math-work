import ShallowStrip

namespace PentominoShallow

def merge (s t : Tile) : Tile :=
  (s.1 ||| t.1, s.2.1 ||| t.2.1, s.2.2 ||| t.2.2)

def choices : List Tile → List Tile
  | [] => [(0,0,0)]
  | t::rest =>
    let tail := choices rest
    tail ++ ((tail.filter fun s => free s.1 s.2.1 s.2.2 t).map fun s => merge s t)

/-- A physically disjoint selection of anchored tiles has one three-column
occupancy profile. Omitting a tile always preserves the selected footprint. -/
inductive Realizes : List Tile → Tile → Prop
  | empty : Realizes [] (0,0,0)
  | skip {rest s t} : Realizes rest s → Realizes (t::rest) s
  | take {rest s t} : Realizes rest s → free s.1 s.2.1 s.2.2 t = true →
      Realizes (t::rest) (merge s t)

theorem represented {rest : List Tile} {s : Tile} (hs : Realizes rest s) : s ∈ choices rest := by
  induction hs with
  | empty => simp [choices]
  | skip _ ih => exact List.mem_append_left _ ih
  | take taken disjoint ih =>
    apply List.mem_append_right
    apply List.mem_map.mpr
    exact ⟨_,List.mem_filter.mpr ⟨ih,disjoint⟩,rfl⟩

theorem choices_count : (choices tiles).length = 99 := by decide +kernel

def successors (holes state : Nat) : List Nat :=
  let a := state/128
  let b := state%128
  if (a &&& holes) = 0 then
    ((choices tiles).filter fun t =>
      (free (a ||| holes) b 0 t) && ((((a ||| holes) ||| t.1) &&& 31) == 31)).map
      fun t => (b ||| t.2.1)*128+t.2.2
  else []

/-- Every disjoint physical extension filling this mandatory column occurs
in the explicit enumeration of only 99 anchored selections at depth five. -/
theorem successor_contains {holes state : Nat} {t : Tile} (take : Realizes tiles t)
    (clear : state/128 &&& holes = 0)
    (disjoint : free (state/128 ||| holes) (state%128) 0 t = true)
    (full : ((state/128 ||| holes) ||| t.1) &&& 31 = 31) :
    ((state%128 ||| t.2.1)*128+t.2.2) ∈ successors holes state := by
  simp only [successors,clear,if_pos]
  apply List.mem_map.mpr
  exact ⟨t,List.mem_filter.mpr ⟨represented take,by simp [disjoint,full]⟩,rfl⟩

end PentominoShallow

#print axioms PentominoShallow.represented
#print axioms PentominoShallow.successor_contains
