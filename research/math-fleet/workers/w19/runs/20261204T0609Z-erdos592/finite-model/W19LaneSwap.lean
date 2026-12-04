/- SPDX-License-Identifier: Apache-2.0
Swapping the two marks at every leaf exchanges exactly the projected
height profiles and changes the physical chronological masks pointwise.
-/
import W19HeardPivot
namespace W19LaneSwap
open W19PredictedHeader W19MaskedOwnerTree W19OwnerTraversal W19PrunedGaps W19GapSchedule

def swap : HeaderReader → HeaderReader
  | .first => .second
  | .second => .first
  | .both => .both

theorem reads (r : HeaderReader) (b : Bool) : (swap r).reads b=r.reads (!b) := by
  cases b <;> cases r <;> rfl

def kids {α β : Type} (f : α → β) (x : Kids α) : Kids β := ⟨f x.first,x.rest.map f⟩

theorem items {α β : Type} (f : α → β) (x : Kids α) : (kids f x).items=x.items.map f := rfl

def flipTree (t : Tree) : Tree := t.map (kids (kids swap))

theorem masks (t : Tree) : leavesOf (flipTree t)=(leavesOf t).map swap := by
  simp [flipTree,leavesOf,items,List.flatMap_map,List.map_flatMap]

theorem profile (b : Bool) (t : Tree) : actual b (flipTree t)=actual (!b) t := by
  have hb (v : Block) : physicalBlock b (kids swap v)=physicalBlock (!b) v := by
    simp [physicalBlock,branch,items,List.flatMap_map,reads]
  have hg (v : Group) : physicalGroup b (kids (kids swap) v)=physicalGroup (!b) v := by
    simp [physicalGroup,branch,items,List.flatMap_map,hb]
  simp [actual,physicalTree,branch,flipTree,List.flatMap_map,hg]
end W19LaneSwap
