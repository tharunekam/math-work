import Tail139
import BorderClauses139

namespace Green17Tight139

def tailRows : List (Nat × Nat × Nat) := positions.flatMap fun marker =>
  (List.range 14).flatMap fun j => (List.range j).map fun i => (marker,261+i,261+j)

theorem all_tail_rows (f : Nat → Bool) (m : Original278 f) (cap : Green17Prefix204.count f 0 278≤21)
    (row : Nat × Nat × Nat) (inside : row∈tailRows) :
    ¬(f row.1=true ∧ f row.2.1=true ∧ f row.2.2=true) := by
  obtain ⟨a,ha,rest⟩ := List.mem_flatMap.mp inside
  obtain ⟨j,hj,rest⟩ := List.mem_flatMap.mp rest
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp rest
  obtain ⟨b,hb,hx⟩ := List.mem_flatMap.mp ha
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hx
  have beginAt : Borders b := by simpa [starts,Borders] using hb
  intro reds
  exact tail_pair_excluded f m cap b x i j beginAt (List.mem_range.mp hx)
    (List.mem_range.mp hi) (List.mem_range.mp hj) reds.1 reds.2.1 reds.2.2

#print axioms all_tail_rows
end Green17Tight139
