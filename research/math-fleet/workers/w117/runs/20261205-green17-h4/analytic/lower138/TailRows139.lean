import TailOrder139
import BorderClauses139

namespace Green17Tight139

def triples (base : Nat) : List (Nat × Nat × Nat) := positions.flatMap fun marker =>
  (List.range 14).flatMap fun j => (List.range j).map fun i => (marker,base+i,261+j)
def tailRows := triples 261
def orderRows := triples 244

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem triple_count (base : Nat) : (triples base).length=1638 := by rfl

private theorem triple_marker {a base : Nat} {row : Nat × Nat × Nat}
    (hr : row∈(List.range 14).flatMap (fun j => (List.range j).map fun i => (a,base+i,261+j))) :
    row.1=a := by
  obtain ⟨j,_,hm⟩ := List.mem_flatMap.mp hr
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hm
  rfl

theorem triple_distinct (base : Nat) : (triples base).Nodup := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro a _
    apply List.pairwise_flatMap.mpr
    constructor
    · intro j _
      apply List.pairwise_map.mpr
      apply List.nodup_range.imp
      intro x y neq eq
      exact neq (Nat.add_left_cancel (congrArg (fun t : Nat × Nat × Nat => t.2.1) eq))
    · apply List.nodup_range.imp
      intro j k neq x hx y hy eq
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
      obtain ⟨h,_,rfl⟩ := List.mem_map.mp hy
      exact neq (Nat.add_left_cancel (congrArg (fun t : Nat × Nat × Nat => t.2.2) eq))
  · apply positions_distinct.imp
    intro a b neq x hx y hy eq
    exact neq ((triple_marker hx).symm.trans ((congrArg Prod.fst eq).trans (triple_marker hy)))

private theorem decode {base : Nat} {row : Nat × Nat × Nat} (mem : row∈triples base) :
    ∃ b x i j : Nat, Borders b ∧ x<3 ∧ i<j ∧ j<14 ∧ row=(b+x,base+i,261+j) := by
  obtain ⟨a,ha,rest⟩ := List.mem_flatMap.mp mem
  obtain ⟨j,hj,inner⟩ := List.mem_flatMap.mp rest
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp inner
  obtain ⟨b,hb,hmap⟩ := List.mem_flatMap.mp ha
  obtain ⟨x,hxrange,rfl⟩ := List.mem_map.mp hmap
  exact ⟨b,x,i,j,by simpa [starts,Borders] using hb,List.mem_range.mp hxrange,List.mem_range.mp hi,
    List.mem_range.mp hj,rfl⟩

theorem all_tail_rows (f : Nat → Bool) (m : Original278 f) (cap : Green17Prefix204.count f 0 278≤21)
    (row : Nat × Nat × Nat) (inside : row∈tailRows) :
    ¬(f row.1=true ∧ f row.2.1=true ∧ f row.2.2=true) := by
  obtain ⟨b,x,i,j,hb,hx,ij,lim,rfl⟩ := decode inside
  exact fun rs => tail_pair_excluded f m cap b x i j hb hx ij lim rs.1 rs.2.1 rs.2.2

theorem all_order_rows (f : Nat → Bool) (m : Original278 f) (cap : Green17Prefix204.count f 0 278≤21)
    (row : Nat × Nat × Nat) (inside : row∈orderRows) :
    ¬(f row.1=true ∧ f row.2.1=true ∧ f row.2.2=true) := by
  obtain ⟨b,x,i,j,hb,hx,ij,lim,rfl⟩ := decode inside
  exact fun rs => tail_order_excluded f m cap b x i j hb hx ij lim rs.1 rs.2.1 rs.2.2

#print axioms triple_count
#print axioms triple_distinct
#print axioms all_tail_rows
#print axioms all_order_rows
end Green17Tight139
