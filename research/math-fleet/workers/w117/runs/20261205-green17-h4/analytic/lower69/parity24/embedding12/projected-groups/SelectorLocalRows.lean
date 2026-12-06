import SelectRaw
import DirectPhysical

/-! Source-clause elimination by arithmetic progression parameters and by local selector coordinates. -/
namespace Green17Projected.Direct

private theorem fromMember (xs : List (List Int)) (v : Nat → Bool) (h : (source xs).eval v=true)
    (row : Clause) (member : row∈rows xs) : Green17Direct.Blocked v row := by
  have mem : row∈(source xs).clauses := by
    change row∈(rows xs).toArray
    simpa using member
  exact Green17Direct.blocked_of_eval v row (Array.all_eq_true_iff_forall_mem.mp h row mem)

def progression (m : Nat) (pol : Bool) (d a : Nat) : Clause :=
  (List.range (m+1)).map fun j => (a+j*(d+1),pol)

theorem geometric (xs : List (List Int)) (v : Nat → Bool) (h : (source xs).eval v=true)
    (m : Nat) (pol : Bool) (d a : Nat)
    (kind : (m=2 ∧ pol=false) ∨ (m=16 ∧ pol=true))
    (distance : d<277/m) (start : a<278-m*(d+1)) :
    Green17Direct.Blocked v (progression m pol d a) := by
  have localRow : progression m pol d a ∈ geometry m pol :=
    List.mem_flatMap.mpr ⟨d,List.mem_range.mpr distance,List.mem_map.mpr ⟨a,List.mem_range.mpr start,rfl⟩⟩
  have standard : progression m pol d a ∈ geom := by
    rcases kind with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact List.mem_append_left _ localRow
    · exact List.mem_append_right _ localRow
  exact fromMember xs v h _ (List.mem_append_left _ (List.mem_append_left _ standard))

theorem selector (xs : List (List Int)) (v : Nat → Bool) (h : (source xs).eval v=true) :
    Green17Direct.Blocked v ((bits xs).map (fun i => (278+i,true))) :=
  fromMember xs v h _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_cons_self)))

theorem implication (xs : List (List Int)) (v : Nat → Bool) (h : (source xs).eval v=true)
    (i : Nat) (l : Int) (inRange : i<xs.length) (inCube : l∈xs[i]?.getD []) :
    Green17Direct.Blocked v [(278+i,false),(cell l,required l)] :=
  fromMember xs v h _ (List.mem_append_right _ (List.mem_flatMap.mpr
    ⟨i,List.mem_range.mpr inRange,List.mem_map.mpr ⟨l,inCube,rfl⟩⟩))

#print axioms geometric
#print axioms selector
#print axioms implication
end Green17Projected.Direct
