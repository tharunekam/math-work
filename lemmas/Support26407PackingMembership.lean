prelude
import Support26407PhysicalMask

namespace Support26407PackingPhysical
open Support26407DirectMasks Support26407PhysicalMask

def actual (a : Arm) (V : List Nat) := encode (fun p => V.contains p) (names a)

theorem actual_fields (a : Arm) (V : List Nat) (base : anchors a ⊆ V) :
    (anchors a ++ selected a (actual a V)).Nodup ∧ (anchors a ++ selected a (actual a V)) ⊆ V := by
  have eq : selected a (actual a V) = (names a).filter (fun p => V.contains p) := choose_encode _ _
  have nd : (anchors a ++ names a).Nodup := by cases a <;> decide +kernel
  rw [eq]
  constructor
  · exact ((List.filter_sublist (p := fun p => V.contains p) (l := names a)).append_left
      (anchors a)).nodup nd
  · intro p hp
    obtain left | right := List.mem_append.mp hp
    · exact base left
    · exact List.contains_iff_mem.mp (List.mem_filter.mp right).2

#print axioms actual_fields
end Support26407PackingPhysical
