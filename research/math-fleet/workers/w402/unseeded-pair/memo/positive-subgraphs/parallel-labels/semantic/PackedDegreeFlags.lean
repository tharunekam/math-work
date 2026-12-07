import GraphCore

namespace W402.GrowthProgram.FastDegrees
open W402.EndpointMasks

def flagsMask (width : Nat) (test : Nat → Bool) : Nat :=
  unionMasks (((List.range width).filter test).map fun index => 2^index)

theorem flagsMask_member (width : Nat) (test : Nat → Bool) (index : Nat) :
    (flagsMask width test).testBit index = true ↔ index < width ∧ test index = true := by
  rw [flagsMask, member_unionMasks]
  constructor
  · rintro ⟨mask, member, hit⟩
    obtain ⟨i, chosen, rfl⟩ := List.mem_map.mp member
    rw [Nat.testBit_two_pow] at hit
    have equal := of_decide_eq_true hit
    subst index
    obtain ⟨bound, property⟩ := List.mem_filter.mp chosen
    exact ⟨List.mem_range.mp bound, property⟩
  · intro selected
    refine ⟨2^index, List.mem_map.mpr ⟨index, ?_, rfl⟩, Nat.testBit_two_pow_self⟩
    exact List.mem_filter.mpr ⟨List.mem_range.mpr selected.1, selected.2⟩

private theorem same_bool (a b : Bool) (equiv : a = true ↔ b = true) : a = b := by
  cases a <;> cases b <;> simp_all

theorem intersects_flags (row width : Nat) (test : Nat → Bool) :
    decide (row &&& flagsMask width test ≠ 0) =
      (List.range width).any (fun i => row.testBit i && test i) := by
  apply same_bool
  rw [decide_eq_true_eq, List.any_eq_true]
  constructor
  · intro nonzero
    let i := (row &&& flagsMask width test).log2
    have present : (row &&& flagsMask width test).testBit i = true := Nat.testBit_log2 nonzero
    rw [Nat.testBit_and] at present
    obtain ⟨edge, chosen⟩ := Bool.and_eq_true_iff.mp present
    obtain ⟨bounded, enabled⟩ := (flagsMask_member width test i).mp chosen
    exact ⟨i, List.mem_range.mpr bounded, Bool.and_eq_true_iff.mpr ⟨edge, enabled⟩⟩
  · rintro ⟨i, inside, both⟩ zero
    obtain ⟨edge, enabled⟩ := Bool.and_eq_true_iff.mp both
    have chosen := (flagsMask_member width test i).mpr ⟨List.mem_range.mp inside, enabled⟩
    have positive : (row &&& flagsMask width test).testBit i = true := by
      rw [Nat.testBit_and]
      exact Bool.and_eq_true_iff.mpr ⟨edge, chosen⟩
    simpa [zero] using positive

end W402.GrowthProgram.FastDegrees

#print axioms W402.GrowthProgram.FastDegrees.flagsMask_member
#print axioms W402.GrowthProgram.FastDegrees.intersects_flags
