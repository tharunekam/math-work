import Alternative41Disjunction
namespace Alternative41SourceProbe
def caps : List Nat := [1, 1303, 3301, 3361, 8191, 4301203, 4379383, 10672873, 11094661, 27038491, 27529951, 14456343283, 35231153773, 35871526153, 90876368251, 118411907831053]

private theorem cap_index {C : Nat} (hc : C ∈ caps) :
    ∃ j : Fin 16, C = Alternative41Seeds.anchorProduct j := by
  simp only [caps,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨0,by decide +kernel⟩
  · exact ⟨1,by decide +kernel⟩
  · exact ⟨2,by decide +kernel⟩
  · exact ⟨3,by decide +kernel⟩
  · exact ⟨4,by decide +kernel⟩
  · exact ⟨5,by decide +kernel⟩
  · exact ⟨6,by decide +kernel⟩
  · exact ⟨7,by decide +kernel⟩
  · exact ⟨8,by decide +kernel⟩
  · exact ⟨9,by decide +kernel⟩
  · exact ⟨10,by decide +kernel⟩
  · exact ⟨11,by decide +kernel⟩
  · exact ⟨12,by decide +kernel⟩
  · exact ⟨13,by decide +kernel⟩
  · exact ⟨14,by decide +kernel⟩
  · exact ⟨15,by decide +kernel⟩


example {e a : Nat} (le : 1048576 ≤ e) (h64 : 64 ≤ a) :
    2^64 ≤ 2^a ∧ 2^64 ≤ 41^e := by
  have hu : 2^64 ≤ 2^a := Nat.pow_le_pow_right (by decide) h64
  have hv : 2^64 ≤ 41^e :=
    Nat.le_trans (by decide : 2^64 ≤ 41^64) (Nat.pow_le_pow_right (by decide) (by omega))
  exact ⟨hu,hv⟩
#print axioms cap_index
end Alternative41SourceProbe
