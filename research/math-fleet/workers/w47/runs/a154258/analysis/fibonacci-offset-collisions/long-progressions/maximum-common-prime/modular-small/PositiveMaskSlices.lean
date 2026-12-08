import PositiveMaskData
set_option maxHeartbeats 0
namespace A154258.MaximumCommonPrime.Positive

def slice (s b : Nat) : Bool := (List.range 8).all (fun t =>
  if 8*b+t<46 then entryB s (8*b+t) else true)

theorem from_slices {s : Nat} (parts : ∀ b : Fin 6, slice s b.val=true)
    (j : Fin 46) : entryB s j.val=true := by
  have p := parts ⟨j.val/8,by omega⟩
  have z := (List.all_eq_true.mp p) (j.val%8) (List.mem_range.mpr (by omega))
  change (if 8*(j.val/8)+j.val%8<46 then entryB s (8*(j.val/8)+j.val%8) else true)=true at z
  rwa [show 8*(j.val/8)+j.val%8=j.val by omega, if_pos j.isLt] at z

#print axioms from_slices
end A154258.MaximumCommonPrime.Positive
