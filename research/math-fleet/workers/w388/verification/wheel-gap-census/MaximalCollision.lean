prelude
import Init.Omega
import Init.Data.Nat.Coprime
import Init.Data.List.Nat.Range
import Init.Data.List.Lemmas

namespace Wheel73

def oldPeriod : Nat := 557940830126698960967415390
def start : Nat := 7749922993964328243187816621

def offsets (P : Nat) : List Nat :=
  (List.range 191).filter fun i => decide ((start+i).Coprime P)

theorem old_offsets : offsets oldPeriod = [0,10,156,190] := by decide
theorem new_offsets : offsets (oldPeriod*73) = [0,190] := by decide
theorem two_removed : (start+10)%73 = 0 ∧ (start+156)%73 = 0 := by decide

private theorem offset_mem (P i : Nat) (hi : i ≤ 190) :
    i ∈ offsets P ↔ (start+i).Coprime P := by
  have bound : i < 191 := by omega
  simp [offsets, bound]

theorem old_unit_offset_iff (i : Nat) (hi : i ≤ 190) :
    (start+i).Coprime oldPeriod ↔ i=0 ∨ i=10 ∨ i=156 ∨ i=190 := by
  rw [←offset_mem oldPeriod i hi, old_offsets]
  simp

theorem new_unit_offset_iff (i : Nat) (hi : i ≤ 190) :
    (start+i).Coprime (oldPeriod*73) ↔ i=0 ∨ i=190 := by
  rw [←offset_mem (oldPeriod*73) i hi, new_offsets]
  simp

#print axioms old_offsets
#print axioms new_offsets
#print axioms two_removed
#print axioms old_unit_offset_iff
#print axioms new_unit_offset_iff

end Wheel73
