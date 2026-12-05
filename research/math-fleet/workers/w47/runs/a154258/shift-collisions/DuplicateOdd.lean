module
prelude
public import DuplicateScanAll
import Init.Omega
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

@[expose] public section
namespace A154258.DuplicateProfiles
open A154258.SquareProgression

private theorem data_ok : scan oddMod oddResidue oddQs 720 (window oddMod 0) = true := by decide
private theorem return_ok : residues oddMod 720 = residues oddMod 0 := by decide

theorem odd_large (k : Nat) :
    badShift oddMod oddResidue (shift 11 k) oddQs = true ∧
    (k%3=1 → badShift oddMod oddResidue (shift 9 k) oddQs = true) :=
  scan_all (by decide : 0 < 720) (by decide) return_ok data_ok k

theorem odd_small (d : Nat) (hd : d=9 ∨ d=14 ∨ d=17 ∨ d=22 ∨ d=30 ∨ d=59) :
    badShift oddMod oddResidue d oddQs = true := by
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

end A154258.DuplicateProfiles
#print axioms A154258.DuplicateProfiles.odd_large
#print axioms A154258.DuplicateProfiles.odd_small
