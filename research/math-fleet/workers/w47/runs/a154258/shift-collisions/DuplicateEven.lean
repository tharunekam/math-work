module
prelude
public import DuplicateScanAll
import Init.Omega
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

@[expose] public section
namespace A154258.DuplicateProfiles
open A154258.SquareProgression

private theorem data_ok : scan evenMod evenResidue evenQs 1680 (window evenMod 0) = true := by decide
private theorem return_ok : residues evenMod 1680 = residues evenMod 0 := by decide

theorem even_large (k : Nat) :
    badShift evenMod evenResidue (shift 11 k) evenQs = true ∧
    (k%3=1 → badShift evenMod evenResidue (shift 9 k) evenQs = true) :=
  scan_all (by decide : 0 < 1680) (by decide) return_ok data_ok k

theorem even_small (d : Nat) (hd : d=9 ∨ d=14 ∨ d=17 ∨ d=22 ∨ d=30 ∨ d=59) :
    badShift evenMod evenResidue d evenQs = true := by
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

end A154258.DuplicateProfiles
#print axioms A154258.DuplicateProfiles.even_large
#print axioms A154258.DuplicateProfiles.even_small
