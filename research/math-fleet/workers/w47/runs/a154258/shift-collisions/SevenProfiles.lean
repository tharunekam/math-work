module
prelude
public import DuplicateScanAll
import Init.RCases
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

@[expose] public section
namespace A154258.SevenProfiles
open A154258.SquareProgression A154258.DuplicateProfiles

def evenQs : List Nat := [2,3,5,7,11,31,41,61]

private theorem even_return : residues 179096610 240 = residues 179096610 0 := by decide
private theorem even_table : scan 179096610 98400744 evenQs 240 (window 179096610 0) = true := by decide

theorem even_large (k : Nat) : badShift 179096610 98400744 (shift 11 k) evenQs = true ∧
    (k%3=1 → badShift 179096610 98400744 (shift 9 k) evenQs = true) :=
  scan_all (by decide : 0 < 240) (by decide) even_return even_table k

theorem even_small (d : Nat) (hd : d=9 ∨ d=14 ∨ d=17 ∨ d=22 ∨ d=30 ∨ d=59) :
    badShift 179096610 98400744 d evenQs = true := by
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

def oddQs : List Nat := [2,3,7,17,23,47,107,1103]

private theorem odd_return : residues 91092620514 288 = residues 91092620514 0 := by decide
private theorem odd_table : scan 91092620514 65570944797 oddQs 288 (window 91092620514 0) = true := by decide

theorem odd_large (k : Nat) : badShift 91092620514 65570944797 (shift 11 k) oddQs = true ∧
    (k%3=1 → badShift 91092620514 65570944797 (shift 9 k) oddQs = true) :=
  scan_all (by decide : 0 < 288) (by decide) odd_return odd_table k

theorem odd_small (d : Nat) (hd : d=9 ∨ d=14 ∨ d=17 ∨ d=22 ∨ d=30 ∨ d=59) :
    badShift 91092620514 65570944797 d oddQs = true := by
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

end A154258.SevenProfiles
#print axioms A154258.SevenProfiles.even_large
#print axioms A154258.SevenProfiles.odd_large
