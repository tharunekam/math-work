import Fill59
namespace Ramsey552.Slices59MidD
open Rows59 Active59 Fill59
set_option maxRecDepth 32768
set_option maxHeartbeats 2000000

private def o25 : List Move := [⟨5,1,5⟩,⟨25,1,1⟩,⟨25,2,4⟩,⟨25,3,9⟩,⟨25,4,16⟩,⟨25,5,25⟩,⟨25,6,36⟩,⟨25,7,49⟩,⟨25,8,64⟩]
private def s25 : List (List Nat) := []
private def c25 : Cert := []
private theorem moves_25 : moves 25=o25 := by decide
private theorem supports_25 : positiveCover 25 o25 s25=true := by decide
private theorem covered_25 : fullCover 25 s25 c25=true := by decide
private theorem ruled_25 : refused c25=true := by decide
theorem case25 : testLargest 25=true :=
  verified 25 (by decide) o25 s25 c25 moves_25 supports_25 covered_25 ruled_25

private def o26 : List Move := [⟨13,1,2⟩,⟨26,1,1⟩,⟨26,2,4⟩,⟨26,3,9⟩,⟨26,4,16⟩,⟨26,5,25⟩,⟨26,6,36⟩,⟨26,7,49⟩,⟨26,8,64⟩]
private def s26 : List (List Nat) := []
private def c26 : Cert := []
private theorem moves_26 : moves 26=o26 := by decide
private theorem supports_26 : positiveCover 26 o26 s26=true := by decide
private theorem covered_26 : fullCover 26 s26 c26=true := by decide
private theorem ruled_26 : refused c26=true := by decide
theorem case26 : testLargest 26=true :=
  verified 26 (by decide) o26 s26 c26 moves_26 supports_26 covered_26 ruled_26

private def o27 : List Move := [⟨3,1,9⟩,⟨9,1,3⟩,⟨27,1,1⟩,⟨27,2,4⟩,⟨27,3,9⟩,⟨27,4,16⟩,⟨27,5,25⟩,⟨27,6,36⟩,⟨27,7,49⟩,⟨27,8,64⟩]
private def s27 : List (List Nat) := []
private def c27 : Cert := []
private theorem moves_27 : moves 27=o27 := by decide
private theorem supports_27 : positiveCover 27 o27 s27=true := by decide
private theorem covered_27 : fullCover 27 s27 c27=true := by decide
private theorem ruled_27 : refused c27=true := by decide
theorem case27 : testLargest 27=true :=
  verified 27 (by decide) o27 s27 c27 moves_27 supports_27 covered_27 ruled_27

private def o28 : List Move := [⟨4,1,7⟩,⟨7,1,4⟩,⟨14,1,2⟩,⟨28,1,1⟩,⟨28,2,4⟩,⟨28,3,9⟩,⟨28,4,16⟩,⟨28,5,25⟩,⟨28,6,36⟩,⟨28,7,49⟩,⟨28,8,64⟩]
private def s28 : List (List Nat) := []
private def c28 : Cert := []
private theorem moves_28 : moves 28=o28 := by decide
private theorem supports_28 : positiveCover 28 o28 s28=true := by decide
private theorem covered_28 : fullCover 28 s28 c28=true := by decide
private theorem ruled_28 : refused c28=true := by decide
theorem case28 : testLargest 28=true :=
  verified 28 (by decide) o28 s28 c28 moves_28 supports_28 covered_28 ruled_28

private def o29 : List Move := [⟨29,1,1⟩,⟨29,2,4⟩,⟨29,3,9⟩,⟨29,4,16⟩,⟨29,5,25⟩,⟨29,6,36⟩,⟨29,7,49⟩,⟨29,8,64⟩]
private def s29 : List (List Nat) := []
private def c29 : Cert := []
private theorem moves_29 : moves 29=o29 := by decide
private theorem supports_29 : positiveCover 29 o29 s29=true := by decide
private theorem covered_29 : fullCover 29 s29 c29=true := by decide
private theorem ruled_29 : refused c29=true := by decide
theorem case29 : testLargest 29=true :=
  verified 29 (by decide) o29 s29 c29 moves_29 supports_29 covered_29 ruled_29

private def o30 : List Move := [⟨3,1,10⟩,⟨5,1,6⟩,⟨6,1,5⟩,⟨10,1,3⟩,⟨15,1,2⟩,⟨30,1,1⟩,⟨30,2,4⟩,⟨30,3,9⟩,⟨30,4,16⟩,⟨30,5,25⟩,⟨30,6,36⟩,⟨30,7,49⟩,⟨30,8,64⟩]
private def s30 : List (List Nat) := [[6,6,6,6,5],[10,6,6,5]]
private def c30 : Cert := [([30,6,6,6,6,5],1)]
private theorem moves_30 : moves 30=o30 := by decide
private theorem supports_30 : positiveCover 30 o30 s30=true := by decide
private theorem covered_30 : fullCover 30 s30 c30=true := by decide
private theorem ruled_30 : refused c30=true := by decide
theorem case30 : testLargest 30=true :=
  verified 30 (by decide) o30 s30 c30 moves_30 supports_30 covered_30 ruled_30

private def o31 : List Move := [⟨31,1,1⟩,⟨31,2,4⟩,⟨31,3,9⟩,⟨31,4,16⟩,⟨31,5,25⟩,⟨31,6,36⟩,⟨31,7,49⟩,⟨31,8,64⟩]
private def s31 : List (List Nat) := []
private def c31 : Cert := []
private theorem moves_31 : moves 31=o31 := by decide
private theorem supports_31 : positiveCover 31 o31 s31=true := by decide
private theorem covered_31 : fullCover 31 s31 c31=true := by decide
private theorem ruled_31 : refused c31=true := by decide
theorem case31 : testLargest 31=true :=
  verified 31 (by decide) o31 s31 c31 moves_31 supports_31 covered_31 ruled_31

#print axioms case25
end Ramsey552.Slices59MidD
