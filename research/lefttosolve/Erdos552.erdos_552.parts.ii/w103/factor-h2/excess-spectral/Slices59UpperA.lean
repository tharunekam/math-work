import Fill59
namespace Ramsey552.Slices59UpperA
open Rows59 Active59 Fill59
set_option maxRecDepth 32768
set_option maxHeartbeats 2000000

private def o32 : List Move := [⟨4,1,8⟩,⟨8,1,4⟩,⟨16,1,2⟩,⟨32,1,1⟩,⟨32,2,4⟩,⟨32,3,9⟩,⟨32,4,16⟩,⟨32,5,25⟩,⟨32,6,36⟩,⟨32,7,49⟩,⟨32,8,64⟩]
private def s32 : List (List Nat) := [[8,8,8]]
private def c32 : Cert := [([32,8,8,8,3],1)]
private theorem moves_32 : moves 32=o32 := by decide
private theorem supports_32 : positiveCover 32 o32 s32=true := by decide
private theorem covered_32 : fullCover 32 s32 c32=true := by decide
private theorem ruled_32 : refused c32=true := by decide
theorem case32 : testLargest 32=true :=
  verified 32 (by decide) o32 s32 c32 moves_32 supports_32 covered_32 ruled_32

private def o33 : List Move := [⟨3,1,11⟩,⟨11,1,3⟩,⟨33,1,1⟩,⟨33,2,4⟩,⟨33,3,9⟩,⟨33,4,16⟩,⟨33,5,25⟩,⟨33,6,36⟩,⟨33,7,49⟩,⟨33,8,64⟩]
private def s33 : List (List Nat) := []
private def c33 : Cert := []
private theorem moves_33 : moves 33=o33 := by decide
private theorem supports_33 : positiveCover 33 o33 s33=true := by decide
private theorem covered_33 : fullCover 33 s33 c33=true := by decide
private theorem ruled_33 : refused c33=true := by decide
theorem case33 : testLargest 33=true :=
  verified 33 (by decide) o33 s33 c33 moves_33 supports_33 covered_33 ruled_33

private def o34 : List Move := [⟨17,1,2⟩,⟨34,1,1⟩,⟨34,2,4⟩,⟨34,3,9⟩,⟨34,4,16⟩,⟨34,5,25⟩,⟨34,6,36⟩,⟨34,7,49⟩,⟨34,8,64⟩]
private def s34 : List (List Nat) := []
private def c34 : Cert := []
private theorem moves_34 : moves 34=o34 := by decide
private theorem supports_34 : positiveCover 34 o34 s34=true := by decide
private theorem covered_34 : fullCover 34 s34 c34=true := by decide
private theorem ruled_34 : refused c34=true := by decide
theorem case34 : testLargest 34=true :=
  verified 34 (by decide) o34 s34 c34 moves_34 supports_34 covered_34 ruled_34

private def o35 : List Move := [⟨5,1,7⟩,⟨7,1,5⟩,⟨35,1,1⟩,⟨35,2,4⟩,⟨35,3,9⟩,⟨35,4,16⟩,⟨35,5,25⟩,⟨35,6,36⟩,⟨35,7,49⟩,⟨35,8,64⟩]
private def s35 : List (List Nat) := []
private def c35 : Cert := []
private theorem moves_35 : moves 35=o35 := by decide
private theorem supports_35 : positiveCover 35 o35 s35=true := by decide
private theorem covered_35 : fullCover 35 s35 c35=true := by decide
private theorem ruled_35 : refused c35=true := by decide
theorem case35 : testLargest 35=true :=
  verified 35 (by decide) o35 s35 c35 moves_35 supports_35 covered_35 ruled_35

private def o36 : List Move := [⟨3,1,12⟩,⟨4,1,9⟩,⟨6,1,6⟩,⟨9,1,4⟩,⟨12,1,3⟩,⟨18,1,2⟩,⟨36,1,1⟩,⟨36,2,4⟩,⟨36,3,9⟩,⟨36,4,16⟩,⟨36,5,25⟩,⟨36,6,36⟩,⟨36,7,49⟩,⟨36,8,64⟩]
private def s36 : List (List Nat) := [[9,6,6]]
private def c36 : Cert := []
private theorem moves_36 : moves 36=o36 := by decide
private theorem supports_36 : positiveCover 36 o36 s36=true := by decide
private theorem covered_36 : fullCover 36 s36 c36=true := by decide
private theorem ruled_36 : refused c36=true := by decide
theorem case36 : testLargest 36=true :=
  verified 36 (by decide) o36 s36 c36 moves_36 supports_36 covered_36 ruled_36

private def o37 : List Move := [⟨37,1,1⟩,⟨37,2,4⟩,⟨37,3,9⟩,⟨37,4,16⟩,⟨37,5,25⟩,⟨37,6,36⟩,⟨37,7,49⟩,⟨37,8,64⟩]
private def s37 : List (List Nat) := []
private def c37 : Cert := []
private theorem moves_37 : moves 37=o37 := by decide
private theorem supports_37 : positiveCover 37 o37 s37=true := by decide
private theorem covered_37 : fullCover 37 s37 c37=true := by decide
private theorem ruled_37 : refused c37=true := by decide
theorem case37 : testLargest 37=true :=
  verified 37 (by decide) o37 s37 c37 moves_37 supports_37 covered_37 ruled_37

private def o38 : List Move := [⟨19,1,2⟩,⟨38,1,1⟩,⟨38,2,4⟩,⟨38,3,9⟩,⟨38,4,16⟩,⟨38,5,25⟩,⟨38,6,36⟩,⟨38,7,49⟩,⟨38,8,64⟩]
private def s38 : List (List Nat) := []
private def c38 : Cert := []
private theorem moves_38 : moves 38=o38 := by decide
private theorem supports_38 : positiveCover 38 o38 s38=true := by decide
private theorem covered_38 : fullCover 38 s38 c38=true := by decide
private theorem ruled_38 : refused c38=true := by decide
theorem case38 : testLargest 38=true :=
  verified 38 (by decide) o38 s38 c38 moves_38 supports_38 covered_38 ruled_38

private def o39 : List Move := [⟨3,1,13⟩,⟨13,1,3⟩,⟨39,1,1⟩,⟨39,2,4⟩,⟨39,3,9⟩,⟨39,4,16⟩,⟨39,5,25⟩,⟨39,6,36⟩,⟨39,7,49⟩,⟨39,8,64⟩]
private def s39 : List (List Nat) := []
private def c39 : Cert := []
private theorem moves_39 : moves 39=o39 := by decide
private theorem supports_39 : positiveCover 39 o39 s39=true := by decide
private theorem covered_39 : fullCover 39 s39 c39=true := by decide
private theorem ruled_39 : refused c39=true := by decide
theorem case39 : testLargest 39=true :=
  verified 39 (by decide) o39 s39 c39 moves_39 supports_39 covered_39 ruled_39

#print axioms case32
end Ramsey552.Slices59UpperA
