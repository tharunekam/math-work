import Fill59
namespace Ramsey552.Slices59UpperB
open Rows59 Active59 Fill59
set_option maxRecDepth 32768
set_option maxHeartbeats 2000000

private def o40 : List Move := [⟨4,1,10⟩,⟨5,1,8⟩,⟨8,1,5⟩,⟨10,1,4⟩,⟨20,1,2⟩,⟨40,1,1⟩,⟨40,2,4⟩,⟨40,3,9⟩,⟨40,4,16⟩,⟨40,5,25⟩,⟨40,6,36⟩,⟨40,7,49⟩,⟨40,8,64⟩]
private def s40 : List (List Nat) := [[10,8]]
private def c40 : Cert := []
private theorem moves_40 : moves 40=o40 := by decide
private theorem supports_40 : positiveCover 40 o40 s40=true := by decide
private theorem covered_40 : fullCover 40 s40 c40=true := by decide
private theorem ruled_40 : refused c40=true := by decide
theorem case40 : testLargest 40=true :=
  verified 40 (by decide) o40 s40 c40 moves_40 supports_40 covered_40 ruled_40

private def o41 : List Move := [⟨41,1,1⟩,⟨41,2,4⟩,⟨41,3,9⟩,⟨41,4,16⟩,⟨41,5,25⟩,⟨41,6,36⟩,⟨41,7,49⟩,⟨41,8,64⟩]
private def s41 : List (List Nat) := []
private def c41 : Cert := []
private theorem moves_41 : moves 41=o41 := by decide
private theorem supports_41 : positiveCover 41 o41 s41=true := by decide
private theorem covered_41 : fullCover 41 s41 c41=true := by decide
private theorem ruled_41 : refused c41=true := by decide
theorem case41 : testLargest 41=true :=
  verified 41 (by decide) o41 s41 c41 moves_41 supports_41 covered_41 ruled_41

private def o42 : List Move := [⟨3,1,14⟩,⟨6,1,7⟩,⟨7,1,6⟩,⟨14,1,3⟩,⟨21,1,2⟩,⟨42,1,1⟩,⟨42,2,4⟩,⟨42,3,9⟩,⟨42,4,16⟩,⟨42,5,25⟩,⟨42,6,36⟩,⟨42,7,49⟩,⟨42,8,64⟩]
private def s42 : List (List Nat) := []
private def c42 : Cert := []
private theorem moves_42 : moves 42=o42 := by decide
private theorem supports_42 : positiveCover 42 o42 s42=true := by decide
private theorem covered_42 : fullCover 42 s42 c42=true := by decide
private theorem ruled_42 : refused c42=true := by decide
theorem case42 : testLargest 42=true :=
  verified 42 (by decide) o42 s42 c42 moves_42 supports_42 covered_42 ruled_42

private def o43 : List Move := [⟨43,1,1⟩,⟨43,2,4⟩,⟨43,3,9⟩,⟨43,4,16⟩,⟨43,5,25⟩,⟨43,6,36⟩,⟨43,7,49⟩,⟨43,8,64⟩]
private def s43 : List (List Nat) := []
private def c43 : Cert := []
private theorem moves_43 : moves 43=o43 := by decide
private theorem supports_43 : positiveCover 43 o43 s43=true := by decide
private theorem covered_43 : fullCover 43 s43 c43=true := by decide
private theorem ruled_43 : refused c43=true := by decide
theorem case43 : testLargest 43=true :=
  verified 43 (by decide) o43 s43 c43 moves_43 supports_43 covered_43 ruled_43

private def o44 : List Move := [⟨4,1,11⟩,⟨11,1,4⟩,⟨22,1,2⟩,⟨44,1,1⟩,⟨44,2,4⟩,⟨44,3,9⟩,⟨44,4,16⟩,⟨44,5,25⟩,⟨44,6,36⟩,⟨44,7,49⟩,⟨44,8,64⟩]
private def s44 : List (List Nat) := []
private def c44 : Cert := []
private theorem moves_44 : moves 44=o44 := by decide
private theorem supports_44 : positiveCover 44 o44 s44=true := by decide
private theorem covered_44 : fullCover 44 s44 c44=true := by decide
private theorem ruled_44 : refused c44=true := by decide
theorem case44 : testLargest 44=true :=
  verified 44 (by decide) o44 s44 c44 moves_44 supports_44 covered_44 ruled_44

private def o45 : List Move := [⟨3,1,15⟩,⟨5,1,9⟩,⟨9,1,5⟩,⟨15,1,3⟩,⟨45,1,1⟩,⟨45,2,4⟩,⟨45,3,9⟩,⟨45,4,16⟩,⟨45,5,25⟩,⟨45,6,36⟩,⟨45,7,49⟩,⟨45,8,64⟩]
private def s45 : List (List Nat) := []
private def c45 : Cert := []
private theorem moves_45 : moves 45=o45 := by decide
private theorem supports_45 : positiveCover 45 o45 s45=true := by decide
private theorem covered_45 : fullCover 45 s45 c45=true := by decide
private theorem ruled_45 : refused c45=true := by decide
theorem case45 : testLargest 45=true :=
  verified 45 (by decide) o45 s45 c45 moves_45 supports_45 covered_45 ruled_45

private def o46 : List Move := [⟨23,1,2⟩,⟨46,1,1⟩,⟨46,2,4⟩,⟨46,3,9⟩,⟨46,4,16⟩,⟨46,5,25⟩,⟨46,6,36⟩,⟨46,7,49⟩,⟨46,8,64⟩]
private def s46 : List (List Nat) := []
private def c46 : Cert := []
private theorem moves_46 : moves 46=o46 := by decide
private theorem supports_46 : positiveCover 46 o46 s46=true := by decide
private theorem covered_46 : fullCover 46 s46 c46=true := by decide
private theorem ruled_46 : refused c46=true := by decide
theorem case46 : testLargest 46=true :=
  verified 46 (by decide) o46 s46 c46 moves_46 supports_46 covered_46 ruled_46

#print axioms case40
end Ramsey552.Slices59UpperB
