import Fill59
namespace Ramsey552.Slices59MidB
open Rows59 Active59 Fill59
set_option maxRecDepth 32768
set_option maxHeartbeats 2000000

private def o17 : List Move := [⟨17,1,1⟩,⟨17,2,4⟩,⟨17,3,9⟩,⟨17,4,16⟩,⟨17,5,25⟩,⟨17,6,36⟩,⟨17,7,49⟩,⟨17,8,64⟩]
private def s17 : List (List Nat) := [[17,17]]
private def c17 : Cert := [([17,17,17,4,4],3),([17,17,17,5,3],3),([17,17,17,8],3)]
private theorem moves_17 : moves 17=o17 := by decide
private theorem supports_17 : positiveCover 17 o17 s17=true := by decide
private theorem covered_17 : fullCover 17 s17 c17=true := by decide
private theorem ruled_17 : refused c17=true := by decide
theorem case17 : testLargest 17=true :=
  verified 17 (by decide) o17 s17 c17 moves_17 supports_17 covered_17 ruled_17

private def o18 : List Move := [⟨3,1,6⟩,⟨6,1,3⟩,⟨9,1,2⟩,⟨18,1,1⟩,⟨18,2,4⟩,⟨18,3,9⟩,⟨18,4,16⟩,⟨18,5,25⟩,⟨18,6,36⟩,⟨18,7,49⟩,⟨18,8,64⟩]
private def s18 : List (List Nat) := [[9,6,6,6,6],[9,9,6,6,6,3],[9,9,9,9,3],[18,6,6,6,3],[18,9,6],[18,9,9,3],[18,18,3]]
private def c18 : Cert := [([18,9,6,6,6,6,4,4],1),([18,9,6,6,6,6,5,3],1),([18,9,8,6,6,6,6],1),([18,18,9,6,4,4],2),([18,18,9,6,5,3],2),([18,18,9,8,6],2)]
private theorem moves_18 : moves 18=o18 := by decide
private theorem supports_18 : positiveCover 18 o18 s18=true := by decide
private theorem covered_18 : fullCover 18 s18 c18=true := by decide
private theorem ruled_18 : refused c18=true := by decide
theorem case18 : testLargest 18=true :=
  verified 18 (by decide) o18 s18 c18 moves_18 supports_18 covered_18 ruled_18

private def o19 : List Move := [⟨19,1,1⟩,⟨19,2,4⟩,⟨19,3,9⟩,⟨19,4,16⟩,⟨19,5,25⟩,⟨19,6,36⟩,⟨19,7,49⟩,⟨19,8,64⟩]
private def s19 : List (List Nat) := [[19,19]]
private def c19 : Cert := []
private theorem moves_19 : moves 19=o19 := by decide
private theorem supports_19 : positiveCover 19 o19 s19=true := by decide
private theorem covered_19 : fullCover 19 s19 c19=true := by decide
private theorem ruled_19 : refused c19=true := by decide
theorem case19 : testLargest 19=true :=
  verified 19 (by decide) o19 s19 c19 moves_19 supports_19 covered_19 ruled_19

private def o20 : List Move := [⟨4,1,5⟩,⟨5,1,4⟩,⟨10,1,2⟩,⟨20,1,1⟩,⟨20,2,4⟩,⟨20,3,9⟩,⟨20,4,16⟩,⟨20,5,25⟩,⟨20,6,36⟩,⟨20,7,49⟩,⟨20,8,64⟩]
private def s20 : List (List Nat) := [[10,10,5,5,5],[10,10,5,5,5,4],[10,10,10,4,4],[20,5,5,5],[20,5,5,5,4],[20,10,4],[20,10,4,4]]
private def c20 : Cert := [([20,10,10,5,5,5,4],1),([20,20,5,5,5,4],5),([20,20,10,5,4],4)]
private theorem moves_20 : moves 20=o20 := by decide
private theorem supports_20 : positiveCover 20 o20 s20=true := by decide
private theorem covered_20 : fullCover 20 s20 c20=true := by decide
private theorem ruled_20 : refused c20=true := by decide
theorem case20 : testLargest 20=true :=
  verified 20 (by decide) o20 s20 c20 moves_20 supports_20 covered_20 ruled_20

#print axioms case17
end Ramsey552.Slices59MidB
