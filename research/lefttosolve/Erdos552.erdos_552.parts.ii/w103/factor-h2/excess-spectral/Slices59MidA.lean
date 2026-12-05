import Fill59
namespace Ramsey552.Slices59MidA
open Rows59 Active59 Fill59
set_option maxRecDepth 32768
set_option maxHeartbeats 2000000

private def o13 : List Move := [⟨13,1,1⟩,⟨13,2,4⟩,⟨13,3,9⟩,⟨13,4,16⟩,⟨13,5,25⟩,⟨13,6,36⟩,⟨13,7,49⟩,⟨13,8,64⟩]
private def s13 : List (List Nat) := [[13,13,13]]
private def c13 : Cert := [([13,13,13,13,4,3],4),([13,13,13,13,7],4)]
private theorem moves_13 : moves 13=o13 := by decide
private theorem supports_13 : positiveCover 13 o13 s13=true := by decide
private theorem covered_13 : fullCover 13 s13 c13=true := by decide
private theorem ruled_13 : refused c13=true := by decide
theorem case13 : testLargest 13=true :=
  verified 13 (by decide) o13 s13 c13 moves_13 supports_13 covered_13 ruled_13

private def o14 : List Move := [⟨7,1,2⟩,⟨14,1,1⟩,⟨14,2,4⟩,⟨14,3,9⟩,⟨14,4,16⟩,⟨14,5,25⟩,⟨14,6,36⟩,⟨14,7,49⟩,⟨14,8,64⟩]
private def s14 : List (List Nat) := [[7,7,7,7,7],[14,7,7,7],[14,14,7]]
private def c14 : Cert := [([14,7,7,7,7,7,4,3,3],6),([14,7,7,7,7,7,5,5],6),([14,7,7,7,7,7,6,4],6),([14,7,7,7,7,7,7,3],7),([14,10,7,7,7,7,7],1),([14,14,7,7,7,4,3,3],5),([14,14,7,7,7,5,5],5),([14,14,7,7,7,6,4],5),([14,14,7,7,7,7,3],6),([14,14,10,7,7,7],2),([14,14,14,7,4,3,3],3),([14,14,14,7,5,5],3),([14,14,14,7,6,4],3),([14,14,14,7,7,3],5),([14,14,14,10,7],3)]
private theorem moves_14 : moves 14=o14 := by decide
private theorem supports_14 : positiveCover 14 o14 s14=true := by decide
private theorem covered_14 : fullCover 14 s14 c14=true := by decide
private theorem ruled_14 : refused c14=true := by decide
theorem case14 : testLargest 14=true :=
  verified 14 (by decide) o14 s14 c14 moves_14 supports_14 covered_14 ruled_14

private def o15 : List Move := [⟨3,1,5⟩,⟨5,1,3⟩,⟨15,1,1⟩,⟨15,2,4⟩,⟨15,3,9⟩,⟨15,4,16⟩,⟨15,5,25⟩,⟨15,6,36⟩,⟨15,7,49⟩,⟨15,8,64⟩]
private def s15 : List (List Nat) := [[15,5,5,5,5],[15,5,5,5,5,5],[15,15,5],[15,15,5,3],[15,15,5,5],[15,15,5,5,3]]
private def c15 : Cert := [([15,15,5,5,5,5,3,3,3],6),([15,15,5,5,5,5,5,4],7),([15,15,6,5,5,5,5,3],2),([15,15,9,5,5,5,5],2),([15,15,15,5,3,3,3],4),([15,15,15,5,5,4],5),([15,15,15,6,5,3],3),([15,15,15,9,5],3)]
private theorem moves_15 : moves 15=o15 := by decide
private theorem supports_15 : positiveCover 15 o15 s15=true := by decide
private theorem covered_15 : fullCover 15 s15 c15=true := by decide
private theorem ruled_15 : refused c15=true := by decide
theorem case15 : testLargest 15=true :=
  verified 15 (by decide) o15 s15 c15 moves_15 supports_15 covered_15 ruled_15

private def o16 : List Move := [⟨4,1,4⟩,⟨8,1,2⟩,⟨16,1,1⟩,⟨16,2,4⟩,⟨16,3,9⟩,⟨16,4,16⟩,⟨16,5,25⟩,⟨16,6,36⟩,⟨16,7,49⟩,⟨16,8,64⟩]
private def s16 : List (List Nat) := [[8,8,8,8,4],[16,8,8,4],[16,16,4],[16,16,8]]
private def c16 : Cert := [([16,8,8,8,8,4,4,3],5),([16,8,8,8,8,7,4],5),([16,16,8,8,4,4,3],2),([16,16,8,8,7,4],2),([16,16,16,4,4,3],3),([16,16,16,7,4],3),([16,16,16,8,3],3)]
private theorem moves_16 : moves 16=o16 := by decide
private theorem supports_16 : positiveCover 16 o16 s16=true := by decide
private theorem covered_16 : fullCover 16 s16 c16=true := by decide
private theorem ruled_16 : refused c16=true := by decide
theorem case16 : testLargest 16=true :=
  verified 16 (by decide) o16 s16 c16 moves_16 supports_16 covered_16 ruled_16

#print axioms case13
end Ramsey552.Slices59MidA
