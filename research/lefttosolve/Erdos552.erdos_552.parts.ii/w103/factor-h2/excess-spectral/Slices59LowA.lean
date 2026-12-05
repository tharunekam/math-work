import Fill59
namespace Ramsey552.Slices59LowA
open Rows59 Active59 Fill59
set_option maxRecDepth 32768
set_option maxHeartbeats 2000000

private def o4 : List Move := [⟨4,1,1⟩,⟨4,2,4⟩,⟨4,3,9⟩,⟨4,4,16⟩]
private def s4 : List (List Nat) := []
private def c4 : Cert := []
private theorem moves_4 : moves 4=o4 := by decide
private theorem supports_4 : positiveCover 4 o4 s4=true := by decide
private theorem covered_4 : fullCover 4 s4 c4=true := by decide
private theorem ruled_4 : refused c4=true := by decide
theorem case4 : testLargest 4=true :=
  verified 4 (by decide) o4 s4 c4 moves_4 supports_4 covered_4 ruled_4

private def o5 : List Move := [⟨5,1,1⟩,⟨5,2,4⟩,⟨5,3,9⟩,⟨5,4,16⟩,⟨5,5,25⟩]
private def s5 : List (List Nat) := [[5,5,5,5,5,5],[5,5,5,5,5,5,5]]
private def c5 : Cert := [([5,5,5,5,5,5,5,3,3,3,3,3,3,3,3],7),([5,5,5,5,5,5,5,4,4,4,3,3,3,3],7),([5,5,5,5,5,5,5,4,4,4,4,4,4],7),([5,5,5,5,5,5,5,5,4,3,3,3,3,3],8),([5,5,5,5,5,5,5,5,4,4,4,4,3],8),([5,5,5,5,5,5,5,5,5,4,4,3,3],9),([5,5,5,5,5,5,5,5,5,5,3,3,3],10),([5,5,5,5,5,5,5,5,5,5,5,4],11)]
private theorem moves_5 : moves 5=o5 := by decide
private theorem supports_5 : positiveCover 5 o5 s5=true := by decide
private theorem covered_5 : fullCover 5 s5 c5=true := by decide
private theorem ruled_5 : refused c5=true := by decide
theorem case5 : testLargest 5=true :=
  verified 5 (by decide) o5 s5 c5 moves_5 supports_5 covered_5 ruled_5

private def o6 : List Move := [⟨3,1,2⟩,⟨6,1,1⟩,⟨6,2,4⟩,⟨6,3,9⟩,⟨6,4,16⟩,⟨6,5,25⟩,⟨6,6,36⟩]
private def s6 : List (List Nat) := [[6,6,6,6,3,3,3],[6,6,6,6,6,3],[6,6,6,6,6,3,3,3],[6,6,6,6,6,6,3]]
private def c6 : Cert := [([6,6,6,6,6,4,4,3,3,3,3,3,3,3],5),([6,6,6,6,6,4,4,4,4,4,3,3,3],5),([6,6,6,6,6,5,3,3,3,3,3,3,3,3],5),([6,6,6,6,6,5,4,4,4,3,3,3,3],5),([6,6,6,6,6,5,5,4,3,3,3,3,3],5),([6,6,6,6,6,5,5,5,5,3,3,3],5),([6,6,6,6,6,6,4,4,3,3,3,3,3],6),([6,6,6,6,6,6,4,4,4,4,4,3],6),([6,6,6,6,6,6,5,3,3,3,3,3,3],6),([6,6,6,6,6,6,5,4,4,4,3,3],6),([6,6,6,6,6,6,5,5,4,3,3,3],6),([6,6,6,6,6,6,5,5,5,5,3],6),([6,6,6,6,6,6,6,4,4,3,3,3],7),([6,6,6,6,6,6,6,5,3,3,3,3],7),([6,6,6,6,6,6,6,5,5,4,3],7),([6,6,6,6,6,6,6,6,4,4,3],8),([6,6,6,6,6,6,6,6,5,3,3],8)]
private theorem moves_6 : moves 6=o6 := by decide
private theorem supports_6 : positiveCover 6 o6 s6=true := by decide
private theorem covered_6 : fullCover 6 s6 c6=true := by decide
private theorem ruled_6 : refused c6=true := by decide
theorem case6 : testLargest 6=true :=
  verified 6 (by decide) o6 s6 c6 moves_6 supports_6 covered_6 ruled_6

private def o7 : List Move := [⟨7,1,1⟩,⟨7,2,4⟩,⟨7,3,9⟩,⟨7,4,16⟩,⟨7,5,25⟩,⟨7,6,36⟩,⟨7,7,49⟩]
private def s7 : List (List Nat) := [[7,7,7,7,7],[7,7,7,7,7,7]]
private def c7 : Cert := [([7,7,7,7,7,7,4,4,3,3,3],6),([7,7,7,7,7,7,5,3,3,3,3],6),([7,7,7,7,7,7,5,4,4,4],6),([7,7,7,7,7,7,5,5,4,3],6),([7,7,7,7,7,7,6,4,4,3],6),([7,7,7,7,7,7,6,5,3,3],6),([7,7,7,7,7,7,6,6,5],6),([7,7,7,7,7,7,7,4,3,3],7),([7,7,7,7,7,7,7,5,5],7),([7,7,7,7,7,7,7,6,4],7),([7,7,7,7,7,7,7,7,3],8)]
private theorem moves_7 : moves 7=o7 := by decide
private theorem supports_7 : positiveCover 7 o7 s7=true := by decide
private theorem covered_7 : fullCover 7 s7 c7=true := by decide
private theorem ruled_7 : refused c7=true := by decide
theorem case7 : testLargest 7=true :=
  verified 7 (by decide) o7 s7 c7 moves_7 supports_7 covered_7 ruled_7

private def o8 : List Move := [⟨4,1,2⟩,⟨8,1,1⟩,⟨8,2,4⟩,⟨8,3,9⟩,⟨8,4,16⟩,⟨8,5,25⟩,⟨8,6,36⟩,⟨8,7,49⟩,⟨8,8,64⟩]
private def s8 : List (List Nat) := [[8,8,4,4,4,4,4],[8,8,8,4,4,4],[8,8,8,4,4,4,4,4],[8,8,8,8,4],[8,8,8,8,4,4,4],[8,8,8,8,8,4]]
private def c8 : Cert := [([8,8,8,4,4,4,4,4,3,3,3,3,3],3),([8,8,8,4,4,4,4,4,4,4,4,3],3),([8,8,8,5,4,4,4,4,4,4,3,3],3),([8,8,8,5,5,5,4,4,4,4,4],3),([8,8,8,6,4,4,4,4,4,3,3,3],3),([8,8,8,6,5,4,4,4,4,4,4],3),([8,8,8,6,6,4,4,4,4,4,3],3),([8,8,8,7,4,4,4,4,4,4,4],3),([8,8,8,7,5,4,4,4,4,4,3],3),([8,8,8,8,4,4,4,3,3,3,3,3],4),([8,8,8,8,4,4,4,4,4,4,3],4),([8,8,8,8,5,4,4,4,4,3,3],4),([8,8,8,8,5,5,5,4,4,4],4),([8,8,8,8,6,4,4,4,3,3,3],4),([8,8,8,8,6,5,4,4,4,4],4),([8,8,8,8,6,6,4,4,4,3],4),([8,8,8,8,7,4,4,4,4,4],4),([8,8,8,8,7,5,4,4,4,3],4),([8,8,8,8,8,4,3,3,3,3,3],5),([8,8,8,8,8,4,4,4,4,3],5),([8,8,8,8,8,5,4,4,3,3],5),([8,8,8,8,8,5,5,5,4],5),([8,8,8,8,8,6,4,3,3,3],5),([8,8,8,8,8,6,5,4,4],5),([8,8,8,8,8,6,6,4,3],5),([8,8,8,8,8,7,4,4,4],5),([8,8,8,8,8,7,5,4,3],5),([8,8,8,8,8,8,4,4,3],6),([8,8,8,8,8,8,7,4],6)]
private theorem moves_8 : moves 8=o8 := by decide
private theorem supports_8 : positiveCover 8 o8 s8=true := by decide
private theorem covered_8 : fullCover 8 s8 c8=true := by decide
private theorem ruled_8 : refused c8=true := by decide
theorem case8 : testLargest 8=true :=
  verified 8 (by decide) o8 s8 c8 moves_8 supports_8 covered_8 ruled_8

#print axioms case4
end Ramsey552.Slices59LowA
