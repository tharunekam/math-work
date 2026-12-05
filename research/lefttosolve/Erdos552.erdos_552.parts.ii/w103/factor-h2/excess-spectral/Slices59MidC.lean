import Fill59
namespace Ramsey552.Slices59MidC
open Rows59 Active59 Fill59
set_option maxRecDepth 32768
set_option maxHeartbeats 2000000

private def o21 : List Move := [⟨3,1,7⟩,⟨7,1,3⟩,⟨21,1,1⟩,⟨21,2,4⟩,⟨21,3,9⟩,⟨21,4,16⟩,⟨21,5,25⟩,⟨21,6,36⟩,⟨21,7,49⟩,⟨21,8,64⟩]
private def s21 : List (List Nat) := [[7,7,7,7,7,3],[21,7,7],[21,7,7,3]]
private def c21 : Cert := [([21,7,7,7,7,7,3],6),([21,21,7,7,3],2)]
private theorem moves_21 : moves 21=o21 := by decide
private theorem supports_21 : positiveCover 21 o21 s21=true := by decide
private theorem covered_21 : fullCover 21 s21 c21=true := by decide
private theorem ruled_21 : refused c21=true := by decide
theorem case21 : testLargest 21=true :=
  verified 21 (by decide) o21 s21 c21 moves_21 supports_21 covered_21 ruled_21

private def o22 : List Move := [⟨11,1,2⟩,⟨22,1,1⟩,⟨22,2,4⟩,⟨22,3,9⟩,⟨22,4,16⟩,⟨22,5,25⟩,⟨22,6,36⟩,⟨22,7,49⟩,⟨22,8,64⟩]
private def s22 : List (List Nat) := [[22,11]]
private def c22 : Cert := [([22,22,11,4],2)]
private theorem moves_22 : moves 22=o22 := by decide
private theorem supports_22 : positiveCover 22 o22 s22=true := by decide
private theorem covered_22 : fullCover 22 s22 c22=true := by decide
private theorem ruled_22 : refused c22=true := by decide
theorem case22 : testLargest 22=true :=
  verified 22 (by decide) o22 s22 c22 moves_22 supports_22 covered_22 ruled_22

private def o23 : List Move := [⟨23,1,1⟩,⟨23,2,4⟩,⟨23,3,9⟩,⟨23,4,16⟩,⟨23,5,25⟩,⟨23,6,36⟩,⟨23,7,49⟩,⟨23,8,64⟩]
private def s23 : List (List Nat) := []
private def c23 : Cert := []
private theorem moves_23 : moves 23=o23 := by decide
private theorem supports_23 : positiveCover 23 o23 s23=true := by decide
private theorem covered_23 : fullCover 23 s23 c23=true := by decide
private theorem ruled_23 : refused c23=true := by decide
theorem case23 : testLargest 23=true :=
  verified 23 (by decide) o23 s23 c23 moves_23 supports_23 covered_23 ruled_23

private def o24 : List Move := [⟨3,1,8⟩,⟨4,1,6⟩,⟨6,1,4⟩,⟨8,1,3⟩,⟨12,1,2⟩,⟨24,1,1⟩,⟨24,2,4⟩,⟨24,3,9⟩,⟨24,4,16⟩,⟨24,5,25⟩,⟨24,6,36⟩,⟨24,7,49⟩,⟨24,8,64⟩]
private def s24 : List (List Nat) := [[6,6,6,6,6],[8,8,6,6,4],[8,8,8,6],[8,8,8,8,3],[12,6,6,6,4],[12,8,6,6],[24,6],[24,8,3]]
private def c24 : Cert := [([24,6,6,6,6,6,5],1),([24,8,8,6,6,4,3],5),([24,8,8,8,6,5],1),([24,8,8,8,8,3],1),([24,12,8,6,6,3],1),([24,24,6,5],2),([24,24,8,3],2)]
private theorem moves_24 : moves 24=o24 := by decide
private theorem supports_24 : positiveCover 24 o24 s24=true := by decide
private theorem covered_24 : fullCover 24 s24 c24=true := by decide
private theorem ruled_24 : refused c24=true := by decide
theorem case24 : testLargest 24=true :=
  verified 24 (by decide) o24 s24 c24 moves_24 supports_24 covered_24 ruled_24

#print axioms case21
end Ramsey552.Slices59MidC
