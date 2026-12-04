/- SPDX-License-Identifier: Apache-2.0
The right-adjacent middle host can close C at any prefix position, with
arbitrary physical masks still present on the other two owner trees.
-/
import W19MaskWord
import W19LastHostTurns
namespace W19MiddleHostTurns
open W19PredictedHeader W19MaskedOwnerTree W19OwnerTraversal W19TreeScheduleCertificate W19MaskWord W19LastHostTurns
open W19ClockTraps (Clocks Owner advance bit)
open W19ExactBoard (leftNow)

private theorem fin (n ab ac bc : ℕ) (a : ab%2=1) (b : ac%2=1) (c : bc%2=0) :
    Turns ⟨ab,ac,bc⟩ (finalKeys n) := by
  induction n generalizing bc with
  | zero => simp [finalKeys,Turns,counted,advance,bit,HeaderReader.reads,turn,leftNow,a,b,c]; omega
  | succ n ih =>
    refine ⟨?_,?_,ih (bc+1+1) (by omega)⟩
    · simp [turn,leftNow,a,c]
    · simp [turn,leftNow,counted,advance,bit,HeaderReader.reads,b];omega

private theorem mid (n m ab ac : ℕ) (a : ab%2=0) (b : ac%2=1) :
    Turns ⟨ab,ac,1⟩ (midKeys m n) := by
  induction n generalizing ac with
  | zero =>
    refine ⟨?_,?_,fin m (ab+1) (ac+1+1) 2 (by omega) (by omega) rfl⟩
    · simp [turn,leftNow,b]
    · simp [turn,leftNow,counted,advance,bit,HeaderReader.reads,a];omega
  | succ n ih =>
    refine ⟨?_,?_,ih (ac+1+1) (by omega)⟩
    · simp [turn,leftNow,b]
    · simp [turn,leftNow,counted,advance,bit,HeaderReader.reads,a];omega

private theorem early (q m ab : ℕ) (a : ab%2=0) : Turns ⟨ab,0,0⟩ (startKeys m q) := by
  induction q generalizing ab with
  | zero =>
    refine ⟨?_,?_,mid m m (ab+1+1) 1 (by omega) rfl⟩
    · simp [turn,leftNow,a]
    · simp [turn,leftNow,counted,advance,bit,HeaderReader.reads];omega
  | succ n ih =>
    refine ⟨?_,?_,ih (ab+1+1) (by omega)⟩
    · simp [turn,leftNow,a]
    · simp [turn,leftNow,counted,advance,bit,HeaderReader.reads];omega

private theorem masksFin (n : ℕ) :
    masks .a (finalKeys n)=[] ∧ masks .b (finalKeys n)=List.replicate n .second++[.second] ∧
    masks .c (finalKeys n)=List.replicate n .second := by
  induction n with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ n ih => simp [masks,finalKeys,ih.1,ih.2.1,ih.2.2,List.replicate_succ]

private theorem masksMid (n m : ℕ) :
    masks .a (midKeys m n)=List.replicate n .second++[.both] ∧
    masks .b (midKeys m n)=List.replicate m .second++[.second] ∧
    masks .c (midKeys m n)=List.replicate n .first++ .both::List.replicate m .second := by
  induction n with
  | zero =>
    obtain ⟨a,b,c⟩ := masksFin m
    simp [masks,midKeys,a,b,c]
  | succ n ih => simp [masks,midKeys,ih.1,ih.2.1,ih.2.2,List.replicate_succ]

private theorem masksStart (q m : ℕ) :
    masks .a (startKeys m q)=List.replicate q .first++ .both::(List.replicate m .second++[.both]) ∧
    masks .b (startKeys m q)=List.replicate q .first++ .both::(List.replicate m .second++[.second]) ∧
    masks .c (startKeys m q)=List.replicate m .first++ .both::List.replicate m .second := by
  induction q with
  | zero =>
    obtain ⟨a,b,c⟩ := masksMid m m
    simp [masks,startKeys,a,b,c]
  | succ q ih => simp [masks,startKeys,ih.1,ih.2.1,ih.2.2,List.replicate_succ]

theorem ordered (q m : ℕ) (x y z : Tree) (sa sb : List HeaderReader)
    (hx : leavesOf x=List.replicate q .first++ .both::(List.replicate m .second++ .both::sa))
    (hy : leavesOf y=List.replicate q .first++ .both::(List.replicate m .second++ .second::sb))
    (hz : leavesOf z=List.replicate m .first++ .both::List.replicate m .second) :
    Ordered (initialWorld x y z) (startKeys m q) := by
  obtain ⟨a,b,c⟩ := masksStart q m
  apply W19MaskWord.ordered x y z _ sa sb
  · simpa [a,List.append_assoc] using hx
  · simpa [b,List.append_assoc] using hy
  · exact hz.trans c.symm
  · intro o; cases o <;> simp [a,b,c]
  · exact early q m 0 rfl
end W19MiddleHostTurns
