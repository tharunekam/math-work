/- SPDX-License-Identifier: Apache-2.0
Prepend q AB-only pairs to the complete BC-first itinerary. C closes at odd
clocks with arbitrary suffixes still physically present on A and B.
-/
import W19PrefixMaskTurns
import W19FirstHostTriangle
namespace W19LeftHostTurns
open W19PredictedHeader W19MaskedOwnerTree W19OwnerTraversal W19TreeScheduleCertificate W19MaskWord
  W19PrefixMaskTurns W19FirstHostTurns W19AlignedPhysicalTrees

private theorem masksAc (n : ℕ) : masks .a (acKeys n)=List.replicate n .second++[.both] ∧
    masks .b (acKeys n)=[] ∧ masks .c (acKeys n)=List.replicate n .first := by
  induction n with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ n ih => simp [masks,acKeys,ih.1,ih.2.1,ih.2.2,List.replicate_succ]

private theorem masksBc (n m : ℕ) : masks .a (bcKeys m n)=List.replicate m .second++[.both] ∧
    masks .b (bcKeys m n)=List.replicate n .second++[.second,.both] ∧
    masks .c (bcKeys m n)=List.replicate n .second++ .both::List.replicate m .first := by
  induction n with
  | zero =>
    obtain ⟨a,b,c⟩ := masksAc m
    simp [masks,bcKeys,a,b,c]
  | succ n ih => simp [masks,bcKeys,ih.1,ih.2.1,ih.2.2,List.replicate_succ]

private theorem legal (n : ℕ) : Turns ⟨0,0,0⟩ (itinerary n) := by
  let U := List.replicate n Height.one
  have bound : ∀ t∈U,val t≤val .one := by intro t ht; have eq := List.eq_of_mem_replicate ht;subst t;exact le_rfl
  obtain ⟨x,y,z,_,_,_,_,_,_,o⟩ := W19FirstHostTriangle.realize .one U U rfl bound
  simpa [U,initialWorld] using ofOrdered o

theorem ordered (q n : ℕ) (x y z : Tree) (sa sb : List HeaderReader)
    (ha : leavesOf x=List.replicate q .first++ .both::(List.replicate n .second++ .both::sa))
    (hb : leavesOf y=List.replicate q .first++(List.replicate n .second++ .second::.both::sb))
    (hc : leavesOf z=List.replicate n .second++ .both::List.replicate n .first) :
    Ordered (initialWorld x y z) (pad (itinerary n) q) := by
  obtain ⟨pa,pb,pc⟩ := masksPad q (itinerary n)
  obtain ⟨ba,bb,bc⟩ := masksBc n n
  have ma : masks .a (itinerary n)=.both::(List.replicate n .second++[.both]) := by simp [itinerary,masks,ba]
  have mb : masks .b (itinerary n)=List.replicate n .second++[.second,.both] := by simp [itinerary,masks,bb]
  have mc : masks .c (itinerary n)=List.replicate n .second++ .both::List.replicate n .first := by simp [itinerary,masks,bc]
  apply W19MaskWord.ordered x y z _ sa sb
  · simpa [pa,ma,List.append_assoc] using ha
  · simpa [pb,mb,List.append_assoc] using hb
  · simpa [pc,mc] using hc
  · intro v; cases v <;> simp [pa,pb,pc,ma,mb,mc]
  · exact padded q _ (legal n)
end W19LeftHostTurns
