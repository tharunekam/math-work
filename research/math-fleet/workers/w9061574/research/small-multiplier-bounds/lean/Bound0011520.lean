import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0011520 (j : Fin 96) (h : (11520+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(11520+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 11520 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 69127)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11522 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11523 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11524 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 69151)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11526 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 69163)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11528 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11529 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11530 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 23063)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11532 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 46133)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11534 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11535 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11536 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 92297)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11538 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 138469)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11540 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11541 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11542 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 23087)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11544 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 46181)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11546 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11547 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11548 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 23099)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11550 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 1247509)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11552 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11553 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11554 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 138661)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11556 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 46229)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11558 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11559 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11560 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 92489)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11562 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 69379)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11564 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11565 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11566 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 69403)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11568 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 138829)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11570 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11571 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11572 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 69439)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11574 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 46301)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11576 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11577 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11578 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 23159)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11580 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 208459)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11582 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11583 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11584 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 92681)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11586 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 46349)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11588 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11589 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11590 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 1112737)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11592 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 278233)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11594 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11595 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11596 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 278329)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11598 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 556753)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11600 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11601 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11602 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 1670833)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11604 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 185681)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11606 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11607 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11608 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 139309)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11610 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 139333)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11612 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11613 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11614 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 69691)⟩
end Erdos203Work.SmallBound
