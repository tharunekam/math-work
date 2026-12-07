import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0012576 (j : Fin 96) (h : (12576+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(12576+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 12576 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 201233)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12578 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12579 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12580 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 25163)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12582 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 50333)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12584 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12585 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12586 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 453133)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12588 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 679807)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12590 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12591 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12592 6) h)
  · exact ⟨3,3,(by norm_num1 : Nat.Prime 2720089)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12594 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 75571)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12596 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12597 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12598 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 151189)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12600 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 151213)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12602 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12603 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12604 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 907561)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12606 6) h)
  · exact ⟨3,3,(by norm_num1 : Nat.Prime 2723113)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12608 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12609 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12610 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 403553)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12612 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 75679)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12614 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12615 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12616 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 75703)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12618 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 151429)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12620 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12621 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12622 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 25247)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12624 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 202001)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12626 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12627 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12628 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 151549)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12630 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 75787)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12632 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12633 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12634 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 101081)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12636 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 50549)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12638 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12639 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12640 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 151693)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12642 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 151717)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12644 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12645 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12646 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 75883)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12648 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 607153)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12650 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12651 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12652 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 25307)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12654 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 75931)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12656 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12657 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12658 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 101273)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12660 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 75967)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12662 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12663 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12664 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 75991)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12666 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 76003)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12668 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12669 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12670 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 25343)⟩
end Erdos203Work.SmallBound
