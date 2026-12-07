import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0074688 (j : Fin 96) (h : (74688+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(74688+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 74688 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 298757)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74690 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74691 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74692 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 448159)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74694 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 896341)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74696 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74697 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74698 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 149399)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74700 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 448207)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74702 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74703 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74704 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 149411)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74706 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1344727)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74708 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74709 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74710 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 149423)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74712 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 298853)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74714 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74715 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74716 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 448303)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74718 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1344943)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74720 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74721 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74722 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 896677)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74724 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 448351)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74726 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74727 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74728 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 149459)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74730 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 448387)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74732 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74733 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74734 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1345231)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74736 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 4035799)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74738 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74739 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74740 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 597929)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74742 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1793833)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74744 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74745 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74746 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1793929)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74748 6) h)
  · exact ⟨5,2,(by norm_num1 : Nat.Prime 21527713)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74750 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74751 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74752 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 448519)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74754 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 448531)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74756 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74757 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74758 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 149519)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74760 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 897133)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74762 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74763 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74764 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 149531)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74766 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 4037419)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74768 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74769 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74770 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 149543)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74772 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 7178209)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74774 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74775 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74776 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1345987)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74778 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 897349)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74780 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74781 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74782 6) h)
  · exact ⟨2,6,(by norm_num1 : Nat.Prime 218067229)⟩
end Erdos203Work.SmallBound
