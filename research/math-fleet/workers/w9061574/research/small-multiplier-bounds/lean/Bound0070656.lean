import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0070656 (j : Fin 96) (h : (70656+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(70656+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 70656 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1271827)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70658 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70659 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70660 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 565289)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70662 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1695913)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70664 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70665 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70666 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 424003)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70668 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 282677)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70670 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70671 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70672 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1696153)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70674 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 848101)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70676 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70677 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70678 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 141359)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70680 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 848173)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70682 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70683 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70684 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 141371)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70686 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1272367)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70688 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70689 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70690 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 424147)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70692 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 282773)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70694 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70695 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70696 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1272547)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70698 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 282797)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70700 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70701 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70702 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 3817963)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70704 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 424231)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70706 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70707 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70708 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 10182097)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70710 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 424267)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70712 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70713 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70714 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 10182961)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70716 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 282869)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70718 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70719 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70720 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 141443)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70722 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 424339)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70724 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70725 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70726 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1273087)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70728 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 282917)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70730 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70731 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70732 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 848797)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70734 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1273231)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70736 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70737 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70738 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1697737)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70740 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 848893)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70742 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70743 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70744 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 424471)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70746 6) h)
  · exact ⟨3,3,(by norm_num1 : Nat.Prime 15281353)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70748 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70749 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70750 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2547037)⟩
end Erdos203Work.SmallBound
