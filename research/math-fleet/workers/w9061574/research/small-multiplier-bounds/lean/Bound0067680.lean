import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0067680 (j : Fin 96) (h : (67680+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(67680+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 67680 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 812173)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67682 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67683 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67684 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 812221)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67686 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 270749)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67688 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67689 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67690 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 541529)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67692 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2436949)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67694 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67695 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67696 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 406183)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67698 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 270797)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67700 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67701 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67702 6) h)
  · exact ⟨6,1,(by norm_num1 : Nat.Prime 12998977)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67704 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 270821)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67706 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67707 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67708 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1625017)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67710 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 406267)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67712 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67713 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67714 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 135431)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67716 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1083473)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67718 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67719 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67720 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 406327)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67722 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 406339)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67724 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67725 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67726 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 541817)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67728 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1219123)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67730 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67731 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67732 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 135467)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67734 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2438461)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67736 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67737 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67738 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 135479)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67740 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 406447)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67742 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67743 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67744 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1219411)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67746 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2438893)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67748 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67749 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67750 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 406507)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67752 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 271013)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67754 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67755 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67756 6) h)
  · exact ⟨7,0,(by norm_num1 : Nat.Prime 8672897)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67758 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1219663)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67760 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67761 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67762 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 406579)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67764 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 406591)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67766 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67767 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67768 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 542153)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67770 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1219879)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67772 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67773 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67774 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 813301)⟩
end Erdos203Work.SmallBound
