import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0062688 (j : Fin 96) (h : (62688+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(62688+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 62688 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1504537)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62690 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62691 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62692 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 125387)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62694 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 376171)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62696 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62697 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62698 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 125399)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62700 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 752413)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62702 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62703 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62704 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 376231)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62706 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 250829)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62708 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62709 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62710 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 125423)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62712 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 250853)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62714 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62715 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62716 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1505209)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62718 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1128943)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62720 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62721 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62722 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1505353)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62724 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 376351)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62726 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62727 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62728 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 2007329)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62730 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1129159)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62732 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62733 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62734 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 125471)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62736 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 250949)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62738 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62739 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62740 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 4517353)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62742 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1003889)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62744 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62745 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62746 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 376483)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62748 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 4015937)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62750 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62751 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62752 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 125507)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62754 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 376531)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62756 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62757 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62758 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1129663)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62760 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 753133)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62762 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62763 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62764 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 502121)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62766 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 376603)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62768 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62769 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62770 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 376627)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62772 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 376639)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62774 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62775 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62776 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 502217)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62778 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 251117)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62780 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62781 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62782 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 376699)⟩
end Erdos203Work.SmallBound
