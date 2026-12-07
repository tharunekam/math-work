import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0080736 (j : Fin 96) (h : (80736+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(80736+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 80736 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1291793)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80738 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80739 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80740 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 484447)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80742 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 484459)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80744 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80745 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80746 6) h)
  · exact ⟨6,2,(by norm_num1 : Nat.Prime 46510273)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80748 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 322997)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80750 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80751 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80752 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 161507)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80754 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 484531)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80756 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80757 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80758 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 646073)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80760 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1292177)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80762 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80763 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80764 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 161531)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80766 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 4361419)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80768 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80769 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80770 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 161543)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80772 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 323093)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80774 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80775 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80776 6) h)
  · exact ⟨5,2,(by norm_num1 : Nat.Prime 23263777)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80778 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 5816089)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80780 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80781 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80782 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 2585057)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80784 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 969421)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80786 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80787 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80788 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 4362607)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80790 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1292657)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80792 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80793 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80794 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 161591)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80796 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1454347)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80798 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80799 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80800 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1454419)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80802 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 969637)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80804 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80805 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80806 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1939369)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80808 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 5818249)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80810 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80811 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80812 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 161627)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80814 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3879121)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80816 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80817 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80818 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 161639)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80820 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 484927)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80822 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80823 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80824 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 484951)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80826 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1293233)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80828 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80829 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80830 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 484987)⟩
end Erdos203Work.SmallBound
