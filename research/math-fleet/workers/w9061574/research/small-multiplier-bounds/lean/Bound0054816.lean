import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0054816 (j : Fin 96) (h : (54816+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(54816+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 54816 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 877073)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54818 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54819 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54820 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 438569)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54822 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 219293)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54824 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54825 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54826 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1315849)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54828 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2631793)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54830 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54831 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54832 6) h)
  · exact ⟨3,3,(by norm_num1 : Nat.Prime 11843929)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54834 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 877361)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54836 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54837 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54838 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 658069)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54840 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1974277)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54842 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54843 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54844 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 438761)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54846 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 219389)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54848 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54849 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54850 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 3949273)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54852 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 5265889)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54854 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54855 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54856 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 329143)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54858 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 219437)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54860 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54861 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54862 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 7900273)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54864 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 329191)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54866 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54867 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54868 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 438953)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54870 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 658453)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54872 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54873 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54874 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 109751)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54876 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1975573)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54878 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54879 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54880 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 658573)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54882 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 219533)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54884 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54885 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54886 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1975933)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54888 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 3952009)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54890 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54891 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54892 6) h)
  · exact ⟨6,1,(by norm_num1 : Nat.Prime 10539457)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54894 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 988111)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54896 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54897 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54898 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 2964547)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54900 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 988219)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54902 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54903 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54904 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 329431)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54906 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 219629)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54908 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54909 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54910 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 439289)⟩
end Erdos203Work.SmallBound
