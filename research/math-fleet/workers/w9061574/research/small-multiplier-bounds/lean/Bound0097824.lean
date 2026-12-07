import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0097824 (j : Fin 96) (h : (97824+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(97824+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 97824 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 391301)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97826 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97827 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97828 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 195659)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97830 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1760959)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97832 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97833 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97834 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1174021)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97836 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2348089)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97838 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97839 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97840 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1174093)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97842 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 391373)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97844 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97845 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97846 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 782777)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97848 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 391397)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97850 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97851 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97852 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1174237)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97854 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 587131)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97856 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97857 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97858 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 3131489)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97860 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 9394657)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97862 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97863 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97864 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 195731)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97866 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1565873)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97868 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97869 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97870 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 195743)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97872 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1174477)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97874 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97875 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97876 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 587263)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97878 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1174549)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97880 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97881 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97882 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 3132257)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97884 6) h)
  · exact ⟨5,2,(by norm_num1 : Nat.Prime 28190881)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97886 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97887 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97888 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1174669)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97890 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1762039)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97892 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97893 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97894 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 195791)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97896 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1566353)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97898 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97899 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97900 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 9398497)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97902 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 391613)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97904 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97905 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97906 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 783257)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97908 6) h)
  · exact ⟨1,4,(by norm_num1 : Nat.Prime 15861259)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97910 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97911 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97912 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2349913)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97914 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 391661)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97916 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97917 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97918 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1175029)⟩
end Erdos203Work.SmallBound
