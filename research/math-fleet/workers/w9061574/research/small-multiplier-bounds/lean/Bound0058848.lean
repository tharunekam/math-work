import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0058848 (j : Fin 96) (h : (58848+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(58848+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 58848 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 235397)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58850 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58851 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58852 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1412473)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58854 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 5650081)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58856 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58857 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58858 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 706309)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58860 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 4237993)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58862 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58863 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58864 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 117731)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58866 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 353203)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58868 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58869 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58870 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 5651617)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58872 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 235493)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58874 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58875 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58876 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 353263)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58878 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1059823)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58880 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58881 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58882 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 706597)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58884 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 235541)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58886 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58887 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58888 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 117779)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58890 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 942257)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58892 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58893 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58894 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 471161)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58896 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 8481169)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58898 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58899 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58900 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 471209)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58902 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 706837)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58904 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58905 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58906 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 353443)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58908 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2827633)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58910 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58911 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58912 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 5655649)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58914 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 235661)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58916 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58917 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58918 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 117839)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58920 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 353527)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58922 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58923 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58924 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 117851)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58926 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1060687)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58928 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58929 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58930 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 6364549)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58932 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 707197)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58934 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58935 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58936 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1060867)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58938 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 8487217)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58940 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58941 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58942 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 3182923)⟩
end Erdos203Work.SmallBound
