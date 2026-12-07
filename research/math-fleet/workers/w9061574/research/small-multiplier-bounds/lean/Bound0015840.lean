import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0015840 (j : Fin 96) (h : (15840+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(15840+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 15840 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 190093)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15842 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15843 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15844 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 95071)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15846 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 63389)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15848 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15849 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15850 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 95107)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15852 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 1014593)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15854 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15855 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15856 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 95143)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15858 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 285463)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15860 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15861 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15862 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 31727)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15864 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 95191)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15866 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15867 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15868 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 285643)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15870 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 253937)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15872 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15873 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15874 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 31751)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15876 6) h)
  · exact ⟨6,2,(by norm_num1 : Nat.Prime 9145153)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15878 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15879 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15880 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 95287)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15882 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 63533)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15884 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15885 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15886 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 381289)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15888 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 190669)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15890 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15891 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15892 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 190717)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15894 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 381481)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15896 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15897 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15898 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 31799)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15900 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 572437)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15902 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15903 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15904 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 127241)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15906 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 63629)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15908 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15909 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15910 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 95467)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15912 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 95479)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15914 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15915 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15916 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 764017)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15918 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 286543)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15920 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15921 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15922 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 31847)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15924 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 286651)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15926 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15927 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15928 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 31859)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15930 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 191173)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15932 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15933 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15934 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 127481)⟩
end Erdos203Work.SmallBound
