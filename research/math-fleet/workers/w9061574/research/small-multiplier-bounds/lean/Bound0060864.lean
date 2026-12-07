import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0060864 (j : Fin 96) (h : (60864+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(60864+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 60864 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 243461)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60866 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60867 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60868 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1460857)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60870 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 4382713)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60872 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60873 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60874 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 365251)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60876 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 974033)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60878 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60879 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60880 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 121763)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60882 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 243533)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60884 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60885 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60886 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1461289)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60888 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 730669)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60890 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60891 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60892 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 121787)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60894 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2922961)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60896 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60897 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60898 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 730789)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60900 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 974417)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60902 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60903 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60904 6) h)
  · exact ⟨1,4,(by norm_num1 : Nat.Prime 9866611)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60906 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 974513)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60908 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60909 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60910 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 365467)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60912 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 365479)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60914 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60915 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60916 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1096507)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60918 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1462057)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60920 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60921 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60922 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 3289843)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60924 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 243701)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60926 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60927 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60928 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 3290167)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60930 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 365587)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60932 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60933 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60934 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 365611)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60936 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2193733)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60938 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60939 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60940 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 121883)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60942 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 975089)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60944 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60945 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60946 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 365683)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60948 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 731389)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60950 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60951 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60952 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1462873)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60954 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 975281)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60956 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60957 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60958 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 731509)⟩
end Erdos203Work.SmallBound
