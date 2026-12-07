import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0084864 (j : Fin 96) (h : (84864+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(84864+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 84864 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 4073521)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84866 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84867 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84868 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1018429)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84870 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 509227)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84872 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84873 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84874 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 169751)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84876 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 509263)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84878 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84879 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84880 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 509287)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84882 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 6111577)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84884 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84885 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84886 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 4583899)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84888 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 339557)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84890 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84891 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84892 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 509359)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84894 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 4584331)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84896 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84897 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84898 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1018789)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84900 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1018813)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84902 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84903 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84904 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1528291)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84906 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3056653)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84908 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84909 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84910 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 169823)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84912 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 339653)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84914 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84915 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84916 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3057013)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84918 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1528543)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84920 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84921 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84922 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1019077)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84924 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1358801)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84926 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84927 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84928 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 169859)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84930 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1019173)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84932 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84933 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84934 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1528831)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84936 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 339749)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84938 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84939 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84940 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 509647)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84942 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 509659)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84944 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84945 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84946 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 12232369)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84948 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 5436737)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84950 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84951 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84952 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 2718497)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84954 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 339821)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84956 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84957 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84958 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 169919)⟩
end Erdos203Work.SmallBound
