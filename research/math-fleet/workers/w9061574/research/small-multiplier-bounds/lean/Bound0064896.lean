import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0064896 (j : Fin 96) (h : (64896+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(64896+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 64896 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 3504439)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64898 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64899 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64900 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 129803)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64902 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1038449)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64904 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64905 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64906 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 519257)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64908 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3115633)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64910 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64911 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64912 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 389479)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64914 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3115921)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64916 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64917 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64918 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 519353)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64920 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 389527)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64922 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64923 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64924 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 779101)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64926 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 389563)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64928 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64929 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64930 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 779173)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64932 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 259733)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64934 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64935 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64936 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3116977)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64938 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 4675609)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64940 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64941 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64942 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 129887)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64944 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 259781)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64946 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64947 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64948 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3117553)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64950 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 779413)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64952 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64953 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64954 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1169191)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64956 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 259829)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64958 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64959 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64960 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 2078753)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64962 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1559113)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64964 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64965 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64966 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 519737)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64968 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3118513)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64970 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64971 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64972 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 389839)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64974 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2339101)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64976 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64977 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64978 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 129959)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64980 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2339317)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64982 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64983 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64984 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 129971)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64986 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 259949)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64988 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64989 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64990 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 389947)⟩
end Erdos203Work.SmallBound
