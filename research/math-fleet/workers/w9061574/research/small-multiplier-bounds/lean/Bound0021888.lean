import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0021888 (j : Fin 96) (h : (21888+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(21888+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 21888 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 87557)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21890 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21891 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21892 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 43787)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21894 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 131371)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21896 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21897 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21898 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 1051153)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21900 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 2102497)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21902 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21903 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21904 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 131431)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21906 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 87629)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21908 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21909 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21910 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 2366389)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21912 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 131479)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21914 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21915 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21916 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 394507)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21918 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 1578169)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21920 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21921 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21922 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 263077)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21924 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 87701)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21926 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21927 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21928 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 175433)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21930 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 394759)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21932 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21933 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21934 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 131611)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21936 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 2105953)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21938 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21939 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21940 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 263293)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21942 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 526633)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21944 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21945 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21946 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 395047)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21948 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 87797)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21950 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21951 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21952 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 263437)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21954 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 131731)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21956 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21957 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21958 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 175673)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21960 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 263533)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21962 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21963 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21964 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 527161)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21966 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 87869)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21968 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21969 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21970 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 43943)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21972 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 131839)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21974 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21975 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21976 6) h)
  · exact ⟨3,3,(by norm_num1 : Nat.Prime 4747033)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21978 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 87917)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21980 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21981 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21982 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 131899)⟩
end Erdos203Work.SmallBound
