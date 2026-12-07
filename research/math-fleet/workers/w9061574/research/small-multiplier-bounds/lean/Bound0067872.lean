import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0067872 (j : Fin 96) (h : (67872+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(67872+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 67872 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 814477)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67874 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67875 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67876 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 407263)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67878 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 271517)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67880 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67881 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67882 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 407299)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67884 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 407311)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67886 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67887 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67888 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 543113)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67890 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 407347)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67892 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67893 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67894 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 543161)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67896 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 407383)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67898 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67899 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67900 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1222219)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67902 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1629673)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67904 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67905 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67906 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2444653)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67908 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 271637)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67910 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67911 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67912 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 3667303)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67914 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1086641)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67916 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67917 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67918 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 543353)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67920 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 407527)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67922 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67923 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67924 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 135851)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67926 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3260497)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67928 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67929 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67930 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 407587)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67932 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 407599)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67934 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67935 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67936 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 543497)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67938 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 7337413)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67940 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67941 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67942 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 135887)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67944 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 815341)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67946 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67947 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67948 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 135899)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67950 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 407707)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67952 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67953 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67954 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 135911)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67956 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 271829)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67958 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67959 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67960 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 543689)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67962 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 271853)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67964 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67965 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67966 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1631209)⟩
end Erdos203Work.SmallBound
