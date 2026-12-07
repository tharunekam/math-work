import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0090912 (j : Fin 96) (h : (90912+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(90912+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 90912 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3272869)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90914 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90915 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90916 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2182009)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90918 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 363677)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90920 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90921 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90922 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 4909843)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90924 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 545551)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90926 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90927 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90928 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1091149)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90930 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1091173)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90932 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90933 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90934 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 181871)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90936 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1454993)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90938 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90939 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90940 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 545647)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90942 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 363773)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90944 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90945 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90946 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 727577)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90948 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 4365553)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90950 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90951 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90952 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 4911463)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90954 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 545731)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90956 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90957 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90958 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 181919)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90960 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1637299)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90962 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90963 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90964 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 181931)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90966 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1637407)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90968 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90969 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90970 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 181943)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90972 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1455569)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90974 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90975 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90976 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 545863)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90978 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 363917)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90980 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90981 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90982 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 181967)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90984 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 363941)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90986 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90987 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90988 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1091869)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90990 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 545947)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90992 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90993 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90994 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 4367761)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90996 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 363989)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90998 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90999 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91000 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1638019)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91002 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 546019)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91004 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91005 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91006 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1638127)⟩
end Erdos203Work.SmallBound
