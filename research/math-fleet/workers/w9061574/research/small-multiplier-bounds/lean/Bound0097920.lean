import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0097920 (j : Fin 96) (h : (97920+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(97920+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 97920 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 587527)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97922 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97923 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97924 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 587551)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97926 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 587563)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97928 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97929 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97930 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 195863)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97932 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 391733)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97934 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97935 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97936 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 587623)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97938 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 391757)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97940 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97941 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97942 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 195887)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97944 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1763011)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97946 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97947 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97948 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1175389)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97950 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1175413)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97952 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97953 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97954 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 587731)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97956 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2350969)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97958 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97959 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97960 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 783689)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97962 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1567409)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97964 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97965 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97966 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 783737)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97968 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 4702513)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97970 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97971 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97972 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1175677)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97974 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1763551)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97976 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97977 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97978 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1763623)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97980 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 587887)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97982 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97983 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97984 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 195971)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97986 6) h)
  · exact ⟨3,4,(by norm_num1 : Nat.Prime 63495577)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97988 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97989 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97990 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 587947)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97992 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 587959)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97994 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97995 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97996 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 4703857)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97998 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1175989)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98000 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98001 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98002 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 588019)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98004 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1176061)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98006 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98007 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98008 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 4704433)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98010 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1764199)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98012 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98013 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98014 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3528541)⟩
end Erdos203Work.SmallBound
