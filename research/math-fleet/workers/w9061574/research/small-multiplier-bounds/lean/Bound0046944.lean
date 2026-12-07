import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0046944 (j : Fin 96) (h : (46944+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(46944+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 46944 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 5070061)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46946 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46947 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46948 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 375593)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46950 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 563413)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46952 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46953 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46954 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 93911)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46956 6) h)
  · exact ⟨5,2,(by norm_num1 : Nat.Prime 13523617)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46958 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46959 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46960 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 93923)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46962 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1690669)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46964 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46965 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46966 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 281803)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46968 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 187877)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46970 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46971 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46972 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 281839)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46974 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1691101)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46976 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46977 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46978 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 375833)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46980 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 281887)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46982 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46983 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46984 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 93971)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46986 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 281923)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46988 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46989 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46990 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 93983)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46992 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 187973)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46994 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46995 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46996 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 6767569)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46998 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 845983)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47000 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47001 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47002 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 94007)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47004 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 188021)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47006 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47007 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47008 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 1504289)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47010 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 564133)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47012 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47013 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47014 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 282091)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47016 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 282103)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47018 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47019 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47020 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 282127)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47022 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1128553)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47024 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47025 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47026 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 846487)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47028 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1128697)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47030 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47031 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47032 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 4515169)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47034 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 4515361)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47036 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47037 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47038 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 94079)⟩
end Erdos203Work.SmallBound
