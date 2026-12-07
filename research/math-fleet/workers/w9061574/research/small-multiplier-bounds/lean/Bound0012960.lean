import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0012960 (j : Fin 96) (h : (12960+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(12960+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 12960 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 207377)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12962 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12963 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12964 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 25931)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12966 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 51869)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12968 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12969 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12970 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 25943)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12972 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 51893)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12974 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12975 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12976 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 77863)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12978 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 830657)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12980 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12981 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12982 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 77899)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12984 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 51941)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12986 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12987 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12988 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 103913)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12990 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 155893)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12992 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12993 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12994 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 233911)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12996 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 77983)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12998 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12999 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13000 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 26003)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13002 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 208049)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13004 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13005 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13006 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 468253)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13008 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 156109)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13010 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13011 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13012 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 78079)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13014 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 234271)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13016 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13017 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13018 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 156229)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13020 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 156253)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13022 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13023 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13024 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 312601)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13026 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 78163)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13028 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13029 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13030 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 625489)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13032 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 208529)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13034 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13035 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13036 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 104297)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13038 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 312937)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13040 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13041 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13042 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 78259)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13044 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 52181)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13046 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13047 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13048 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 26099)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13050 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 78307)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13052 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13053 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13054 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 26111)⟩
end Erdos203Work.SmallBound
