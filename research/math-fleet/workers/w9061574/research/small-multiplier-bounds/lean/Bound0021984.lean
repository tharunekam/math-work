import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0021984 (j : Fin 96) (h : (21984+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(21984+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 21984 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 263821)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21986 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21987 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21988 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 263869)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21990 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 131947)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21992 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21993 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21994 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 43991)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21996 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 527929)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21998 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21999 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22000 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 264013)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22002 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 132019)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22004 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22005 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22006 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 2376757)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22008 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 88037)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22010 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22011 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22012 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 44027)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22014 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 1056721)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22016 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22017 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22018 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 176153)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22020 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 396379)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22022 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22023 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22024 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 132151)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22026 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 792973)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22028 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22029 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22030 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 704993)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22032 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 132199)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22034 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22035 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22036 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 396667)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22038 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 396703)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22040 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22041 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22042 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 44087)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22044 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 793621)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22046 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22047 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22048 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 396883)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22050 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 352817)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22052 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22053 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22054 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 44111)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22056 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 397027)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22058 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22059 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22060 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 44123)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22062 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 264757)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22064 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22065 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22066 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 132403)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22068 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 264829)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22070 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22071 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22072 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 132439)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22074 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 88301)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22076 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22077 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22078 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 44159)⟩
end Erdos203Work.SmallBound
