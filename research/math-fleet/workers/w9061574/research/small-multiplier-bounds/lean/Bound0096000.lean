import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0096000 (j : Fin 96) (h : (96000+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(96000+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 96000 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1728019)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96002 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96003 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96004 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 576031)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96006 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 384029)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96008 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96009 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96010 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 3072353)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96012 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1152157)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96014 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96015 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96016 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 5184919)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96018 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 5185027)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96020 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96021 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96022 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 192047)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96024 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 576151)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96026 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96027 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96028 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 3072929)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96030 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1536497)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96032 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96033 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96034 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 576211)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96036 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 576223)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96038 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96039 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96040 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 768329)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96042 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 384173)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96044 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96045 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96046 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 768377)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96048 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1152589)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96050 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96051 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96052 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 576319)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96054 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1536881)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96056 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96057 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96058 6) h)
  · exact ⟨6,1,(by norm_num1 : Nat.Prime 18443329)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96060 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1152733)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96062 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96063 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96064 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 576391)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96066 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1729207)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96068 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96069 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96070 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 576427)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96072 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 576439)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96074 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96075 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96076 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 4611697)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96078 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 384317)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96080 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96081 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96082 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1152997)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96084 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1153021)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96086 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96087 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96088 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 3074849)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96090 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1537457)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96092 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96093 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96094 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 192191)⟩
end Erdos203Work.SmallBound
