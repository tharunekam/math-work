import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0048000 (j : Fin 96) (h : (48000+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(48000+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 48000 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 288007)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48002 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48003 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48004 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 864091)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48006 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 192029)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48008 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48009 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48010 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 384089)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48012 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 192053)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48014 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48015 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48016 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 864307)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48018 6) h)
  · exact ⟨2,4,(by norm_num1 : Nat.Prime 15558157)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48020 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48021 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48022 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 1536737)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48024 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 768401)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48026 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48027 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48028 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 96059)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48030 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 3458233)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48032 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48033 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48034 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 576421)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48036 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 192149)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48038 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48039 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48040 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 288247)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48042 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 192173)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48044 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48045 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48046 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 288283)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48048 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 864883)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48050 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48051 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48052 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 576637)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48054 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 768881)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48056 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48057 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48058 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 384473)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48060 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 3460393)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48062 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48063 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48064 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 1538081)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48066 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 288403)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48068 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48069 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48070 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 288427)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48072 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 769169)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48074 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48075 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48076 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1153849)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48078 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 192317)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48080 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48081 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48082 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 96167)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48084 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 192341)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48086 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48087 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48088 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 96179)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48090 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 865639)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48092 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48093 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48094 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 288571)⟩
end Erdos203Work.SmallBound
