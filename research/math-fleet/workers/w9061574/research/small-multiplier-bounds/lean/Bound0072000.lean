import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0072000 (j : Fin 96) (h : (72000+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(72000+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 72000 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 432007)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72002 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72003 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72004 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 432031)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72006 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 432043)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72008 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72009 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72010 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 432067)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72012 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 288053)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72014 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72015 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72016 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1728409)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72018 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 288077)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72020 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72021 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72022 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 432139)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72024 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 864301)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72026 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72027 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72028 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1296523)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72030 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2593117)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72032 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72033 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72034 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 144071)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72036 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1728889)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72038 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72039 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72040 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2593477)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72042 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1729033)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72044 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72045 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72046 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 576377)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72048 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 4611137)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72050 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72051 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72052 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 3890863)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72054 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1152881)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72056 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72057 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72058 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 576473)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72060 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 864733)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72062 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72063 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72064 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 432391)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72066 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1153073)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72068 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72069 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72070 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1297279)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72072 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 288293)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72074 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72075 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72076 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 576617)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72078 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 288317)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72080 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72081 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72082 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 144167)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72084 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 432511)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72086 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72087 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72088 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 865069)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72090 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1153457)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72092 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72093 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72094 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2595421)⟩
end Erdos203Work.SmallBound
