import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0057024 (j : Fin 96) (h : (57024+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(57024+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 57024 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 3649601)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57026 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57027 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57028 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 456233)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57030 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 342187)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57032 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57033 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57034 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 342211)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57036 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1026667)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57038 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57039 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57040 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 114083)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57042 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1369033)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57044 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57045 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57046 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 342283)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57048 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 228197)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57050 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57051 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57052 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 342319)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57054 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1369321)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57056 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57057 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57058 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 4108249)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57060 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2054197)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57062 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57063 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57064 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1369561)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57066 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1027207)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57068 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57069 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57070 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 114143)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57072 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2054629)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57074 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57075 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57076 6) h)
  · exact ⟨3,3,(by norm_num1 : Nat.Prime 12328633)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57078 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 684949)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57080 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57081 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57082 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 114167)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57084 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 228341)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57086 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57087 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57088 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 1826849)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57090 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 342547)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57092 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57093 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57094 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 685141)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57096 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1370329)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57098 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57099 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57100 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 114203)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57102 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2055709)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57104 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57105 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57106 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2055853)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57108 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1370617)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57110 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57111 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57112 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 342679)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57114 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 228461)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57116 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57117 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57118 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 685429)⟩
end Erdos203Work.SmallBound
