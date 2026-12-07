import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0101088 (j : Fin 96) (h : (101088+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(101088+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 101088 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 404357)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 101090 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 101091 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 101092 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 202187)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 101094 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 404381)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 101096 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 101097 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 101098 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 808793)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 101100 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 606607)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 101102 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 101103 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 101104 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1819891)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 101106 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 404429)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 101108 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 101109 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 101110 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1819999)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 101112 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1213357)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 101114 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 101115 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 101116 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 808937)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 101118 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 6471617)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 101120 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 101121 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 101122 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2426953)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 101124 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2427001)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 101126 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 101127 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 101128 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 4854193)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 101130 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1213573)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 101132 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 101133 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 101134 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 606811)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 101136 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2427289)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 101138 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 101139 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 101140 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 606847)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 101142 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3641149)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 101144 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 101145 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 101146 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 809177)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 101148 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 404597)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 101150 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 101151 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 101152 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 606919)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 101154 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1618481)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 101156 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 101157 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 101158 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 809273)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 101160 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 606967)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 101162 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 101163 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 101164 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1213981)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 101166 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 607003)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 101168 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 101169 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 101170 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 202343)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 101172 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 404693)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 101174 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 101175 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 101176 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 607063)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 101178 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 6475457)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 101180 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 101181 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 101182 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1214197)⟩
end Erdos203Work.SmallBound
