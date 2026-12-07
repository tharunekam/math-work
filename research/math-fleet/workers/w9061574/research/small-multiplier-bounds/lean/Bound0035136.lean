import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0035136 (j : Fin 96) (h : (35136+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(35136+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 35136 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 140549)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35138 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35139 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35140 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 2530153)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35142 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 421717)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35144 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35145 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35146 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 632647)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35148 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 632683)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35150 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35151 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35152 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 2531017)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35154 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1265581)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35156 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35157 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35158 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 281273)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35160 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 210967)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35162 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35163 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35164 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 281321)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35166 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 562673)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35168 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35169 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35170 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 633079)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35172 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 211039)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35174 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35175 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35176 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 211063)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35178 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 140717)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35180 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35181 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35182 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 1125857)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35184 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 140741)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35186 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35187 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35188 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 70379)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35190 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 2533753)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35192 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35193 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35194 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 1900531)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35196 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 563153)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35198 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35199 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35200 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 281609)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35202 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 140813)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35204 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35205 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35206 6) h)
  · exact ⟨2,4,(by norm_num1 : Nat.Prime 11407069)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35208 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 140837)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35210 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35211 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35212 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 422557)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35214 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 211291)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35216 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35217 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35218 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 70439)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35220 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1267957)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35222 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35223 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35224 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 70451)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35226 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 140909)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35228 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35229 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35230 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 281849)⟩
end Erdos203Work.SmallBound
