import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0059136 (j : Fin 96) (h : (59136+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(59136+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 59136 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 236549)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59138 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59139 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59140 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 354847)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59142 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 236573)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59144 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59145 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59146 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 354883)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59148 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 709789)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59150 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59151 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59152 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1419673)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59154 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 709861)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59156 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59157 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59158 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 709909)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59160 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2129797)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59162 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59163 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59164 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 473321)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59166 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1420009)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59168 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59169 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59170 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 118343)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59172 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 355039)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59174 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59175 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59176 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 355063)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59178 6) h)
  · exact ⟨1,4,(by norm_num1 : Nat.Prime 9586999)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59180 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59181 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59182 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 355099)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59184 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 355111)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59186 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59187 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59188 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 473513)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59190 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 710293)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59192 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59193 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59194 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 355171)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59196 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1420729)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59198 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59199 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59200 6) h)
  · exact ⟨1,6,(by norm_num1 : Nat.Prime 86315059)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59202 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 236813)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59204 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59205 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59206 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 6394357)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59208 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1065763)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59210 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59211 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59212 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 710557)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59214 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 3197611)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59216 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59217 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59218 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 1895009)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59220 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1065979)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59222 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59223 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59224 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1421401)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59226 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 236909)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59228 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59229 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59230 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 118463)⟩
end Erdos203Work.SmallBound
