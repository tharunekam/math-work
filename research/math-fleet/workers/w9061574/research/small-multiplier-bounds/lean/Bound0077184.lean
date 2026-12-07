import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0077184 (j : Fin 96) (h : (77184+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(77184+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 77184 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 11114641)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77186 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77187 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77188 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1389403)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77190 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 926293)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77192 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77193 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77194 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1389511)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77196 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1389547)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77198 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77199 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77200 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 463207)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77202 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 308813)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77204 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77205 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77206 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 617657)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77208 6) h)
  · exact ⟨3,4,(by norm_num1 : Nat.Prime 50031433)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77210 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77211 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77212 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 926557)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77214 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 463291)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77216 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77217 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77218 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 154439)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77220 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3706609)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77222 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77223 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77224 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 617801)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77226 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 463363)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77228 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77229 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77230 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 463387)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77232 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 308933)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77234 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77235 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77236 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 11122129)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77238 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 5561209)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77240 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77241 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77242 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 154487)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77244 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 4171231)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77246 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77247 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77248 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1390483)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77250 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 927013)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77252 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77253 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77254 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 463531)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77256 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 4171879)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77258 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77259 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77260 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 154523)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77262 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 463579)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77264 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77265 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77266 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1854409)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77268 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 927229)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77270 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77271 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77272 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 2472737)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77274 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 927301)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77276 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77277 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77278 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1391023)⟩
end Erdos203Work.SmallBound
