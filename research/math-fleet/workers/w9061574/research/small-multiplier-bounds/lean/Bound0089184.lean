import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0089184 (j : Fin 96) (h : (89184+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(89184+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 89184 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1070221)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89186 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89187 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89188 6) h)
  · exact ⟨7,0,(by norm_num1 : Nat.Prime 11416193)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89190 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3210877)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89192 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89193 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89194 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1070341)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89196 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1605547)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89198 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89199 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89200 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 178403)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89202 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 535219)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89204 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89205 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89206 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 535243)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89208 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 5709377)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89210 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89211 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89212 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1070557)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89214 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 6423481)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89216 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89217 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89218 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 178439)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89220 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1605979)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89222 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89223 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89224 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 535351)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89226 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3212173)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89228 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89229 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89230 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 535387)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89232 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 356933)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89234 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89235 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89236 6) h)
  · exact ⟨7,0,(by norm_num1 : Nat.Prime 11422337)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89238 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1070869)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89240 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89241 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89242 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 178487)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89244 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 356981)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89246 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89247 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89248 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2141977)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89250 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 8568097)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89252 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89253 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89254 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1071061)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89256 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1428113)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89258 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89259 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89260 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 2856353)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89262 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1071157)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89264 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89265 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89266 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 4284817)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89268 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1071229)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89270 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89271 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89272 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3213829)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89274 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1606951)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89276 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89277 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89278 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 178559)⟩
end Erdos203Work.SmallBound
