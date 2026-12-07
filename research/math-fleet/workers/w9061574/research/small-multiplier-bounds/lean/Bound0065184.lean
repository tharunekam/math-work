import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0065184 (j : Fin 96) (h : (65184+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(65184+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 65184 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1042961)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65186 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65187 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65188 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 130379)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65190 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1173439)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65192 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65193 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65194 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1173511)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65196 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1564729)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65198 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65199 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65200 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 2086433)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65202 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 391219)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65204 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65205 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65206 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 521657)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65208 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1565017)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65210 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65211 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65212 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 2086817)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65214 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 260861)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65216 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65217 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65218 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 130439)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65220 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1173979)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65222 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65223 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65224 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 391351)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65226 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 4174529)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65228 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65229 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65230 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 391387)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65232 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 391399)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65234 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65235 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65236 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 521897)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65238 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1565737)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65240 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65241 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65242 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1565833)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65244 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 782941)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65246 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65247 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65248 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 521993)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65250 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1174519)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65252 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65253 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65254 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1566121)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65256 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1174627)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65258 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65259 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65260 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 130523)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65262 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 391579)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65264 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65265 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65266 6) h)
  · exact ⟨3,3,(by norm_num1 : Nat.Prime 14097673)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65268 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 261077)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65270 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65271 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65272 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 130547)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65274 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 261101)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65276 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65277 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65278 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 522233)⟩
end Erdos203Work.SmallBound
