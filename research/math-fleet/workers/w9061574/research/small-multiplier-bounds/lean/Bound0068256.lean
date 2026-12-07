import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0068256 (j : Fin 96) (h : (68256+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(68256+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 68256 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 273029)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68258 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68259 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68260 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 136523)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68262 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 409579)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68264 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68265 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68266 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 546137)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68268 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 819229)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68270 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68271 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68272 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 136547)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68274 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1228951)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68276 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68277 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68278 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 136559)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68280 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 819373)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68282 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68283 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68284 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 409711)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68286 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 273149)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68288 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68289 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68290 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 819493)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68292 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2458549)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68294 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68295 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68296 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3278257)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68298 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 4371137)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68300 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68301 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68302 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 136607)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68304 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 409831)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68306 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68307 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68308 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1229563)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68310 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 409867)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68312 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68313 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68314 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 409891)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68316 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 273269)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68318 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68319 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68320 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 546569)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68322 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 4372673)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68324 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68325 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68326 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 546617)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68328 6) h)
  · exact ⟨7,1,(by norm_num1 : Nat.Prime 26238337)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68330 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68331 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68332 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 409999)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68334 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2460061)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68336 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68337 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68338 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 3690307)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68340 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 820093)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68342 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68343 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68344 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 136691)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68346 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1093553)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68348 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68349 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68350 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 820213)⟩
end Erdos203Work.SmallBound
