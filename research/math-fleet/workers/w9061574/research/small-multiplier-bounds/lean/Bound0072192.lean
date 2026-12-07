import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0072192 (j : Fin 96) (h : (72192+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(72192+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 72192 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 288773)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72194 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72195 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72196 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 3898639)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72198 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 866389)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72200 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72201 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72202 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 144407)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72204 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 866461)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72206 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72207 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72208 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1299763)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72210 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 433267)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72212 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72213 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72214 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 433291)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72216 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2599813)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72218 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72219 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72220 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 866653)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72222 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1155569)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72224 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72225 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72226 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 577817)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72228 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 3900367)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72230 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72231 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72232 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 433399)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72234 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2600461)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72236 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72237 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72238 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 144479)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72240 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1300339)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72242 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72243 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72244 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 433471)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72246 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 288989)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72248 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72249 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72250 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 433507)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72252 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 867037)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72254 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72255 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72256 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2601253)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72258 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 4624577)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72260 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72261 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72262 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 10405873)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72264 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1300771)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72266 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72267 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72268 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 144539)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72270 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 433627)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72272 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72273 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72274 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 433651)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72276 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 289109)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72278 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72279 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72280 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 144563)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72282 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 867397)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72284 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72285 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72286 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 433723)⟩
end Erdos203Work.SmallBound
