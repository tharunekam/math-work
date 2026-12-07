import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0013248 (j : Fin 96) (h : (13248+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(13248+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 13248 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 847937)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13250 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13251 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13252 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 1272289)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13254 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 79531)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13256 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13257 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13258 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 954649)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13260 6) h)
  · exact ⟨4,3,(by norm_num1 : Nat.Prime 5728753)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13262 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13263 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13264 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 106121)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13266 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 53069)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13268 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13269 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13270 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 79627)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13272 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 53093)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13274 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13275 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13276 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 106217)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13278 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 53117)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13280 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13281 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13282 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 79699)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13284 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 159421)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13286 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13287 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13288 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 159469)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13290 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 956953)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13292 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13293 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13294 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 26591)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13296 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 53189)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13298 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13299 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13300 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 1276897)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13302 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 851393)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13304 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13305 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13306 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 79843)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13308 6) h)
  · exact ⟨5,2,(by norm_num1 : Nat.Prime 3832993)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13310 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13311 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13312 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 26627)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13314 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 239671)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13316 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13317 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13318 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 719227)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13320 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 159853)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13322 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13323 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13324 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 239851)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13326 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 53309)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13328 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13329 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13330 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 79987)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13332 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 79999)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13334 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13335 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13336 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 480133)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13338 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 1920817)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13340 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13341 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13342 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 26687)⟩
end Erdos203Work.SmallBound
