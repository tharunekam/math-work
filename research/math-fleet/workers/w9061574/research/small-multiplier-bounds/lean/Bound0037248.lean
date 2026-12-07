import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0037248 (j : Fin 96) (h : (37248+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(37248+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 37248 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 148997)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37250 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37251 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37252 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 74507)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37254 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 149021)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37256 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37257 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37258 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 1788433)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37260 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 447133)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37262 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37263 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37264 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 74531)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37266 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 149069)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37268 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37269 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37270 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 298169)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37272 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 596369)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37274 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37275 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37276 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 670987)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37278 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 2385857)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37280 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37281 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37282 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 74567)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37284 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 223711)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37286 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37287 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37288 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 2684809)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37290 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 223747)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37292 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37293 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37294 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 447541)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37296 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 3580513)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37298 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37299 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37300 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 298409)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37302 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 149213)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37304 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37305 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37306 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 223843)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37308 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 4029373)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37310 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37311 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37312 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 447757)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37314 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1343341)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37316 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37317 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37318 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 447829)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37320 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 597137)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37322 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37323 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37324 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 298601)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37326 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 149309)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37328 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37329 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37330 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 1194593)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37332 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 149333)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37334 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37335 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37336 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 1792177)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37338 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 672103)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37340 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37341 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37342 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 74687)⟩
end Erdos203Work.SmallBound
