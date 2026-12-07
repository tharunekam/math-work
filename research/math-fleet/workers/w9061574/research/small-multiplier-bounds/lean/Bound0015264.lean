import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0015264 (j : Fin 96) (h : (15264+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(15264+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 15264 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 91591)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15266 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15267 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15268 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 30539)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15270 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 733009)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15272 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15273 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15274 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 122201)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15276 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 1649917)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15278 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15279 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15280 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 183373)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15282 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 183397)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15284 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15285 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15286 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 275167)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15288 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 1651213)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15290 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15291 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15292 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 367033)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15294 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 91771)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15296 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15297 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15298 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 122393)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15300 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 91807)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15302 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15303 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15304 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 183661)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15306 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 367369)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15308 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15309 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15310 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 91867)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15312 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 61253)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15314 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15315 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15316 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 2205649)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15318 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 183829)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15320 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15321 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15322 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 91939)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15324 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 91951)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15326 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15327 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15328 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 183949)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15330 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 183973)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15332 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15333 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15334 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 30671)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15336 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 368089)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15338 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15339 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15340 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 490913)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15342 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 184117)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15344 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15345 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15346 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 92083)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15348 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 184189)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15350 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15351 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15352 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 30707)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15354 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 245681)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15356 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15357 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15358 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 184309)⟩
end Erdos203Work.SmallBound
